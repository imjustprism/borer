//! The frame as objects with solved types.
//!
//! A slot's declaration used to be the type of the first access the
//! emission pass met, so an `-O0` float whose slot starts as `str wzr,
//! [sp, #0xc]` (the integer zero) was declared `uint32_t`, and every later
//! `local_c = x * y` converted the float's value into an integer. Here each
//! access the dataflow pass makes is a vote ([`Frame::note`]), and the votes
//! are solved once ([`Frame::solve`]) before the text is written: a slot
//! every access reads or writes at one width, with at least one float
//! access, no integer read and no integer store but of a constant, holds a
//! float. A constant stored there is the float with its bits
//! ([`Frame::store`]), never the integer converted. A slot whose
//! votes conflict, or that shares bytes with another, keeps the type of
//! its first access, as before: a conflict never picks a float.
//!
//! A slot both loaded and stored at 64 bits, with no float access and no
//! wider access, whose eight bytes overlap no other slot, is `uint64_t`.
//! A constant stored at a narrower width does not change that. A
//! non-constant narrower store keeps the first access's width, so a later
//! wider compare reads the slot through a cast.
//!
//! Each slot solved as a float is a choice point ([`Site::Slot`]): a
//! decompile whose [`Choices`] render it literally leaves it unsolved, so
//! it keeps the machine type of its first access and its float accesses
//! read it through bit casts.

use std::collections::{BTreeMap, BTreeSet};

use super::choice::{Choices, Site};
use super::expr::{Expr, Op, Ty, mask_bits};
use super::floats::fields;

/// Farthest a stack offset folds from the entry's, in bytes.
///
/// A file can move the stack pointer by any amount (`add rsp, rax` with
/// `rax` loaded from it): past this the sum stays unfolded ([`moved`]), and
/// the `__chkstk` probe's move leaves the offset untracked ([`reach`]). A
/// push, a pop, a `leave` and a callee's pop move a tracked offset without
/// this check, by a word or by the callee's arguments, so an offset passes
/// the reach only by such small steps and every sum over one (a word, a
/// slot's width, a call's argument area) stays far inside `i64`.
const REACH: u64 = 1 << 40;

/// Returns a stack offset the lifter tracks: `k` when it is within
/// [`REACH`] of the entry's.
///
/// # Arguments
///
/// * `k` - The offset, `None` where computing it overflowed.
pub(super) fn reach(k: Option<i64>) -> Option<i64> {
    k.filter(|k| k.unsigned_abs() <= REACH)
}

/// Returns the address a stack offset moved by a constant folds to: the
/// offset ([`Expr::Sp`]) within [`REACH`], else the sum `l op r` unfolded,
/// which names no slot.
///
/// # Arguments
///
/// * `k` - The moved offset, `None` where the move overflowed.
/// * `op` - The move, `Add` or `Sub`.
/// * `l` - Its left operand.
/// * `r` - Its right operand.
pub(super) fn moved(k: Option<i64>, op: Op, l: Expr, r: Expr) -> Expr {
    match reach(k) {
        Some(k) => Expr::Sp(k),
        None => Expr::Bin(op, Box::new(l), Box::new(r)),
    }
}

/// Guesses whether a constant is integer bits rather than a float.
///
/// A heuristic: the constant reads as a positive subnormal at the float
/// type of its width. Every integer and address below 2^52 (2^23 at 32
/// bits) does, which a program moves through a float register as bytes,
/// while a program seldom computes with a real subnormal constant; one it
/// does is taken for an integer here.
///
/// # Arguments
///
/// * `bits` - The constant.
/// * `width` - Its width in bits; only 32 and 64 have a float type.
pub(super) fn subnormal(bits: u64, width: u8) -> bool {
    bits <= mask_bits(width)
        && fields(bits, width)
            .is_some_and(|(negative, exp, frac)| !negative && exp == 0 && frac != 0)
}

/// How one access uses a slot.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Access {
    /// A load at this type.
    Load(Ty),
    /// A store of a float value, or at a float type.
    StoreFloat(Ty),
    /// A store of an integer constant at this type.
    StoreConst(Ty),
    /// A store of an integer constant the [`subnormal`] heuristic takes
    /// for integer bits at this type.
    StoreBits(Ty),
    /// A store of any other value at this type.
    StoreInt(Ty),
}

impl Access {
    /// Returns how a store of a value at a type uses its slot.
    ///
    /// A constant the [`subnormal`] heuristic takes for integer bits is
    /// [`Access::StoreBits`].
    ///
    /// # Arguments
    ///
    /// * `ty` - The store's type.
    /// * `v` - The stored value.
    pub(super) fn store(ty: Ty, v: &Expr) -> Self {
        match v {
            _ if matches!(ty, Ty::F32 | Ty::F64) || v.is_float() => Self::StoreFloat(ty),
            Expr::Const(bits) if subnormal(*bits, ty.bits()) => Self::StoreBits(ty),
            Expr::Const(_) => Self::StoreConst(ty),
            _ => Self::StoreInt(ty),
        }
    }

    /// Returns the access's width in bits.
    fn bits(self) -> u8 {
        match self {
            Self::Load(t)
            | Self::StoreFloat(t)
            | Self::StoreConst(t)
            | Self::StoreBits(t)
            | Self::StoreInt(t) => t.bits(),
        }
    }
}

/// The votes one slot gathered.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
struct Votes {
    /// Every width in bits an access used.
    widths: BTreeSet<u8>,
    /// Some access read or wrote a float.
    float: bool,
    /// Some access read an integer, or stored one that is no constant.
    int: bool,
    /// Some access stored a constant the [`subnormal`] heuristic takes
    /// for integer bits.
    bits: bool,
    /// A float operation, not a copy, read the slot's value: a constant
    /// stored there is a float after all.
    float_use: bool,
    /// Some access stored a value that is no constant.
    stored: bool,
    /// Some access read an integer at 64 bits.
    load64: bool,
    /// Some access stored an integer at 64 bits.
    store64: bool,
    /// Some access stored a non-constant integer narrower than 64 bits.
    narrow_store: bool,
}

/// The frame's slots, their votes and, once solved, their types.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(super) struct Frame {
    /// The votes, by slot offset.
    votes: BTreeMap<i64, Votes>,
    /// The solved float slots and their types, once [`Frame::solve`] ran.
    solved: Option<BTreeMap<i64, Ty>>,
    /// The COM interface pointer type each slot a call hands an object
    /// back through holds (`IDirect3DDevice9 *`), `None` where two calls
    /// disagree.
    held: BTreeMap<i64, Option<String>>,
}

impl Frame {
    /// Records one access, until the frame is solved.
    ///
    /// # Arguments
    ///
    /// * `k` - The slot's offset.
    /// * `access` - What the access does.
    pub(super) fn note(&mut self, k: i64, access: Access) {
        if self.solved.is_some() {
            return;
        }
        let v = self.votes.entry(k).or_default();
        let bits = access.bits();
        v.widths.insert(bits);
        match access {
            Access::Load(Ty::F32 | Ty::F64) | Access::StoreFloat(_) => v.float = true,
            Access::Load(_) => {
                v.int = true;
                if bits >= 64 {
                    v.load64 = true;
                }
            }
            Access::StoreInt(_) => {
                v.int = true;
                v.stored = true;
                if bits >= 64 {
                    v.store64 = true;
                } else {
                    v.narrow_store = true;
                }
            }
            Access::StoreConst(_) => {
                if bits >= 64 {
                    v.store64 = true;
                }
            }
            Access::StoreBits(_) => {
                v.bits = true;
                if bits >= 64 {
                    v.store64 = true;
                }
            }
        }
    }

    /// Records that a float operation, not a copy, read a slot's value,
    /// until the frame is solved.
    ///
    /// # Arguments
    ///
    /// * `k` - The slot's offset.
    pub(super) fn note_float_use(&mut self, k: i64) {
        if self.solved.is_none() {
            self.votes.entry(k).or_default().float_use = true;
        }
    }

    /// Returns whether a slot holds an 8-byte integer.
    ///
    /// It was loaded and stored at 64 bits, nothing wider and no float
    /// touched it, and those eight bytes overlap no other slot. A constant
    /// stored narrower does not decide the declaration. A non-constant
    /// store narrower than 64 bits keeps the first access's width.
    ///
    /// # Arguments
    ///
    /// * `k` - The slot's offset.
    pub(super) fn wide(&self, k: i64) -> bool {
        let Some(v) = self.votes.get(&k) else {
            return false;
        };
        if v.float || v.narrow_store || !v.load64 || !v.store64 || v.widths.iter().any(|b| *b > 64)
        {
            return false;
        }
        let end = k.saturating_add(8);
        self.votes.iter().all(|(&o, other)| {
            if o == k {
                return true;
            }
            let len = other.widths.last().map_or(1, |b| i64::from(b / 8).max(1));
            let other_end = o.saturating_add(len);
            other_end <= k || end <= o
        })
    }

    /// Solves the slots' types from the votes recorded so far, and stops
    /// recording.
    ///
    /// # Arguments
    ///
    /// * `literal` - The choice points rendered literally: a slot among
    ///   them is left unsolved.
    pub(super) fn solve(&mut self, literal: &Choices) {
        let spans: Vec<(i64, i64)> = self
            .votes
            .iter()
            .map(|(k, v)| {
                let len = v.widths.last().map_or(1, |b| i64::from(b / 8).max(1));
                (*k, k.saturating_add(len))
            })
            .collect();
        let alone = |k: i64, end: i64| spans.iter().all(|&(o, e)| o == k || e <= k || end <= o);
        let solved = self
            .votes
            .iter()
            .zip(&spans)
            .filter_map(|((k, v), &(_, end))| {
                let ty = match v.widths.iter().collect::<Vec<_>>().as_slice() {
                    [32] => Ty::F32,
                    [64] => Ty::F64,
                    _ => return None,
                };
                let int = v.int || (v.bits && !v.float_use);
                (v.float && !int && alone(*k, end) && !literal.literal(Site::Slot(*k)))
                    .then_some((*k, ty))
            })
            .collect();
        self.solved = Some(solved);
    }

    /// Records that a call hands an object of a COM interface back through
    /// a slot.
    ///
    /// # Arguments
    ///
    /// * `k` - The slot's offset.
    /// * `ty` - The interface pointer type (`IDirect3DDevice9 *`).
    pub(super) fn hold(&mut self, k: i64, ty: &str) {
        let held = self.held.entry(k).or_insert_with(|| Some(ty.to_owned()));
        if held.as_deref() != Some(ty) {
            *held = None;
        }
    }

    /// Records that a slot may hold another object than the COM interface
    /// a call handed back through it.
    ///
    /// # Arguments
    ///
    /// * `k` - The slot's offset.
    pub(super) fn unhold(&mut self, k: i64) {
        self.held.insert(k, None);
    }

    /// Returns the COM interface pointer type a slot holds: calls hand it
    /// back through the slot, they agree on its interface, and the code
    /// itself stores nothing there but constants.
    ///
    /// # Arguments
    ///
    /// * `k` - The slot's offset.
    pub(super) fn held(&self, k: i64) -> Option<&String> {
        let stored = self.votes.get(&k).is_some_and(|v| v.stored);
        self.held.get(&k)?.as_ref().filter(|_| !stored)
    }

    /// Returns the offsets of the slots solved as floats, in order.
    pub(super) fn floats(&self) -> impl Iterator<Item = i64> + '_ {
        self.solved.iter().flat_map(BTreeMap::keys).copied()
    }

    /// Returns the solved type of a slot.
    ///
    /// # Arguments
    ///
    /// * `k` - The slot's offset.
    ///
    /// # Returns
    ///
    /// The float type the slot holds, or `None` when it holds no float or
    /// the frame is not solved yet.
    pub(super) fn ty(&self, k: i64) -> Option<Ty> {
        self.solved.as_ref()?.get(&k).copied()
    }

    /// Returns a store as the slot's solved type spells it: an integer
    /// constant stored to a float slot is the float with those bits. Zero
    /// is the same number either way and stays as it is.
    ///
    /// # Arguments
    ///
    /// * `k` - The slot's offset.
    /// * `ty` - The store's type.
    /// * `v` - The stored value.
    ///
    /// # Returns
    ///
    /// The type and value to store.
    pub(super) fn store(&self, k: i64, ty: Ty, v: Expr) -> (Ty, Expr) {
        match (self.ty(k), v) {
            (Some(f), Expr::Const(bits)) if bits != 0 && f.bits() == ty.bits() => {
                (f, Expr::FConst(bits, f))
            }
            (_, v) => (ty, v),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Access, Choices, Expr, Frame, Site, Ty};
    use crate::analysis::Overlay;

    /// A constant the subnormal heuristic takes for integer bits keeps its
    /// slot an integer, though a copy loads it as a float; a double's bits
    /// do not.
    ///
    /// Below 2^23 a dword constant is such bits and from 2^23 up it is not,
    /// below 2^52 a qword constant.
    ///
    /// # Panics
    ///
    /// When the check fails.
    #[test]
    fn a_subnormal_constant_keeps_its_slot_an_integer() {
        let store = |ty, bits| Access::store(ty, &Expr::Const(bits));
        assert_eq!(store(Ty::U32, 0x40_0000), Access::StoreBits(Ty::U32));
        assert_eq!(store(Ty::U32, 0x80_0000), Access::StoreConst(Ty::U32));
        assert_eq!(store(Ty::U64, 12), Access::StoreBits(Ty::U64));
        let solved = |bits| {
            let mut f = Frame::default();
            f.note(-8, store(Ty::U64, bits));
            f.note(-8, Access::Load(Ty::F64));
            f.solve(&Choices::default());
            f.ty(-8)
        };
        assert_eq!(solved(12), None);
        assert_eq!(solved(0x4004_0000_0000_0000), Some(Ty::F64));
    }

    /// A slot read and written only as a float is solved as one and is a
    /// choice point; rendered literally, it keeps its first access's type.
    ///
    /// # Panics
    ///
    /// When the check fails.
    #[test]
    fn a_literal_slot_is_left_unsolved() {
        let votes = |literal: &Choices| {
            let mut f = Frame::default();
            f.note(-0xc, Access::StoreConst(Ty::U32));
            f.note(-0xc, Access::Load(Ty::F32));
            f.note(-0x10, Access::Load(Ty::U32));
            f.solve(literal);
            f
        };
        let solved = votes(&Choices::default());
        assert_eq!(solved.ty(-0xc), Some(Ty::F32));
        assert_eq!(solved.floats().collect::<Vec<_>>(), [-0xc]);
        let literal = Site::Slot(-0xc).moved(&Overlay::default()).choices;
        let kept = votes(&literal);
        assert_eq!(kept.ty(-0xc), None);
        assert_eq!(kept.floats().count(), 0);
    }

    /// A slot loaded and stored at 64 bits is wide after a constant dword
    /// store. A non-constant narrower store, a float, a 128-bit access, or
    /// a neighbor in those eight bytes is not.
    ///
    /// # Panics
    ///
    /// When the check fails.
    #[test]
    fn a_qword_slot_is_wide_and_a_conflict_is_not() {
        let mut f = Frame::default();
        f.note(-8, Access::StoreConst(Ty::U32));
        f.note(-8, Access::StoreInt(Ty::U64));
        f.note(-8, Access::Load(Ty::U64));
        f.solve(&Choices::default());
        assert!(f.wide(-8));
        assert_eq!(f.ty(-8), None);

        let mut narrow = Frame::default();
        narrow.note(-8, Access::StoreInt(Ty::U32));
        narrow.note(-8, Access::StoreInt(Ty::U64));
        narrow.note(-8, Access::Load(Ty::U64));
        narrow.solve(&Choices::default());
        assert!(!narrow.wide(-8));

        let mut float = Frame::default();
        float.note(-8, Access::StoreFloat(Ty::F64));
        float.note(-8, Access::Load(Ty::F64));
        float.solve(&Choices::default());
        assert!(!float.wide(-8));
        assert_eq!(float.ty(-8), Some(Ty::F64));

        let mut neighbor = Frame::default();
        neighbor.note(-8, Access::StoreInt(Ty::U64));
        neighbor.note(-8, Access::Load(Ty::U64));
        neighbor.note(-4, Access::Load(Ty::U32));
        neighbor.solve(&Choices::default());
        assert!(!neighbor.wide(-8));

        let mut wide_vec = Frame::default();
        wide_vec.note(-16, Access::StoreInt(Ty::U128));
        wide_vec.note(-16, Access::Load(Ty::U64));
        wide_vec.solve(&Choices::default());
        assert!(!wide_vec.wide(-16));
    }
}
