//! Casts as C reads them: the type a conversion spells, and the operand
//! text a conversion to a float reads.

use std::borrow::Cow;

use super::*;

/// Renders `(ty)e`, the cast of `e` to `ty` that `kind` makes.
///
/// A sign extension under it reads as the signed field it is, and a float
/// truncated to an integer narrower than `ty` zero-extends through that
/// width's unsigned type, as the machine's register does. An encoding of
/// an integer reads its bits ([`render_bitcast`]).
///
/// # Arguments
///
/// * `e` - The value.
/// * `ty` - The target type.
/// * `kind` - The conversion.
/// * `n` - Name resolution.
pub(super) fn render_cast(e: &Expr, ty: Ty, kind: CastKind, n: &Names<'_>) -> (String, u8) {
    let es = match kind {
        CastKind::Float(FloatCast::FromInt(sign)) => {
            integer_operand(e, sign, operand(e, Ty::U64, n, true))
        }
        CastKind::Float(FloatCast::Encoding) if !float_cut(e) => {
            return match signed_cast(e).filter(|from| from.bits() < ty.bits()) {
                Some(_) => render_bitcast(&IntCast::Zext.cast(e.clone(), Ty::U64), ty, n),
                None => render_bitcast(e, ty, n),
            };
        }
        CastKind::Int(IntCast::Zext | IntCast::Trunc) => {
            operand(&bits_of(e, n), ty, n, ty.bits() > 32)
        }
        CastKind::Int(IntCast::FromFloat(_))
        | CastKind::Float(FloatCast::Resize | FloatCast::Encoding) => operand(e, ty, n, true),
    };
    (format!("({}){es}", cast_name(ty, kind)), UNARY)
}

/// Returns the text of `e` as the operand of a cast to `ty`, at cast
/// precedence.
///
/// A sign extension reads as the signed field it is, and a float truncated
/// to an integer narrower than `ty` zero-extends through that width's
/// unsigned type, as the machine's register does.
///
/// # Arguments
///
/// * `e` - The value.
/// * `ty` - The type it is cast to.
/// * `n` - Name resolution.
/// * `wide` - The cast reads the bits above the low 32 of `e`.
pub(in crate::analysis::decompile) fn operand(
    e: &Expr,
    ty: Ty,
    n: &Names<'_>,
    wide: bool,
) -> String {
    let (es, ep) = match e {
        Expr::Sext(inner, bits) => (sext_operand(inner, *bits, n, false), UNARY),
        other => other.render_in(n, false, false, wide),
    };
    let es = if ep < UNARY { format!("({es})") } else { es };
    match signed_cast(e).filter(|from| from.bits() < ty.bits()) {
        Some(from) => format!("({}){es}", from.name()),
        None => es,
    }
}

/// Returns `e` as the bits an integer operation reads of it.
///
/// A parameter declared `float`, in a register or on the stack, reads as
/// `*(uint32_t*)&a1` and a `double` one as `*(uint64_t*)&a1`
/// ([`Names::float_params`]), since C has no integer operator on a float
/// and its cast to an integer converts the number; a float-to-integer
/// conversion ([`IntCast::FromFloat`]) reads the number, and does not
/// call this. Any other value is itself.
///
/// # Arguments
///
/// * `e` - The operand.
/// * `n` - Name resolution, which knows the float parameters.
pub(in crate::analysis::decompile) fn bits_of<'e>(e: &'e Expr, n: &Names<'_>) -> Cow<'e, Expr> {
    let param = match e {
        Expr::Var(Key::Param(i)) => Some(*i),
        Expr::Var(Key::Slot(off)) => n.stack_param(*off),
        _ => None,
    };
    let bits = match param.and_then(|i| n.float_params.get(&i)) {
        Some(Ty::F32) => Some(Ty::U32),
        Some(Ty::F64) => Some(Ty::U64),
        Some(Ty::U8 | Ty::U16 | Ty::U32 | Ty::U64 | Ty::U128) | None => None,
    };
    match bits {
        Some(ty) => Cow::Owned(Expr::Bitcast(Box::new(e.clone()), ty)),
        None => Cow::Borrowed(e),
    }
}

/// Returns an operand of `op` as `op` reads it: an integer operator reads
/// a float parameter's bits ([`bits_of`]), and a float one its operand as
/// it is.
///
/// # Arguments
///
/// * `op` - The operator.
/// * `e` - The operand.
/// * `n` - Name resolution.
pub(super) fn bits_in<'e>(op: Op, e: &'e Expr, n: &Names<'_>) -> Cow<'e, Expr> {
    if op.is_float() {
        Cow::Borrowed(e)
    } else {
        bits_of(e, n)
    }
}

/// Returns the C type a cast to `ty` by `kind` spells.
///
/// A conversion that makes a signed integer ([`CastKind::signed`]) spells
/// the signed type of `ty`'s width; every other cast spells `ty` itself,
/// so a zero extension or a truncation is the unsigned value the machine's
/// bits are.
///
/// # Arguments
///
/// * `ty` - The target type.
/// * `kind` - The conversion.
pub(super) fn cast_name(ty: Ty, kind: CastKind) -> &'static str {
    if kind.signed() {
        signed_ty(ty.bits())
    } else {
        ty.name()
    }
}

/// Returns the left operand of a logical shift, quotient or remainder
/// whose text is signed, cast to the unsigned type C computes it in.
///
/// A float truncated to an integer narrower than the word zero-extends
/// through that width's unsigned type. Under a quotient or a remainder by
/// a signed divisor it widens to the word too, so that C converts the
/// divisor to the operation's unsigned width rather than to its own.
///
/// # Arguments
///
/// * `l` - The left operand.
/// * `r` - The right operand.
/// * `op` - The operator.
/// * `word` - The machine word in bytes.
/// * `cast` - Casts the left operand's text to a type.
pub(super) fn unsigned_left(
    l: &Expr,
    r: &Expr,
    op: Op,
    word: i64,
    cast: impl FnOnce(&str) -> String,
) -> String {
    let word = if word == 4 { Ty::U32 } else { Ty::U64 };
    let from = signed_cast(l).unwrap_or(word);
    let ls = cast(from.name());
    if op != Op::Shr && from != word && signed_text(r) {
        format!("({}){ls}", word.name())
    } else {
        ls
    }
}

/// Returns the type of a cast whose text is signed ([`cast_name`]).
///
/// # Arguments
///
/// * `e` - The expression.
pub(super) fn signed_cast(e: &Expr) -> Option<Ty> {
    let Expr::Cast(_, ty, kind) = e else {
        return None;
    };
    kind.signed().then_some(*ty)
}

/// Tells whether an encoding's operand is a bitwise cut of a float.
///
/// The cut prints under the float cast as the encoding (`(double)(a1 &
/// mask)`): C has no bitwise operators on floats, so the cast cannot read
/// as a conversion of the number. Any other operand is an integer, whose
/// cast C would convert.
///
/// # Arguments
///
/// * `e` - The encoding's operand.
fn float_cut(e: &Expr) -> bool {
    matches!(e, Expr::Bin(Op::And | Op::Or | Op::Xor, l, r) if l.is_float() || r.is_float())
}

/// Returns the text of the integer a conversion to a float reads, cast to
/// the 64-bit integer type of the conversion's sign unless its text
/// already reads as that value ([`reads_as`]).
///
/// The conversion reads a 64-bit integer: a 32-bit source is already
/// sign- or zero-extended under it.
///
/// # Arguments
///
/// * `e` - The integer.
/// * `sign` - Whether the conversion reads it signed.
/// * `text` - Its text, at cast precedence.
fn integer_operand(e: &Expr, sign: Sign, text: String) -> String {
    if reads_as(e, sign) {
        return text;
    }
    let ty = match sign {
        Sign::Signed => signed_ty(64),
        Sign::Unsigned => Ty::U64.name(),
    };
    format!("({ty}){text}")
}

/// Tells whether C reads the text of a conversion's integer operand as
/// the 64-bit value the conversion reads at `sign`.
///
/// A value narrower than 64 bits that is zero-extended (a narrow load, an
/// unsigned cast, a mask to 32 bits or fewer, a truth value, a float
/// truncated to a narrower integer, which zero-extends through its
/// unsigned type) is the same number at either sign, and so is a constant
/// an `int` holds. A sign extension is the signed number, and a 64-bit
/// load or cast is the number of its own sign. Anything else may print
/// at the other sign: a constant past `INT_MAX` prints in hex, unsigned.
///
/// # Arguments
///
/// * `e` - The integer.
/// * `sign` - Whether the conversion reads it signed.
fn reads_as(e: &Expr, sign: Sign) -> bool {
    let unsigned = sign == Sign::Unsigned;
    match e {
        Expr::Const(c) => *c < 1 << 31,
        Expr::Cond(_) => true,
        Expr::Sext(..) => !unsigned,
        Expr::Deref(_, t)
        | Expr::Bitcast(_, t)
        | Expr::Cast(_, t, CastKind::Int(IntCast::Zext | IntCast::Trunc)) => {
            matches!(t, Ty::U8 | Ty::U16 | Ty::U32) || unsigned && *t == Ty::U64
        }
        Expr::Cast(_, t, CastKind::Int(IntCast::FromFloat(_))) => t.bits() < 64 || !unsigned,
        Expr::Bin(Op::And, _, m) => matches!(**m, Expr::Const(c) if u32::try_from(c).is_ok()),
        Expr::Cast(
            _,
            _,
            CastKind::Float(FloatCast::FromInt(_) | FloatCast::Resize | FloatCast::Encoding),
        )
        | Expr::Var(_)
        | Expr::Str(_)
        | Expr::Sp(_)
        | Expr::Bin(..)
        | Expr::Un(..)
        | Expr::Ternary(..)
        | Expr::Call(..)
        | Expr::Helper(..)
        | Expr::FConst(..) => false,
    }
}

/// Returns the type the left operand of `l op r` is cast to where C
/// computes it narrower than the machine ([`computes_narrow`]).
///
/// That is `uint64_t` in a 64-bit context, and `unsigned int` in a
/// 32-bit one for a computation in `int`, whose shift into bit 31 is
/// undefined.
///
/// # Arguments
///
/// * `address` - The text is an address, which C computes in the word.
/// * `op` - The operator.
/// * `l` - The left operand.
/// * `r` - The right operand.
/// * `wide` - Whether the upper 32 bits are read.
/// * `word` - The machine word in bytes.
pub(super) fn widen_to(
    address: bool,
    op: Op,
    l: &Expr,
    r: &Expr,
    wide: bool,
    word: i64,
) -> Option<&'static str> {
    match (!address).then(|| computes_narrow(op, l, r)).flatten() {
        Some(Narrow::Int | Narrow::UInt) if wide && word == 8 => Some("uint64_t"),
        Some(Narrow::Int) if !wide => Some("uint32_t"),
        Some(Narrow::Int | Narrow::UInt) | None => None,
    }
}

/// Returns the narrow C type in which C computes a 64-bit left shift,
/// product, sum or difference of the machine, when its text there loses
/// bits the machine keeps.
///
/// In `int` a result loses bits past 31, in `unsigned int` past 32. A
/// difference C computes in `unsigned int` wraps at 2^32 where the
/// machine's borrows from the upper half, and so does a sum of a 32-bit
/// operand, where the machine's carries into it; one in `int` goes below
/// zero, which a 64-bit read sign-extends to the machine's wrapped value,
/// so it is not narrow.
///
/// # Arguments
///
/// * `op` - The operator.
/// * `l` - The left operand: the value shifted, for a shift.
/// * `r` - The right operand.
pub(super) fn computes_narrow(op: Op, l: &Expr, r: &Expr) -> Option<Narrow> {
    matches!(op, Op::Shl | Op::Mul | Op::Add | Op::Sub)
        .then(|| narrow_loss(op, l, r, c_narrow(l), c_narrow(r)))
        .flatten()
}
