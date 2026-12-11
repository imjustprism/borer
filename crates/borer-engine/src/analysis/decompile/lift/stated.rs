//! What a declaration states of a callee.
//!
//! The prototype an agent stated for a function of the program
//! ([`Overlay::prototypes`](crate::analysis::Overlay::prototypes)), at its
//! entry or at the thunk or slot of an import, else the type library's
//! declaration of an import ([`crate::analysis::typelib`]), say what the
//! call hands back and, for an import, what its constant arguments name.
//!
//! An import has one stated prototype: the project's at its slot, else at
//! its thunks when they agree, else a pack's row for it
//! ([`crate::analysis::packimports`]); thunks that disagree state nothing.
//! Two resolvers read it, both keyed by the address the call reaches:
//! [`declared_at`], which the lifter's result, argument naming and GUID
//! spelling, the call sites read back from a text (`sites`) and the
//! unit's `extern` line ask, and
//! [`prototype_at`], which the lifters of every target (x86, ARM32,
//! ARM64, RISC-V), the signature discovery (`params`) and the
//! `borer://calls` rows ask for the arity, who pops and a variable list.
//! A pack row that states no convention keeps the library's pops, and one
//! no library knows leaves who pops to the code after each call.
//!
//! Other readers still read an import's declaration by its bare name from
//! the built-in library, and so see neither a project's nor a pack's
//! prototype: the types inferred from a callee's parameters
//! (`types::infer`), field names (`fields`), the callee rewrites of the
//! finishing passes (`finish::callee`), the evidence lines (`evidence`),
//! the view's hover (`view::peek`) and the emulator's import stubs.
//!
//! A call's shape is otherwise read from the code: the registers set before
//! it, the registers read after it. A declaration is a claim about the
//! callee instead, so where it rules out a result the code goes on to read,
//! the call says so ([`Call::contradicted`]) and the block it sits in makes
//! no claim of agreement with the binary.

use std::borrow::Cow;

use super::*;
use crate::analysis::decompile::literal::spelled_guid;
use crate::analysis::protos::{CallConv, Proto};
use crate::analysis::prototypes::{Pops, Prototype};
use crate::analysis::sdk;
use crate::analysis::typelib::{self, Decl, Pass};
use crate::analysis::utypes::UserType;
use crate::program::Arch;

/// What a declaration states a callee hands back.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::analysis::decompile) enum Returns {
    /// Nothing: a `void` function.
    Nothing,
    /// An integer or a pointer in the return register, of this many bits.
    Int(u8),
    /// A float in the float return register (`xmm0`, or `st0` on a 32-bit
    /// target), of this many bits.
    Float(u8),
}

impl Returns {
    /// Reads what a return type passes as.
    ///
    /// # Arguments
    ///
    /// * `pass` - The type's pass; `None` (a name the library does not
    ///   know) is a word in the return register.
    /// * `word` - The machine word in bits.
    pub(in crate::analysis::decompile) fn of(pass: Option<Pass>, word: u8) -> Self {
        match pass {
            Some(Pass::Void) => Self::Nothing,
            Some(Pass::Float(bits)) => Self::Float(bits),
            Some(p @ (Pass::Int { .. } | Pass::Pointer)) => Self::Int(p.bits(word)),
            None => Self::Int(word),
        }
    }

    /// Narrows what the code after a call reads to what the declaration
    /// lets it read.
    ///
    /// # Arguments
    ///
    /// * `rax` - The code reads the integer return register.
    /// * `float` - The code reads the float return register (and not the
    ///   integer one).
    ///
    /// # Returns
    ///
    /// `(rax is a result, the float register is a result, the code reads a
    /// register the declaration says holds no result)`.
    pub(in crate::analysis::decompile) fn filter(
        self,
        rax: bool,
        float: bool,
    ) -> (bool, bool, bool) {
        match self {
            Self::Nothing => (false, false, rax || float),
            Self::Int(_) => (rax, false, float),
            Self::Float(_) => (false, float, rax),
        }
    }
}

/// What declares the callee a call reaches through an import, strongest
/// first ([`declared_at`]).
#[derive(Debug, Clone, Copy)]
pub(crate) enum Declared<'a> {
    /// A prototype the project states for it, at the thunk or the slot the
    /// call reaches. It replaces the library's row whole: its constant
    /// groups and parameter types go with it.
    Stated(&'a Proto),
    /// The type library's row for the import's name.
    Library(&'static Decl),
}

impl<'a> Declared<'a> {
    /// Returns how each fixed parameter passes, in order.
    ///
    /// Only a stated prototype reads the overlay's user types, so a
    /// library row's caller is not let go of by an edit of a type.
    ///
    /// # Arguments
    ///
    /// * `overlay` - The overlay, whose user types a stated type may name.
    /// * `word` - The machine word in bits.
    /// * `format` - The calling binary's format.
    pub(crate) fn passes(
        &self,
        overlay: &crate::analysis::Overlay,
        word: u8,
        format: BinaryFormat,
    ) -> Vec<Option<Pass>> {
        match self {
            Self::Stated(p) => {
                let types: &BTreeMap<String, UserType> = &overlay.types;
                p.params
                    .iter()
                    .map(|q| q.ty.pass(types, word, format))
                    .collect()
            }
            Self::Library(d) => d
                .params
                .iter()
                .map(|q| typelib::pass_of(q.ty, word, format))
                .collect(),
        }
    }

    /// Returns how the result passes, [`Pass::Void`] for none.
    ///
    /// # Arguments
    ///
    /// * `overlay` - The overlay, whose user types a stated type may name;
    ///   read only for a stated prototype ([`Declared::passes`]).
    /// * `word` - The machine word in bits.
    /// * `format` - The calling binary's format.
    pub(crate) fn ret_pass(
        &self,
        overlay: &crate::analysis::Overlay,
        word: u8,
        format: BinaryFormat,
    ) -> Option<Pass> {
        match self {
            Self::Stated(p) => p
                .ret
                .as_ref()
                .map_or(Some(Pass::Void), |t| t.pass(&overlay.types, word, format)),
            Self::Library(d) => typelib::pass_of(d.ret, word, format),
        }
    }

    /// Returns the result type as spelled, `void` for none.
    pub(crate) fn ret_type(&self) -> Cow<'a, str> {
        match self {
            Self::Stated(p) => p
                .ret
                .as_ref()
                .map_or(Cow::Borrowed("void"), |t| Cow::Owned(t.spell())),
            Self::Library(d) => Cow::Borrowed(d.ret),
        }
    }

    /// Returns each fixed parameter's type as spelled, in order.
    pub(crate) fn param_types(&self) -> Vec<Cow<'a, str>> {
        match self {
            Self::Stated(p) => p.params.iter().map(|q| Cow::Owned(q.ty.spell())).collect(),
            Self::Library(d) => d.params.iter().map(|q| Cow::Borrowed(q.ty)).collect(),
        }
    }

    /// Returns the constant group parameter `i` takes its values from; a
    /// stated prototype names none.
    ///
    /// # Arguments
    ///
    /// * `i` - The parameter's index among the fixed ones.
    pub(crate) fn group(&self, i: usize) -> Option<&'static str> {
        match self {
            Self::Stated(_) => None,
            Self::Library(d) => d.params.get(i)?.group,
        }
    }

    /// Returns the constant group a caller compares the result with; a
    /// stated prototype names none.
    pub(crate) fn ret_group(&self) -> Option<&'static str> {
        match self {
            Self::Stated(_) => None,
            Self::Library(d) => d.ret_group,
        }
    }
}

/// Returns what declares the import a call reaches.
///
/// That is a prototype stated for the import ([`stated_import`]), else the
/// type library's row for the import's name.
///
/// # Arguments
///
/// * `program` - The loaded image, for its format and architecture.
/// * `analysis` - The analysis, for a thunk's name and slot.
/// * `overlay` - The overlay, whose prototypes are read by key through
///   [`crate::analysis::reads::Tracked::get`], so an edit of one lets go of
///   the texts that read it.
/// * `names` - The import name tables ([`import_tables`]).
/// * `memo` - What the project states, by slot, as this reader found it.
/// * `reached` - The callee's entry or the import slot the call goes
///   through.
///
/// # Returns
///
/// The declaration, or `None` when `reached` is no import, or one nothing
/// declares for the binary's platform.
pub(crate) fn declared_at<'a>(
    program: &Program,
    analysis: &'a crate::analysis::Analysis,
    overlay: &'a crate::analysis::Overlay,
    names: &ImportNames,
    memo: &ImportsStated<'a>,
    reached: u64,
) -> Option<Declared<'a>> {
    let raw = import_raw(analysis, names, reached)?;
    match stated_import(program, analysis, overlay, names, memo, raw, reached) {
        Some(p) => Some(Declared::Stated(p)),
        None => typelib::declared(crate::analysis::bare_name(raw), program.format)
            .map(Declared::Library),
    }
}

/// Most thunks of one slot whose prototypes [`slot_stated`] reads by key.
///
/// Past it the prototypes are read whole, once, so neither the work nor a
/// text's read-set grows with the thunks a file holds.
const THUNKS_KEYED: usize = 16;

/// What the project states for each import slot one reader has asked
/// about ([`project_stated`]).
///
/// A reader is one text's lift, its call sites or its unit. Every later
/// ask at the slot is one lookup, so the many questions a lift asks at
/// each call do not each walk the slot's thunks.
#[derive(Default, Clone)]
pub(crate) struct ImportsStated<'a>(std::cell::RefCell<BTreeMap<u64, Project<'a>>>);

/// What one lift knows of the imports: the name tables, taken from the
/// memo the first time it reads them, and what the project states for
/// each slot it asked about.
pub(crate) type LiftImports<'a> = (
    std::sync::OnceLock<std::sync::Arc<ImportNames>>,
    ImportsStated<'a>,
);

/// What the project states for one import ([`project_stated`]).
#[derive(Clone, Copy)]
enum Project<'a> {
    /// One prototype, at the slot or at every thunk of it that has one.
    Stated(&'a Proto),
    /// Thunks of the slot carry prototypes that differ: what the user
    /// means is not known, so nothing is stated, a pack's row included.
    Ambiguous,
    /// No prototype at the slot or any thunk of it.
    Unstated,
}

/// Returns what the project states for the import a call reaches, the
/// same whether the call goes through the slot or a thunk of it.
///
/// The prototype at the slot wins, even over thunks that state another:
/// the slot is the import itself, a thunk only a way to it. Else the one
/// the slot's thunks agree on ([`same_shape`]), printed with the names
/// the lowest thunk gives; thunks that differ leave no one of them the
/// user's meaning, so they state nothing. A prototype at the entry of a
/// function of the program's own is
/// that function's, not an import's, so such a function reaches no slot.
/// The answer for a slot is worked out once per `memo` ([`slot_stated`]).
///
/// # Arguments
///
/// * `analysis` - The analysis, for the function at `reached`.
/// * `overlay` - The overlay holding the prototypes.
/// * `names` - The import name tables, with each slot's thunks.
/// * `memo` - The answers this reader has had, by slot.
/// * `reached` - The thunk's entry or the slot.
fn project_stated<'a>(
    analysis: &crate::analysis::Analysis,
    overlay: &'a crate::analysis::Overlay,
    names: &ImportNames,
    memo: &ImportsStated<'a>,
    reached: u64,
) -> Project<'a> {
    let slot = match analysis.function(reached).map(|f| f.thunk) {
        Some(Some(slot)) => slot,
        Some(None) => return Project::Unstated,
        None => reached,
    };
    if let Some(&p) = memo.0.borrow().get(&slot) {
        return p;
    }
    let p = slot_stated(overlay, names, slot);
    memo.0.borrow_mut().insert(slot, p);
    p
}

/// Returns what the project states for the import at `slot`.
///
/// The slot's own prototype is read by key. Of up to [`THUNKS_KEYED`]
/// thunks each prototype is read by key too, so an edit elsewhere lets go
/// of no text that reads these; past it the prototypes are read whole and
/// the smaller of them and the thunks is walked, each looked up in the
/// other, so the work is the smaller count times a logarithm.
///
/// # Arguments
///
/// * `overlay` - The overlay holding the prototypes.
/// * `names` - The import name tables, with each slot's thunks in address
///   order.
/// * `slot` - The import's address-table slot.
fn slot_stated<'a>(
    overlay: &'a crate::analysis::Overlay,
    names: &ImportNames,
    slot: u64,
) -> Project<'a> {
    if let Some(p) = overlay.prototypes.get(&slot) {
        return Project::Stated(p);
    }
    let thunks = names.thunks.get(&slot).map_or(&[][..], Vec::as_slice);
    if thunks.len() <= THUNKS_KEYED {
        return agreed(thunks.iter().filter_map(|t| overlay.prototypes.get(t)));
    }
    let all: &BTreeMap<u64, Proto> = &overlay.prototypes;
    if all.len() < thunks.len() {
        agreed(
            all.iter()
                .filter(|(at, _)| thunks.binary_search(at).is_ok())
                .map(|(_, p)| p),
        )
    } else {
        agreed(thunks.iter().filter_map(|t| all.get(t)))
    }
}

/// Returns what prototypes stated at a slot's thunks, in address order,
/// state together: the first when all agree, nothing when two differ.
///
/// # Arguments
///
/// * `stated` - The prototypes, by their thunks' addresses.
fn agreed<'a>(stated: impl Iterator<Item = &'a Proto>) -> Project<'a> {
    let mut found = None;
    for p in stated {
        match found {
            Some(q) if !same_shape(p, q) => return Project::Ambiguous,
            Some(_) => {}
            None => found = Some(p),
        }
    }
    found.map_or(Project::Unstated, Project::Stated)
}

/// Tells whether two prototypes state the same call.
///
/// The return type, the convention, variadic and each parameter's type
/// decide. Parameter names do not change what a call passes, so they do
/// not; a convention stated against one left out still differs.
///
/// # Arguments
///
/// * `p` - One prototype.
/// * `q` - The other.
fn same_shape(p: &Proto, q: &Proto) -> bool {
    p.ret == q.ret
        && p.conv == q.conv
        && p.variadic == q.variadic
        && p.params.len() == q.params.len()
        && p.params.iter().zip(&q.params).all(|(a, b)| a.ty == b.ty)
}

/// Returns the prototype stated for an import: the project's
/// ([`project_stated`]), else a pack's row for it, when the target can
/// count its parameters ([`counts_on`]).
///
/// # Arguments
///
/// * `program` - The loaded image, for its architecture and format.
/// * `analysis` - The analysis, for the function at `reached` and the
///   packs' rows.
/// * `overlay` - The overlay holding the prototypes and user types.
/// * `names` - The import name tables ([`import_tables`]).
/// * `memo` - What the project states, by slot, as this reader found it.
/// * `raw` - The import's symbol name ([`import_raw`]).
/// * `reached` - The thunk's entry or the slot.
///
/// # Returns
///
/// The prototype, or `None` when nothing is stated, the thunks disagree,
/// or the target cannot count what is stated.
pub(in crate::analysis::decompile) fn stated_import<'a>(
    program: &Program,
    analysis: &'a crate::analysis::Analysis,
    overlay: &'a crate::analysis::Overlay,
    names: &ImportNames,
    memo: &ImportsStated<'a>,
    raw: &str,
    reached: u64,
) -> Option<&'a Proto> {
    let p = match project_stated(analysis, overlay, names, memo, reached) {
        Project::Stated(p) => p,
        Project::Ambiguous => return None,
        Project::Unstated => analysis.pack_imports.proto(raw)?,
    };
    counts_on(p, overlay, program).then_some(p)
}

/// Tells whether the call positions a stated prototype's parameters take
/// on the target are the stack words [`passed`] counts.
///
/// They are, but on ARM32 and RV32, whose calls read the count as
/// argument registers: there a parameter that is not one integer or
/// pointer word (a 64-bit integer takes an aligned pair, a float a VFP
/// register) would be read from the wrong ones, so such a prototype
/// declares nothing.
///
/// # Arguments
///
/// * `p` - The stated prototype.
/// * `overlay` - The overlay, whose user types a stated type may name.
/// * `program` - The loaded image, for its architecture and format.
fn counts_on(p: &Proto, overlay: &crate::analysis::Overlay, program: &Program) -> bool {
    match program.arch {
        Arch::Arm | Arch::RiscV32 => p.params.iter().all(|q| {
            matches!(
                q.ty.pass(&overlay.types, 32, program.format),
                Some(Pass::Pointer | Pass::Int { bits: ..=32, .. })
            )
        }),
        Arch::X86 | Arch::X86_64 | Arch::Arm64 | Arch::RiscV64 | Arch::Unknown => true,
    }
}

/// Returns what declares the import a call in the function being lifted
/// reaches ([`declared_at`]).
///
/// # Arguments
///
/// * `ctx` - The program, its analysis and the overlay.
/// * `reached` - The callee's entry or the import slot the call goes
///   through.
pub(in crate::analysis::decompile) fn callee_declared<'c>(
    ctx: &'c Ctx<'_>,
    reached: Option<u64>,
) -> Option<Declared<'c>> {
    declared_at(
        ctx.program,
        ctx.analysis,
        ctx.overlay,
        import_names(ctx),
        &ctx.imports.1,
        reached?,
    )
}

/// Returns the type library's declaration of the import a call reaches,
/// when nothing stated replaces it.
///
/// # Arguments
///
/// * `ctx` - The program and its analysis.
/// * `reached` - The callee's entry or the import slot the call goes
///   through.
///
/// # Returns
///
/// The declaration, or `None` when the call reaches no import the library
/// declares for the binary's platform, or a prototype is stated for it.
pub(in crate::analysis::decompile) fn library_decl(
    ctx: &Ctx<'_>,
    reached: Option<u64>,
) -> Option<&'static Decl> {
    match callee_declared(ctx, reached)? {
        Declared::Library(d) => Some(d),
        Declared::Stated(_) => None,
    }
}

/// Returns each parameter with the argument position it starts at, up to
/// the first whose slots the target leaves unknown.
///
/// Those are the positions the text and a call site's arguments use: the
/// stack words before it on 32-bit x86, where a 64-bit integer or a
/// `double` takes two ([`typelib::words32`]); its index on 64-bit targets;
/// and on ARM32 one slot per word, a 64-bit integer taking an even pair of
/// slots (AAPCS: `r0:r1` or `r2:r3`, else 8-aligned stack words, the first
/// of which is slot 4). A miss beats a false pairing, so no parameter from
/// the first one of unknown slots on gets a position: a structure passed
/// by value or a type the library does not know (except on Microsoft x64,
/// where every parameter takes one slot, a large one by hidden reference),
/// a float on ARM32 (its VFP register is no position), a 64-bit or float
/// value on RV32, and every parameter of an unknown architecture.
///
/// # Arguments
///
/// * `passes` - How each parameter passes, read at the target's word
///   ([`Declared::passes`]).
/// * `arch` - The calling code's architecture.
/// * `format` - The calling binary's format.
///
/// # Returns
///
/// `(position, parameter index)` per parameter placed, in order.
pub(crate) fn param_positions(
    passes: &[Option<Pass>],
    arch: Arch,
    format: BinaryFormat,
) -> Vec<(usize, usize)> {
    let mut out = Vec::with_capacity(passes.len());
    let mut at = 0usize;
    for (i, pass) in passes.iter().enumerate() {
        let (start, slots) = match arch {
            Arch::X86 => match pass {
                Some(p) => (at, typelib::words32(Some(*p))),
                None => break,
            },
            Arch::X86_64 if crate::analysis::runtime::microsoft(arch, format) => (at, 1),
            Arch::X86_64 | Arch::Arm64 | Arch::RiscV64 => match pass {
                Some(_) => (at, 1),
                None => break,
            },
            Arch::Arm => match pass {
                Some(Pass::Pointer | Pass::Int { bits: ..=32, .. }) => (at, 1),
                Some(Pass::Int { .. }) => (at.next_multiple_of(2), 2),
                Some(Pass::Float(_) | Pass::Void) | None => break,
            },
            Arch::RiscV32 => match pass {
                Some(Pass::Pointer | Pass::Int { bits: ..=32, .. }) => (at, 1),
                Some(Pass::Int { .. } | Pass::Float(_) | Pass::Void) | None => break,
            },
            Arch::Unknown => break,
        };
        out.push((start, i));
        at = start + slots;
    }
    out
}

/// Reads a library declaration as the arity a call passes ([`passed`]).
///
/// The callee pops when the declaration's convention says so (`WINAPI` is
/// `__stdcall`), the caller for a `__cdecl` one: the C library, POSIX and
/// every variadic function.
///
/// # Arguments
///
/// * `decl` - The declaration.
/// * `bitness` - 32 or 64.
/// * `format` - The calling binary's format.
pub(in crate::analysis::decompile) fn library_prototype(
    decl: &Decl,
    bitness: u32,
    format: BinaryFormat,
) -> Prototype {
    let word = u8::try_from(bitness).unwrap_or(64);
    let passes: Vec<Option<Pass>> = decl
        .params
        .iter()
        .map(|p| typelib::pass_of(p.ty, word, format))
        .collect();
    let pops = match decl.conv {
        typelib::Conv::Stdcall | typelib::Conv::Fastcall if !decl.variadic => Pops::Callee,
        typelib::Conv::Cdecl | typelib::Conv::Stdcall | typelib::Conv::Fastcall => Pops::Caller,
    };
    passed(&passes, bitness, pops, decl.variadic)
}

/// Reads a prototype stated for an import as the arity a call passes
/// ([`passed`]), its types read with the overlay's user types.
///
/// Who pops is the stated convention's (the caller for a variadic list),
/// else `base`'s, else [`Pops::Unstated`]: a convention nobody states
/// stays unknown. A callee that pops states how much only when every
/// parameter's size is known: one passed by a value borer cannot size (a
/// structure or union, whose pass is `None`) leaves the pop
/// [`Pops::Unstated`], for the code after the call to decide, while the
/// arity still counts it one word. A stated `__thiscall` or `__fastcall`, whose register
/// parameters a [`Prototype`] does not represent, and a `base` taking
/// `this` (a C++ method's mangled name) keep `base`.
///
/// # Arguments
///
/// * `stated` - The stated prototype.
/// * `types` - The overlay's user types.
/// * `bitness` - 32 or 64.
/// * `format` - The calling binary's format.
/// * `base` - What the import's name declares ([`prototype_at`]).
///
/// # Returns
///
/// The prototype, or `base` where the stated one is not counted.
pub(in crate::analysis::decompile) fn stated_prototype(
    stated: &Proto,
    types: &BTreeMap<String, UserType>,
    bitness: u32,
    format: BinaryFormat,
    base: Option<Prototype>,
) -> Option<Prototype> {
    if base.is_some_and(|b| b.this) {
        return base;
    }
    let pops = match stated.conv {
        Some(CallConv::Thiscall | CallConv::Fastcall) => return base,
        Some(CallConv::Cdecl) => Pops::Caller,
        Some(CallConv::Stdcall) if !stated.variadic => Pops::Callee,
        Some(CallConv::Stdcall) => Pops::Caller,
        None if stated.variadic => Pops::Caller,
        None => base.map_or(Pops::Unstated, |b| b.pops),
    };
    let word = u8::try_from(bitness).unwrap_or(64);
    let passes: Vec<Option<Pass>> = stated
        .params
        .iter()
        .map(|p| p.ty.pass(types, word, format))
        .collect();
    let pops = match pops {
        Pops::Callee if passes.contains(&None) => Pops::Unstated,
        Pops::Callee | Pops::Caller | Pops::Unstated => pops,
    };
    Some(passed(&passes, bitness, pops, stated.variadic))
}

/// Counts what a call passes for parameters that pass so.
///
/// On a 64-bit target a parameter is one position, a float one in a vector
/// register; on a 32-bit target it is the stack words it takes (two for a
/// 64-bit integer or a `double`).
///
/// # Arguments
///
/// * `passes` - How each fixed parameter passes.
/// * `bitness` - 32 or 64.
/// * `pops` - Who pops the stack arguments.
/// * `variadic` - A variable argument list follows.
fn passed(passes: &[Option<Pass>], bitness: u32, pops: Pops, variadic: bool) -> Prototype {
    let params = if bitness == 32 {
        passes.iter().map(|p| typelib::words32(*p)).sum()
    } else {
        passes.len()
    };
    let floats = passes
        .iter()
        .take(8)
        .enumerate()
        .filter(|(_, p)| matches!(p, Some(Pass::Float(_))))
        .fold(0u8, |m, (i, _)| m | (1 << i));
    Prototype {
        params: u8::try_from(params).unwrap_or(u8::MAX),
        this: false,
        pops,
        hidden_return: false,
        variadic,
        floats,
    }
}

/// Returns what a declaration states a callee hands back: the prototype
/// stated for the function the call enters, else what declares the import
/// it reaches ([`callee_declared`]).
///
/// # Arguments
///
/// * `ctx` - The program, its analysis and the overlay.
/// * `target` - The callee's entry when the call names a function.
/// * `reached` - The callee's entry or the import slot the call goes
///   through.
///
/// # Returns
///
/// What it hands back, or `None` when nothing declares the callee; a
/// compiler runtime helper ([`runtime_helper`]) is declared by its
/// prototype.
pub(in crate::analysis::decompile) fn stated_returns(
    ctx: &Ctx<'_>,
    target: Option<u64>,
    reached: Option<u64>,
) -> Option<Returns> {
    let word = u8::try_from(ctx.bitness).unwrap_or(64);
    if let Some(p) = target.and_then(|t| ctx.overlay.prototypes.get(&t)) {
        return Some(p.ret.as_ref().map_or(Returns::Nothing, |ty| {
            Returns::of(ty.pass(&ctx.overlay.types, word, ctx.program.format), word)
        }));
    }
    callee_declared(ctx, reached)
        .map(|d| Returns::of(d.ret_pass(ctx.overlay, word, ctx.program.format), word))
        .or_else(|| {
            let h = runtime_helper(ctx, reached?)?;
            let (bits, float) = crate::analysis::runtime::returns(
                h,
                ctx.bitness,
                crate::analysis::runtime::microsoft(ctx.program.arch, ctx.program.format),
            )?;
            Some(if float {
                Returns::Float(bits)
            } else {
                Returns::Int(bits)
            })
        })
}

/// Reads a constant argument as the text renders it: decimal, `0x` hex, or
/// either negated (the two's complement of the magnitude).
///
/// # Arguments
///
/// * `text` - One rendered argument.
///
/// # Returns
///
/// The value, or `None` when the argument is not a bare number.
pub(in crate::analysis::decompile) fn arg_value(text: &str) -> Option<u64> {
    let (negative, digits) = match text.strip_prefix('-') {
        Some(rest) => (true, rest),
        None => (false, text),
    };
    let v = match digits.strip_prefix("0x") {
        Some(hex) => u64::from_str_radix(hex, 16).ok()?,
        None if digits.bytes().all(|b| b.is_ascii_digit()) => digits.parse::<u64>().ok()?,
        None => return None,
    };
    Some(if negative { v.wrapping_neg() } else { v })
}

/// Spells a value read as a signed integer of `bits` as a negative number,
/// when it is one of small magnitude.
///
/// # Arguments
///
/// * `v` - The value.
/// * `bits` - The integer's width (8 to 64).
///
/// # Returns
///
/// `-N`, or `None` when the value is not negative at that width or its
/// magnitude passes `0xffff`, which reads better as hex.
fn negative(v: u64, bits: u8) -> Option<String> {
    /// The largest magnitude written as a negative number.
    const NEGATIVE_MAX: u64 = 0xffff;
    let mask = if bits >= 64 {
        u64::MAX
    } else {
        (1u64 << bits) - 1
    };
    let top = 1u64 << (bits.clamp(1, 64) - 1);
    let magnitude = v.wrapping_neg() & mask;
    (v & top != 0 && magnitude <= NEGATIVE_MAX).then(|| format!("-{magnitude}"))
}

/// Whether the code after a call shows how many words it popped
/// ([`Exec::stack_after`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::analysis::decompile) enum Popped {
    /// The code shows it: the straight-line code after the call reaches
    /// the `ret` with the stack pointer known, where it must stand at the
    /// return address.
    Shown,
    /// The `ret` is reached as for [`Popped::Shown`], but a later call on
    /// the way pops what its prototype states, not what its own code
    /// proves: the count rests on that claim as much as on this call's.
    Shared,
    /// Nothing after the call shows it; the count is read for want of
    /// evidence.
    Assumed,
}

impl Popped {
    /// Returns how a count the `ret` shows stands.
    ///
    /// # Arguments
    ///
    /// * `shared` - Whether a later call on the way pops a count its own
    ///   code does not prove.
    pub(super) const fn at_ret(shared: bool) -> Self {
        if shared { Self::Shared } else { Self::Shown }
    }
}

impl Exec<'_, '_> {
    /// Returns what a call pops: the bytes its callee is stated to pop
    /// ([`stated_pop`]), else the words the code after it shows
    /// ([`Exec::stack_after`]), whose arguments it records.
    ///
    /// A prototype stated for an import, by the project or a pack, is a
    /// claim the code can contradict. Where the code after the call shows
    /// another count ([`Popped::Shown`]), the code decides the stack and
    /// the call says the declaration is contradicted
    /// ([`Call::contradicted`]), so no block it sits in claims agreement
    /// with the binary. Where the code shows nothing, the stated pop
    /// stands. A library declaration and a function's own `ret` are not
    /// checked. The `ret` blames this call only when its pop is the one
    /// claim the stack there rests on: the call is in the function's entry
    /// block, no call before it in the block and none after it on the way
    /// to the `ret` pops a count its callee's own code does not prove
    /// ([`Popped::Shared`]). Elsewhere the blame cannot be pinned this
    /// cheaply, so the stated pop stands. The calling function's own
    /// signature is still discovered with the stated pop ([`stated_pop`]
    /// in `params`), so where the call is contradicted the signature may
    /// count parameters the text does not read.
    ///
    /// # Arguments
    ///
    /// * `instr` - The call.
    /// * `target` - The callee's entry, when the call names it.
    /// * `reached` - The callee's entry or the import slot the call goes
    ///   through.
    ///
    /// # Returns
    ///
    /// `(stated, read)`: the bytes the callee is stated to pop, or else the
    /// words the code reads it popping.
    pub(super) fn call_pops(
        &mut self,
        instr: &Instruction,
        target: Option<u64>,
        reached: Option<u64>,
    ) -> (Option<u32>, Option<u32>) {
        let stated = stated_pop(self.ctx, target, reached);
        let x86 = self.ctx.bitness == 32;
        let proved = x86 && self.pop_proved(target);
        let alone = self.entry && !self.pop_unproved;
        self.pop_unproved |= !proved;
        let claimed = stated.is_some()
            && x86
            && !proved
            && matches!(
                callee_declared(self.ctx, reached),
                Some(Declared::Stated(_))
            );
        let after = (stated.is_none() || claimed).then(|| self.stack_after(instr));
        let word = u32::try_from(self.ctx.conv.word).unwrap_or(4);
        match (stated, after) {
            (Some(bytes), Some((args, popped, Popped::Shown)))
                if alone && popped.saturating_mul(word) != bytes =>
            {
                self.stated_contradicted = true;
                self.set_args_pushed(args);
                (None, Some(popped))
            }
            (Some(bytes), _) => (Some(bytes), None),
            (None, Some((args, popped, _))) => {
                self.set_args_pushed(args);
                (None, Some(popped))
            }
            (None, None) => (None, None),
        }
    }

    /// Tells whether a callee's own code proves what it pops: it is a
    /// function of the program whose `ret` says ([`function_pop`]).
    ///
    /// # Arguments
    ///
    /// * `target` - The callee's entry, when the call names it.
    pub(super) fn pop_proved(&self, target: Option<u64>) -> bool {
        target
            .and_then(|t| self.ctx.analysis.function(t))
            .is_some_and(|f| function_pop(self.ctx, f, TAIL_DEPTH).is_some())
    }

    /// Notes the type a declared callee whose result the text binds
    /// returns (its stated prototype's, else what declares the import it
    /// reaches), when the type is as wide as the word and no float: the
    /// variable holding only such results is declared of it
    /// ([`Ctx::result_types`]).
    ///
    /// # Arguments
    ///
    /// * `target` - The callee's entry when the call names a function.
    /// * `reached` - The callee's entry or the import slot the call goes
    ///   through.
    /// * `callee` - The callee as the call renders it.
    pub(in crate::analysis::decompile) fn note_result_type(
        &mut self,
        target: Option<u64>,
        reached: Option<u64>,
        callee: &str,
    ) {
        let word = u8::try_from(self.ctx.bitness).unwrap_or(64);
        let format = self.ctx.program.format;
        let Some((pass, group, spelled)) = target
            .and_then(|t| self.ctx.overlay.prototypes.get(&t))
            .map(Declared::Stated)
            .or_else(|| callee_declared(self.ctx, reached))
            .map(|d| {
                let pass = d.ret_pass(self.ctx.overlay, word, format);
                let typed =
                    pass.is_some_and(|p| p.bits(word) == word && !matches!(p, Pass::Float(_)));
                (
                    pass,
                    d.ret_group(),
                    typed.then(|| d.ret_type().into_owned()),
                )
            })
        else {
            return;
        };
        if let Some(group) = group {
            let bits = pass.map_or(word, |p| p.bits(word));
            self.ctx
                .result_groups
                .insert(callee.to_owned(), (group, bits.max(8)));
        }
        if let Some(spelled) = spelled {
            self.ctx.result_types.insert(callee.to_owned(), spelled);
        }
    }

    /// Renders a call's constant arguments by what the callee's declaration
    /// says they are ([`callee_declared`]).
    ///
    /// A parameter that takes a constant group names its value by the group
    /// ([`typelib::render`]), at the width the parameter's type passes; a
    /// pointer parameter passed zero is `NULL`, a `REFIID` or `GUID *`
    /// passed an address in a read-only section keeps the address and
    /// names the IID or spells the GUID in a comment ([`spelled_guid`]; an
    /// SDK IID at its one home is already `&IID_<Name>`), and a signed one
    /// passed a
    /// small negative value at its width is that negative number (`-1` for
    /// an `int` set as `0xffffffff`). Only bare numbers change:
    /// an expression, a string or a named global stays as it was. The value
    /// the call is recorded with is the number, which is what the check
    /// against the binary compares; the name is its spelling.
    ///
    /// # Arguments
    ///
    /// * `reached` - The callee's entry or the import slot the call goes
    ///   through.
    /// * `args` - The rendered arguments, in order.
    pub(in crate::analysis::decompile) fn name_arguments(
        &self,
        reached: Option<u64>,
        args: &mut [String],
    ) {
        let Some(decl) = callee_declared(self.ctx, reached) else {
            return;
        };
        let word = u8::try_from(self.ctx.bitness).unwrap_or(64);
        let format = self.ctx.program.format;
        let passes = decl.passes(self.ctx.overlay, word, format);
        let types = decl.param_types();
        for (at, i) in param_positions(&passes, self.ctx.program.arch, format) {
            let Some(arg) = args.get_mut(at) else {
                continue;
            };
            let Some(v) = arg_value(arg) else {
                continue;
            };
            let pass = passes.get(i).copied().flatten();
            let guid = types.get(i).is_some_and(|t| sdk::guid_pointer(t));
            let named = match (decl.group(i).and_then(typelib::group), pass) {
                (Some(g), _) => typelib::render(g, v, pass.map_or(word, |p| p.bits(word)).max(8)),
                (None, Some(Pass::Pointer)) if v == 0 => Some("NULL".to_owned()),
                (None, Some(Pass::Pointer)) if guid => {
                    spelled_guid(self.ctx.program, self.ctx.analysis, v)
                }
                (None, Some(Pass::Int { bits, signed: true })) => negative(v, bits),
                (None, _) => None,
            };
            if let Some(text) = named {
                *arg = text;
            }
        }
    }
}

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod many_thunks;

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests {
    use super::{Returns, arg_value, negative, param_positions};
    use crate::analysis::typelib::{self, Pass};
    use crate::program::{Arch, BinaryFormat};

    /// Returns the positions `param_positions` gives parameters typed
    /// `types` on `arch` in `format`.
    ///
    /// # Arguments
    ///
    /// * `types` - The parameter types, in order.
    /// * `arch` - The calling code's architecture.
    /// * `format` - The calling binary's format.
    fn positions(types: &[&'static str], arch: Arch, format: BinaryFormat) -> Vec<usize> {
        let word = if matches!(arch, Arch::X86 | Arch::Arm | Arch::RiscV32) {
            32
        } else {
            64
        };
        let passes: Vec<Option<Pass>> = types
            .iter()
            .map(|ty| typelib::pass_of(ty, word, format))
            .collect();
        param_positions(&passes, arch, format)
            .into_iter()
            .map(|(at, _)| at)
            .collect()
    }

    /// On Microsoft x64 a structure by value takes one slot like any other
    /// parameter; System V may split one over two, so pairing stops there.
    #[test]
    fn a_structure_by_value_takes_one_slot_only_on_microsoft_x64() {
        let types = ["CLSID", "REFIID", "void **"];
        assert_eq!(positions(&types, Arch::X86_64, BinaryFormat::Pe), [0, 1, 2]);
        assert_eq!(
            positions(&types, Arch::X86_64, BinaryFormat::Raw),
            [0, 1, 2]
        );
        assert_eq!(
            positions(&types, Arch::X86_64, BinaryFormat::Elf),
            [0usize; 0]
        );
    }

    /// On ARM32 a 64-bit integer starts at an even slot and takes two.
    ///
    /// AAPCS pairs registers and aligns the stack; 32-bit x86 counts the
    /// same declaration in plain stack words. A float there stops the
    /// pairing, as RV32 does at the 64-bit integer.
    #[test]
    fn a_64_bit_integer_takes_an_even_pair_on_arm32() {
        let types = ["int", "ULONGLONG", "const GUID *"];
        assert_eq!(positions(&types, Arch::Arm, BinaryFormat::Pe), [0, 2, 4]);
        assert_eq!(positions(&types, Arch::X86, BinaryFormat::Pe), [0, 1, 3]);
        assert_eq!(positions(&types, Arch::RiscV32, BinaryFormat::Elf), [0]);
        let floats = ["int", "double", "int"];
        assert_eq!(positions(&floats, Arch::Arm, BinaryFormat::Pe), [0]);
    }

    /// Arguments read back as the renderer writes numbers; anything else
    /// is no constant.
    #[test]
    fn arguments_read_back_as_numbers() {
        assert_eq!(arg_value("3"), Some(3));
        assert_eq!(arg_value("0x80000000"), Some(0x8000_0000));
        assert_eq!(arg_value("-1"), Some(u64::MAX));
        assert_eq!(arg_value("-0x10"), Some(0u64.wrapping_sub(0x10)));
        assert_eq!(arg_value("rax"), None);
        assert_eq!(arg_value("L\"x\""), None);
        assert_eq!(arg_value("0x"), None);
    }

    /// A signed parameter's small negative value reads as negative at its
    /// width; a positive one, or a large magnitude, does not.
    #[test]
    fn signed_values_read_as_negative_at_their_width() {
        assert_eq!(negative(0xffff_ffff, 32).as_deref(), Some("-1"));
        assert_eq!(negative(u64::MAX, 32).as_deref(), Some("-1"));
        assert_eq!(negative(0xffff_fff6, 32).as_deref(), Some("-10"));
        assert_eq!(negative(0x7fff_ffff, 32), None);
        assert_eq!(negative(0x8000_0000, 32), None);
        assert_eq!(negative(u64::MAX, 64).as_deref(), Some("-1"));
        assert_eq!(negative(0xff, 8).as_deref(), Some("-1"));
    }

    /// A declared result narrows what the code reads, and says when the
    /// code reads a register the declaration rules out.
    #[test]
    fn a_declared_result_narrows_the_reads() {
        assert_eq!(Returns::of(Some(Pass::Void), 64), Returns::Nothing);
        assert_eq!(Returns::of(Some(Pass::Pointer), 32), Returns::Int(32));
        assert_eq!(Returns::of(None, 64), Returns::Int(64));
        assert_eq!(Returns::Nothing.filter(false, true), (false, false, true));
        assert_eq!(Returns::Nothing.filter(false, false), (false, false, false));
        assert_eq!(Returns::Int(32).filter(true, false), (true, false, false));
        assert_eq!(Returns::Int(32).filter(false, true), (false, false, true));
        assert_eq!(Returns::Float(64).filter(false, true), (false, true, false));
        assert_eq!(Returns::Float(64).filter(true, false), (false, false, true));
    }

    /// Returns an x86-64 PE image of `bytes`, its code at 0x401000 and its
    /// data page at `slot`, importing `import` at `slot`.
    ///
    /// # Arguments
    ///
    /// * `bytes` - The image: 0x1000 bytes of code, then the data page.
    /// * `slot` - The data page's address and the import's slot.
    /// * `import` - The import's symbol name, `<module>!<name>`.
    fn importing(bytes: Vec<u8>, slot: u64, import: &str) -> crate::program::Program {
        use crate::program::{Program, Section, Symbol, SymbolKind};
        let mut p = Program::raw(
            bytes,
            Arch::X86_64,
            0x40_0000,
            Some(0x40_1000),
            vec![
                Section::mapped(".text", 0x40_1000, 0, 0x1000, false, true),
                Section::mapped(".rdata", slot, 0x1000, 0x1000, false, false),
            ],
        );
        p.format = BinaryFormat::Pe;
        p.symbols = vec![Symbol {
            name: import.to_owned(),
            addr: slot,
            kind: SymbolKind::Import,
        }];
        p
    }

    /// An import's declaration reads the prototype stated at its slot by
    /// key, so an edit of that prototype lets go of exactly the results
    /// that read it.
    #[test]
    fn a_stated_import_prototype_is_read_by_key() {
        use crate::analysis::protos::Proto;
        use crate::analysis::reads::{Field, recording};
        use crate::analysis::{Analysis, Overlay};
        let slot = 0x40_2000;
        let p = importing(vec![0xc3; 0x2000], slot, "fake.dll!Foo");
        let a = Analysis::compute(&p);
        let names = super::import_tables(&p, &a);
        let mut o = Overlay::default();
        o.prototypes
            .insert(slot, Proto::parse("int Foo(int a)").expect("a prototype"));
        let (stated, read) = recording(|| {
            matches!(
                super::declared_at(&p, &a, &o, &names, &super::ImportsStated::default(), slot),
                Some(super::Declared::Stated(_))
            )
        });
        assert!(stated);
        assert_eq!(read.keys().collect::<Vec<_>>(), [(Field::Prototypes, slot)]);
        assert!(!read.whole(Field::Prototypes));
    }

    /// A call to an import the type library declares, with nothing stated,
    /// reads none of the user types: an edit of a type lets go of no text
    /// that only calls the SDK.
    #[test]
    fn a_library_call_reads_no_user_types() {
        use crate::analysis::reads::{Field, recording};
        use crate::analysis::{Analysis, Overlay};
        let slot = 0x40_2000;
        let mut bytes = vec![0u8; 0x2000];
        let code = [
            0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
            0xb9, 0x64, 0x00, 0x00, 0x00, // ASM: mov ecx,100
            0xff, 0x15, 0xf1, 0x0f, 0x00, 0x00, // ASM: call [rip+0xff1]
            0x48, 0x83, 0xc4, 0x28, // ASM: add rsp,0x28
            0xc3, // ASM: ret
        ];
        bytes[..code.len()].copy_from_slice(&code);
        let p = importing(bytes, slot, "KERNEL32.dll!Sleep");
        let a = Analysis::compute(&p);
        let o = Overlay::default();
        let (text, read) = recording(|| {
            crate::analysis::decompile::decompile(&p, &a, &o, 0x40_1000).expect("decompiles")
        });
        assert!(text.contains("Sleep(100);"), "{text}");
        assert!(!read.whole(Field::Types), "{text}");
    }
}
