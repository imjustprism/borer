//! Parameters and the frame: which registers and stack slots a function reads
//! as arguments, and its prologue.

use super::*;
use crate::analysis::members::{Receiver::This, asserts_a_member};
use crate::analysis::protos::CallConv;
use crate::analysis::typelib::Pass;
use lift::Homes;

/// Accesses through one parameter: the widths and offsets seen.
#[derive(Default)]
struct Seen {
    /// Access widths, in bytes.
    widths: BTreeSet<usize>,
    /// Displacements from the pointer.
    offsets: BTreeSet<i64>,
    /// The register was used as an address at all.
    addressed: bool,
    /// An access added an index register to it ([`Witness::Walk`]).
    walk: Option<Witness>,
}

impl Seen {
    /// Records a load or store through the pointer.
    ///
    /// # Arguments
    ///
    /// * `instr` - The access.
    /// * `at` - How far the register holding the pointer is past it.
    /// * `bitness` - Decoder bitness (32 or 64).
    fn see(&mut self, instr: &Instruction, at: i64, bitness: u32) {
        self.addressed = true;
        if instr.memory_index() != Register::None {
            self.walk = Some(Witness::Walk);
        }
        self.widths.insert(instr.memory_size().size());
        self.offsets
            .insert(at.saturating_add(crate::disasm::displacement(instr, bitness)));
    }
}

/// Infers which parameters are pointers, from the function dereferencing
/// them, and which parameters are floating point, from the function
/// reading them as such.
///
/// A parameter rendered `uint64_t` that the function dereferences is not a
/// number, and saying so is the difference between a signature a reader can
/// use and one that is merely not wrong about the width. The evidence is the
/// code's own: a memory access based on the register, or a `lea` taking the
/// address of a field through it. A multi-byte `nop` names a memory operand
/// it never reads (`nop word [rax+rax]` pads a loop head), so it is no
/// evidence.
///
/// A stack parameter the function loads as a `float` or a `double` (`fld`,
/// `movss`, `movsd`, or any instruction reading its slot at one of those
/// widths) is that, not a word that merely holds its bits: a 32-bit
/// function returning `double` in `st0` that does `fld dword [ebp+0xc]`
/// returns its second argument widened from a `float`. One width read
/// names the type; reads at both widths name none, and a parameter the
/// function also dereferences stays a pointer. A parameter arriving in a
/// vector register is typed the same way, by the precision the scalar
/// instructions reading it name ([`vector_read_bytes`]), through whole
/// register copies (`movapd xmm2, xmm1`) as well, within the block that
/// made the copy: blocks are read in address order, not along their
/// edges, so a copy is not believed in a branch it may not reach.
///
/// A parameter reaches a register in its argument register, or loaded from
/// its stack slot: `mov eax, [ebp+8]` then `[eax+0x10]` is a field of the
/// first stack argument. The slot is placed against the stack pointer as
/// [`block_depths`] follows it, directly or through a register holding a
/// copy of it (`mov ebp, esp`).
///
/// The pointee is named only when the accesses agree: one width at offset
/// zero is a pointer to that, and anything else is a `void *` whose shape
/// `borer://layout` can propose. A register is only believed while it still
/// holds the argument, so an access after the function reuses it says
/// nothing.
///
/// # Arguments
///
/// * `ctx` - The rendering context, for the bitness and the parameter list.
/// * `code` - The function's instructions, by block.
/// * `succs` - Successor block indices per block.
/// * `entry` - Index of the entry block.
///
/// # Returns
///
/// The inferred C type per parameter position, for the parameters that are
/// pointers or floating point: a register parameter's convention slot, a
/// stack parameter's slot counted on past the argument registers. A
/// `double` on a 32-bit stack takes its slot and the next.
pub(super) fn param_types(
    ctx: &Ctx<'_>,
    code: &[Vec<Instruction>],
    succs: &[Vec<usize>],
    entry: usize,
) -> BTreeMap<usize, String> {
    let word = ctx.conv.word;
    let first = word + ctx.conv.shadow;
    let position_of = |o: i64| {
        (o >= first && (o - first) % word == 0)
            .then(|| usize::try_from((o - first) / word).ok())
            .flatten()
            .map(|n| ctx.conv.args.len() + n)
    };
    let mut holds: BTreeMap<Register, (usize, i64)> = BTreeMap::new();
    for r in &ctx.params {
        if let Some(p) = ctx.conv.param_pos(*r, &ctx.params) {
            holds.insert(*r, (p, 0));
        }
    }
    for (r, p) in vector_params(ctx) {
        holds.insert(lift::canon(r, ctx.bitness), (p, 0));
    }
    let depths = block_depths(ctx, code, succs, entry);
    let mut seen: BTreeMap<usize, Seen> = BTreeMap::new();
    let mut floats: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();
    let mut factory = InstructionInfoFactory::new();
    let mut frame: BTreeMap<Register, i64> = BTreeMap::new();
    for (instrs, depth) in code.iter().zip(&depths) {
        let mut sp = *depth;
        let mut copies = Vec::new();
        for instr in instrs {
            let moved = sp_move(ctx, &mut factory, instr);
            if instr.mnemonic() == Mnemonic::Nop {
                continue;
            }
            let base = lift::canon(instr.memory_base(), ctx.bitness);
            let stack_at = |r: Register| {
                if r.full_register() == Register::RSP {
                    sp
                } else {
                    frame.get(&r).copied()
                }
            };
            if instr.memory_base() != Register::None
                && let Some((param, at)) = holds.get(&base).copied()
            {
                let slot = seen.entry(param).or_default();
                if instr.mnemonic() != Mnemonic::Lea {
                    slot.see(instr, at, ctx.bitness);
                }
            }
            let dst = (instr.op0_kind() == OpKind::Register)
                .then(|| lift::canon(instr.op0_register(), ctx.bitness));
            let direct = instr.memory_index() == Register::None;
            let address =
                || stack_at(base).map(|a| a + crate::disasm::displacement(instr, ctx.bitness));
            let (to_frame, loaded) = match (instr.mnemonic(), dst) {
                (Mnemonic::Mov, Some(_)) if instr.op1_kind() == OpKind::Register => (
                    stack_at(lift::canon(instr.op1_register(), ctx.bitness)),
                    None,
                ),
                (Mnemonic::Lea, Some(_)) if direct => (address(), None),
                (Mnemonic::Mov, Some(_))
                    if direct
                        && instr.op1_kind() == OpKind::Memory
                        && usize::try_from(ctx.conv.word)
                            .is_ok_and(|w| w == instr.memory_size().size()) =>
                {
                    (None, address().and_then(position_of))
                }
                _ => (None, None),
            };
            let carried = if instr.mnemonic() == Mnemonic::Lea {
                holds.get(&base).copied().map(|(p, at)| {
                    (
                        p,
                        at.saturating_add(crate::disasm::displacement(instr, ctx.bitness)),
                    )
                })
            } else if matches!(
                instr.mnemonic(),
                Mnemonic::Mov
                    | Mnemonic::Movaps
                    | Mnemonic::Movapd
                    | Mnemonic::Movups
                    | Mnemonic::Movupd
                    | Mnemonic::Movdqa
                    | Mnemonic::Movdqu
            ) && instr.op1_kind() == OpKind::Register
            {
                holds
                    .get(&lift::canon(instr.op1_register(), ctx.bitness))
                    .copied()
            } else {
                None
            };
            let info = factory.info(instr);
            if let Some(bytes) = vector_read_bytes(instr) {
                for ur in info.used_registers() {
                    let r = lift::canon(ur.register(), ctx.bitness);
                    if r.is_vector_register()
                        && matches!(ur.access(), OpAccess::Read | OpAccess::ReadWrite)
                        && let Some(&(p, 0)) = holds.get(&r)
                    {
                        floats.entry(p).or_default().insert(bytes);
                    }
                }
            }
            if let Some(bytes) = float_width(instr)
                && direct
                && info
                    .used_memory()
                    .iter()
                    .any(|m| matches!(m.access(), OpAccess::Read | OpAccess::CondRead))
                && let Some(p) = address().and_then(position_of)
            {
                floats.entry(p).or_default().insert(bytes);
            }
            for ur in info.used_registers() {
                if matches!(
                    ur.access(),
                    OpAccess::Write | OpAccess::ReadWrite | OpAccess::CondWrite
                ) {
                    let r = lift::canon(ur.register(), ctx.bitness);
                    holds.remove(&r);
                    frame.remove(&r);
                }
            }
            drop_clobbered(ctx, instr, &mut holds);
            if let Some(d) = dst {
                if let Some(moved) = carried.or(loaded.map(|p| (p, 0))) {
                    holds.insert(d, moved);
                    copies.extend(d.is_vector_register().then_some(d));
                }
                if let Some(a) = to_frame {
                    frame.insert(d, a);
                }
            }
            sp = sp.zip(moved).map(|(s, m)| s + m);
        }
        for r in copies {
            holds.remove(&r);
        }
    }
    finish_param_types(ctx, code, entry, seen, floats)
}

/// Assembles the parameter type map from pointer accesses, float lane widths,
/// and 64-bit 4-byte prologue frame spills.
fn finish_param_types(
    ctx: &Ctx<'_>,
    code: &[Vec<Instruction>],
    entry: usize,
    seen: BTreeMap<usize, Seen>,
    floats: BTreeMap<usize, BTreeSet<usize>>,
) -> BTreeMap<usize, String> {
    let mut types: BTreeMap<usize, String> = seen
        .into_iter()
        .filter(|(_, s)| s.addressed)
        .map(|(p, s)| (p, pointee_type(&s.widths, &s.offsets, s.walk).to_owned()))
        .collect();
    for (p, widths) in floats {
        let ty = match widths.into_iter().collect::<Vec<_>>().as_slice() {
            [4] => "float",
            [8] => "double",
            _ => continue,
        };
        types.entry(p).or_insert_with(|| ty.to_owned());
    }
    for (p, witness) in home_spills(ctx, code, entry) {
        let ty = match witness {
            Witness::WideSpill => word_type(64),
            Witness::NarrowSpill => "uint32_t",
            Witness::Walk | Witness::SteppedCopy => continue,
        };
        types.entry(p).or_insert_with(|| ty.to_owned());
    }
    let at = code.get(entry).and_then(|c| c.first()).map(Instruction::ip);
    let widened = at
        .and_then(|a| ctx.analysis.wide_args.get(&a))
        .filter(|_| ctx.bitness == 64);
    for &r in widened
        .into_iter()
        .flatten()
        .filter_map(|&s| ctx.conv.args.get(usize::from(s)))
    {
        if let Some(p) = ctx
            .conv
            .param_pos(r, &ctx.params)
            .filter(|_| ctx.params.contains(&r))
        {
            types.entry(p).or_insert_with(|| word_type(64).to_owned());
        }
    }
    types
}

/// What the code shows of a parameter's width, or of a pointer's walk.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Witness {
    /// An unoptimized build stored the whole 64-bit register to the
    /// parameter's home slot: the parameter is 64 bits wide.
    WideSpill,
    /// The home slot took only the low 32 bits: the parameter is 32 bits.
    NarrowSpill,
    /// An access added an index register to the pointer, or moved it as it
    /// went (pre- or post-index): it walks memory.
    Walk,
    /// A copy of the pointer is stepped by a constant and read through.
    SteppedCopy,
}

/// Returns the parameters an unoptimized build spills to their home slot.
///
/// A spill is the first read of a 64-bit target's incoming register, in
/// the entry block before it is overwritten or clobbered by a call: a store
/// of 8 or 4 bytes. An 8-byte store to the frame (`rbp` or `rsp` based)
/// reads the whole register, which the convention leaves undefined above an
/// `int`'s 32 bits, so the parameter was 64 bits whatever its uses truncate
/// it to ([`Witness::WideSpill`]). That says nothing in a variadic function,
/// or in a prologue that homes every argument register as a word whatever
/// it holds (a varargs save area): there no 8-byte spill is a witness. A
/// 4-byte store says 32 bits ([`Witness::NarrowSpill`]) only when nothing
/// else reads the register, and not in a lone block that calls nothing,
/// where it is a field store more than a spill.
///
/// # Returns
///
/// Per parameter position spilled, what the spill shows.
fn home_spills(ctx: &Ctx<'_>, code: &[Vec<Instruction>], entry: usize) -> BTreeMap<usize, Witness> {
    let mut out = BTreeMap::new();
    let Some(entry_code) = code.get(entry).filter(|_| ctx.bitness == 64) else {
        return out;
    };
    let leaf = code.len() == 1 && !entry_code.iter().any(|i| i.mnemonic() == Mnemonic::Call);
    let mut factory = InstructionInfoFactory::new();
    for &r in &ctx.params {
        let Some(pos) = ctx.conv.param_pos(r, &ctx.params) else {
            continue;
        };
        let canon = lift::canon(r, 64);
        let (mut spilled, mut bad) = (None, false);
        for instr in entry_code {
            let is_spill = instr.mnemonic() == Mnemonic::Mov
                && instr.op0_kind() == OpKind::Memory
                && instr.op1_kind() == OpKind::Register
                && matches!(instr.memory_size().size(), 4 | 8)
                && lift::canon(instr.op1_register(), 64) == canon;
            let forwarded = matches!(
                instr.flow_control(),
                FlowControl::Call
                    | FlowControl::IndirectCall
                    | FlowControl::UnconditionalBranch
                    | FlowControl::IndirectBranch
            ) && (instr.flow_control() == FlowControl::IndirectCall
                || lift::forwarded_reads(ctx, &mut factory, instr).contains(&canon));
            let info = factory.info(instr);
            let reads = forwarded
                || info.used_registers().iter().any(|u| {
                    lift::canon(u.register(), 64) == canon
                        && matches!(u.access(), OpAccess::Read | OpAccess::ReadWrite)
                });
            let kills = info.used_registers().iter().any(|u| {
                lift::canon(u.register(), 64) == canon
                    && u.register().size() >= 4
                    && u.access() == OpAccess::Write
            });
            if reads {
                if is_spill && spilled.is_none() {
                    let frame = matches!(instr.memory_base(), Register::RBP | Register::RSP);
                    spilled = Some((instr.memory_size().size() == 8, frame));
                } else {
                    bad = true;
                    break;
                }
            }
            if kills || instr.mnemonic() == Mnemonic::Call {
                break;
            }
        }
        match spilled {
            Some((true, true)) => {
                out.insert(pos, Witness::WideSpill);
            }
            Some((false, _)) if !bad && !leaf => {
                let other_read = code.iter().enumerate().any(|(idx, instrs)| {
                    idx != entry && block_reads_before_kill(ctx, &mut factory, instrs, canon)
                });
                if !other_read {
                    out.insert(pos, Witness::NarrowSpill);
                }
            }
            Some(_) | None => {}
        }
    }
    let homes_all =
        ctx.conv.args.len() == out.values().filter(|w| **w == Witness::WideSpill).count();
    if ctx.variadic || homes_all {
        out.retain(|_, w| *w != Witness::WideSpill);
    }
    out
}

/// Tells whether `instrs` reads `canon` before overwriting it or calling.
fn block_reads_before_kill(
    ctx: &Ctx<'_>,
    factory: &mut InstructionInfoFactory,
    instrs: &[Instruction],
    canon: Register,
) -> bool {
    for instr in instrs {
        let forwarded = matches!(
            instr.flow_control(),
            FlowControl::Call
                | FlowControl::IndirectCall
                | FlowControl::UnconditionalBranch
                | FlowControl::IndirectBranch
        ) && (instr.flow_control() == FlowControl::IndirectCall
            || lift::forwarded_reads(ctx, factory, instr).contains(&canon));
        let info = factory.info(instr);
        if forwarded
            || info.used_registers().iter().any(|u| {
                lift::canon(u.register(), 64) == canon
                    && matches!(u.access(), OpAccess::Read | OpAccess::ReadWrite)
            })
        {
            return true;
        }
        if info.used_registers().iter().any(|u| {
            lift::canon(u.register(), 64) == canon
                && u.register().size() >= 4
                && u.access() == OpAccess::Write
        }) || instr.mnemonic() == Mnemonic::Call
        {
            return false;
        }
    }
    false
}

/// The width in bytes of the float an instruction's memory operand is.
///
/// # Arguments
///
/// * `instr` - The instruction.
fn float_width(instr: &Instruction) -> Option<usize> {
    match instr.memory_size() {
        crate::isa::x86::MemorySize::Float32 => Some(4),
        crate::isa::x86::MemorySize::Float64 => Some(8),
        _ => None,
    }
}

/// Forgets the parameters a call leaves in no register: the registers
/// the convention does not preserve across one hold the callee's values
/// after it, though no operand of the call names them.
///
/// # Arguments
///
/// * `ctx` - The rendering context, for the convention.
/// * `instr` - The instruction.
/// * `holds` - The registers holding a parameter, by register.
fn drop_clobbered(
    ctx: &Ctx<'_>,
    instr: &Instruction,
    holds: &mut BTreeMap<Register, (usize, i64)>,
) {
    if instr.mnemonic() == Mnemonic::Call {
        holds.retain(|r, _| {
            ctx.conv
                .callee_saved
                .iter()
                .any(|s| lift::canon(*s, ctx.bitness) == *r)
        });
    }
}

/// The precision a scalar float instruction reads its vector registers at,
/// in bytes.
///
/// A conversion names its source after `cvt` or `cvtt` (`cvtsd2ss` reads a
/// double, `cvtsi2sd` an integer); any other scalar instruction names it
/// as its suffix (`ucomisd`, `movss`). A packed double instruction names a
/// double too (`andpd`, `movapd`): no compiler picks one for singles. A
/// packed single one names none, since compilers use `andps` and `movaps`
/// on doubles as well, and an integer one names none. A move into a
/// general register reads the width it moves: `movd` a single, `movq` a
/// double.
///
/// # Arguments
///
/// * `instr` - The instruction.
fn vector_read_bytes(instr: &Instruction) -> Option<usize> {
    let to_general = instr.op1_kind() == OpKind::Register
        && instr.op1_register().is_vector_register()
        && instr.op0_kind() == OpKind::Register
        && !instr.op0_register().is_vector_register();
    match instr.mnemonic() {
        Mnemonic::Movd | Mnemonic::Vmovd if to_general => return Some(4),
        Mnemonic::Movq | Mnemonic::Vmovq if to_general => return Some(8),
        _ => {}
    }
    let name = format!("{:?}", instr.mnemonic()).to_ascii_lowercase();
    let name = name
        .strip_prefix('v')
        .filter(|n| n.starts_with("cvt"))
        .unwrap_or(&name);
    let lane = match name
        .strip_prefix("cvtt")
        .or_else(|| name.strip_prefix("cvt"))
    {
        Some(rest) => rest.get(..2)?,
        None => name.get(name.len().checked_sub(2)?..)?,
    };
    match lane {
        "ss" => Some(4),
        "sd" | "pd" => Some(8),
        _ => None,
    }
}

/// Names what a pointer points at, from the accesses made through it.
///
/// One width at offset zero is a pointer to a value of that width, and
/// bytes read from the start on through a computed index or a moving
/// pointer are bytes, which a byte pointer's arithmetic counts as the text
/// does. Several widths, several offsets, or one offset away from the
/// start is a structure, and `void *` says so without inventing a layout;
/// `borer://layout` proposes one from the same evidence. Bytes at two
/// constant offsets are a structure's byte fields as much as a string's
/// first characters, so they make no byte pointer without the walk. A
/// `uint32_t *` read only at 0x14 would make the text's
/// `*(uint32_t*)(a2 + 0x14)` read, in C, the element at byte 0x50.
///
/// # Arguments
///
/// * `widths` - Access widths in bytes.
/// * `offsets` - Offsets from the pointer.
/// * `walk` - What shows the pointer walks memory, rather than reading at
///   constant offsets ([`Witness::Walk`], [`Witness::SteppedCopy`]); `None`
///   when nothing does.
///
/// # Returns
///
/// The pointee type as C source.
pub(super) fn pointee_type(
    widths: &BTreeSet<usize>,
    offsets: &BTreeSet<i64>,
    walk: Option<Witness>,
) -> &'static str {
    let walked = match walk {
        Some(Witness::Walk | Witness::SteppedCopy) => true,
        Some(Witness::WideSpill | Witness::NarrowSpill) | None => false,
    };
    let one = widths.iter().copied().next().filter(|_| widths.len() == 1);
    match (one, offsets.len() == 1 && offsets.contains(&0)) {
        (Some(1), only) if only || (walked && offsets.contains(&0)) => "uint8_t *",
        (Some(2), true) => "uint16_t *",
        (Some(4), true) => "uint32_t *",
        (Some(8), true) => "uint64_t *",
        _ => "void *",
    }
}

/// Returns the state at the function's entry.
///
/// The parameters sit in their registers, a 32-bit function's vector
/// arguments included ([`vector_params`]); a funclet also has `ebp` at its
/// parent's frame, the word below the parent's return address, so the
/// parent's locals read under the parent's names. A position the
/// signature lists below a parameter the body reads holds a parameter
/// too, even when the body only passes it on: a thunk that hands `rdx`,
/// `r8` and the `r9` it reads to its callee takes `a2` and `a3`, and its
/// call passes them by those names, not as registers no line set. On
/// System V the integer positions are the integer registers in order
/// when the signature lists no float, so each one it lists holds its
/// parameter (bash's `sv_execignore(name)` hands `name` on in `rdi`
/// untouched); with a float among them, where it falls among the
/// integers is unknown, and only the positions up to the last integer the
/// body reads are filled.
///
/// # Arguments
///
/// * `ctx` - The convention, the parameters and the funclet, if any.
pub(super) fn entry_env(ctx: &Ctx<'_>) -> Env {
    let mut env = Env::entry_with_params(ctx.conv, &ctx.params);
    let ints = if ctx.conv.float_seq && ctx.arg_floats != 0 {
        ctx.conv.float_base(&ctx.params)
    } else {
        ctx.arg_count
    };
    for (i, r) in ctx.conv.args.iter().enumerate().take(ints) {
        let float = (!ctx.conv.float_seq)
            .then(|| ctx.conv.float_args.get(i))
            .flatten();
        if ctx.params.contains(r) || float.is_some_and(|f| ctx.params.contains(f)) {
            continue;
        }
        if let Ok(pos) = u8::try_from(i) {
            env.vals.insert(Key::Reg(*r), Expr::Var(Key::Param(pos)));
            env.unset.remove(&Key::Reg(*r));
        }
    }
    for (r, i) in vector_params(ctx) {
        if let Ok(pos) = u8::try_from(i) {
            env.vals.insert(Key::Reg(r), Expr::Var(Key::Param(pos)));
            env.unset.remove(&Key::Reg(r));
        }
    }
    for &(reg, value) in &ctx.assume {
        env.vals.insert(Key::Reg(reg), Expr::Const(value));
    }
    if ctx.funclet.is_some() && ctx.bitness == 32 {
        env.vals
            .insert(Key::Reg(Register::EBP), Expr::Sp(-ctx.conv.word));
    }
    env
}

/// What a function takes: the one reading of its parameters that its own
/// signature and every call to it print, so the two never disagree.
#[derive(Debug, Clone)]
pub(super) struct Shape {
    /// The convention it is called with: on a 32-bit target the one its
    /// register reads show (`ecx` and `edx` fastcall, `ecx` thiscall).
    pub(super) conv: &'static Conv,
    /// The argument registers it reads as parameters, in convention order.
    pub(super) params: Vec<Register>,
    /// It takes `...` past its fixed parameters.
    pub(super) variadic: bool,
    /// Its first parameter is `this`.
    pub(super) this_param: bool,
    /// Index of the hidden pointer a class returned by value comes back
    /// through, right after `this` when there is one.
    pub(super) result_param: Option<u8>,
    /// Positions the signature lists, `this` and the result included,
    /// `...` not.
    pub(super) count: usize,
    /// Stack words its parameters past the register ones take.
    pub(super) stack: u32,
    /// The positions the body reads, when a stated prototype lists fewer:
    /// the arguments a call following the prototype leaves out, which the
    /// callee reads all the same.
    pub(super) stated_short: Option<usize>,
    /// A bit per position passed in a vector register, when the
    /// instruction set states them outright (arm64, whose registers no x86
    /// [`Conv`] lists); `None` reads them off the parameter registers
    /// ([`Shape::floats`]).
    pub(super) float_mask: Option<u8>,
}

impl Shape {
    /// Counts the argument registers a call to the function fills.
    pub(super) fn regs(&self) -> usize {
        self.count.min(self.conv.reg_args())
    }

    /// The argument positions the function reads in their floating-point
    /// register and not their integer one: a bit per position.
    pub(super) fn floats(&self) -> u8 {
        if let Some(mask) = self.float_mask {
            return mask;
        }
        if self.conv.float_seq {
            let base = self.conv.float_base(&self.params);
            let last = self
                .params
                .iter()
                .filter(|r| self.conv.float_args.contains(r))
                .filter_map(|r| self.conv.slot(*r))
                .max();
            let upto = |n: usize| {
                if n >= 8 { u8::MAX } else { (1u8 << n) - 1 }
            };
            return match last {
                Some(s) => upto(base + s - self.conv.args.len() + 1) & !upto(base),
                None => 0,
            };
        }
        (0..self.conv.args.len().min(8))
            .filter(|&i| {
                self.conv
                    .float_args
                    .get(i)
                    .is_some_and(|r| self.params.contains(r))
                    && !self
                        .conv
                        .args
                        .get(i)
                        .is_some_and(|r| self.params.contains(r))
            })
            .fold(0u8, |m, i| m | (1 << i))
    }
}

/// Reads what a function takes from its code, its declared signature and
/// its debug information ([`Shape`]).
///
/// The registers are those [`detect_params`] finds, cut at the fixed ones
/// of a variadic function. The stack words are the most the frame scan
/// found, the body reads through the stack pointer followed from the
/// entry ([`stack_params_read`]), or a tail jump hands on to a callee that
/// takes them ([`forwarded_stack`]); a 32-bit `__thiscall` or `__fastcall`
/// that reads none and whose `ret` pops nothing hands none on. A
/// declaration ([`declared_arity`])
/// lists `this`, the hidden result and its parameters: the SDK's prototype
/// for the function's own name fixes the count, an attributed signature
/// sets its least. On a 32-bit target the convention is chosen first, from
/// the registers read under fastcall's, and a declared method is a
/// thiscall whether or not its body reads `ecx`.
///
/// # Arguments
///
/// * `ctx` - The function's context; its convention is set to the one
///   chosen.
/// * `f` - The function.
/// * `code` - Decoded instructions per block.
/// * `succs` - Successor block indices per block.
/// * `entry` - Index of the entry block.
pub(super) fn shape_of(
    ctx: &mut Ctx<'_>,
    f: &Function,
    code: &[Vec<Instruction>],
    succs: &[Vec<usize>],
    entry: usize,
) -> Shape {
    let stated = ctx.overlay.prototypes.get(&f.entry);
    if ctx.bitness == 32 {
        ctx.conv = match stated.and_then(|p| p.conv) {
            Some(CallConv::Fastcall) => &abi::FASTCALL_X86,
            Some(CallConv::Thiscall) => &abi::THISCALL_X86,
            Some(CallConv::Cdecl | CallConv::Stdcall) => &abi::CDECL_X86,
            None => {
                ctx.conv = &abi::FASTCALL_X86;
                let regs = detect_params(ctx, code, succs, entry);
                if regs.contains(&Register::EDX) {
                    &abi::FASTCALL_X86
                } else if regs.contains(&Register::ECX) {
                    &abi::THISCALL_X86
                } else {
                    &abi::CDECL_X86
                }
            }
        };
    }
    let mut params = detect_params(ctx, code, succs, entry);
    let fixed = variadic_fixed(ctx, f.entry);
    if let Some(fixed) = fixed {
        params.retain(|r| ctx.conv.slot(*r).is_some_and(|s| s < fixed));
    }
    let used = params
        .iter()
        .filter_map(|r| ctx.conv.param_pos(*r, &params))
        .max()
        .map_or(0, |p| p + 1);
    let own = f.stack_args.max(stack_params_read(ctx, code, succs, entry));
    let pops_own = ctx.bitness == 32 && !ctx.conv.args.is_empty();
    let stack = if own == 0 && pops_own && lift::function_pop(ctx, f, lift::TAIL_DEPTH) == Some(0) {
        0
    } else {
        own.max(forwarded_stack(ctx, code))
    };
    let positions_of = |conv: &Conv, stack: u32| {
        usize::try_from(stack)
            .ok()
            .filter(|n| *n > 0)
            .map_or(0, |n| conv.args.len() + n)
    };
    let hidden =
        usize::from(stated.is_none() && f.signature.as_ref().is_some_and(|s| s.by_pointer));
    let positions = used.max(positions_of(ctx.conv, stack));
    let mut this_param = match &f.signature {
        _ if stated.is_some() => false,
        Some(s) => {
            s.is_const
                || (classes::class_of(&s.name).is_some()
                    && (positions > s.params.len() + hidden
                        || asserts_a_member(ctx.program, ctx.analysis, f.entry, This)))
        }
        None => {
            let full = name_of(ctx.analysis, ctx.overlay, f.entry);
            let own = classes::class_of(crate::analysis::bare_name(&full));
            own.is_some() && own == f.param_hints.get(&0).map(String::as_str)
        }
    };
    if ctx.bitness == 32 && this_param && *ctx.conv == abi::CDECL_X86 {
        ctx.conv = &abi::THISCALL_X86;
    }
    if *ctx.conv == abi::THISCALL_X86 && stated.is_none() {
        this_param = true;
    }
    let result_param = (hidden == 1).then_some(u8::from(this_param));
    let lead = usize::from(this_param) + hidden;
    let regs = ctx.conv.args.len();
    let read = used.max(positions_of(ctx.conv, stack));
    let mut stated_short = None;
    let (mut count, stack, variadic) = match declared_arity(ctx, f, lead) {
        Some((count, floats, variadic, source)) => {
            let count = match source {
                Declaration::Prototype => {
                    params.retain(|r| ctx.conv.slot(*r).is_some_and(|s| s < count));
                    count
                }
                Declaration::Stated => {
                    stated_short = (read > count).then_some(read);
                    params.retain(|r| ctx.conv.slot(*r).is_some_and(|s| s < count));
                    count
                }
                Declaration::Attributed => count
                    .max(used)
                    .max(positions_of(ctx.conv, stack))
                    .max(ctx.debug_params.len()),
            };
            params.extend(
                (0..count.min(ctx.conv.reg_args())).filter_map(|i| ctx.conv.arg_reg(i, floats)),
            );
            params.sort_by_key(|r| (ctx.conv.slot(*r), ctx.conv.args.iter().all(|a| a != r)));
            params.dedup_by_key(|r| ctx.conv.slot(*r));
            (
                count,
                u32::try_from(count.saturating_sub(regs)).unwrap_or(0),
                variadic,
            )
        }
        None if fixed.is_some() => (used.max(lead), 0, true),
        None => (
            used.max(lead)
                .max(positions_of(ctx.conv, stack))
                .max(ctx.debug_params.len()),
            stack,
            false,
        ),
    };
    let sse = if ctx.bitness == 32 && stated.is_none() && f.signature.is_none() {
        lift::sse_callee(ctx, Some(f.entry))
    } else {
        crate::analysis::returns::Sse::default()
    };
    let vectors: Vec<Register> = lift::sse_args(sse).collect();
    let float_mask = u32::try_from(count)
        .ok()
        .zip(u32::try_from(vectors.len()).ok())
        .filter(|&(at, n)| n > 0 && at + n <= 8)
        .and_then(|(at, n)| u8::try_from(((1u32 << n) - 1) << at).ok());
    if float_mask.is_some() {
        count += vectors.len();
        params.extend(vectors);
    }
    Shape {
        conv: ctx.conv,
        params,
        variadic,
        this_param,
        result_param,
        count,
        stack,
        stated_short,
        float_mask,
    }
}

/// The vector registers a 32-bit function takes its floats in, with the
/// parameter position each one is.
///
/// The C runtime's SSE2 helpers and whole-program conventions pass floats
/// in `xmm0` and up ([`lift::sse_callee`]), after every stack argument, as
/// their callers pass them; the shape marks those positions in its float
/// mask. No other convention a 32-bit function is read under passes one.
///
/// # Arguments
///
/// * `ctx` - The function's context, its shape applied.
pub(super) fn vector_params(ctx: &Ctx<'_>) -> Vec<(Register, usize)> {
    if ctx.bitness != 32 {
        return Vec::new();
    }
    let positions = (0..8usize).filter(|i| ctx.arg_floats & (1u8 << i) != 0);
    let vectors = ctx
        .params
        .iter()
        .copied()
        .filter(|r| r.is_vector_register());
    vectors.zip(positions).collect()
}

/// Where the arity a function is declared with comes from
/// ([`declared_arity`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Declaration {
    /// The SDK's prototype for the function's own name: exact.
    Prototype,
    /// A `__FUNCSIG__` text attributed to the function by the strings it
    /// references: the least arity, which a wrong attribution understates.
    Attributed,
    /// The prototype an agent stated ([`Overlay::prototypes`]): exact, the
    /// way the text renders the function and every call to it, which the
    /// shape notes when the body reads past it ([`Shape::stated_short`]).
    Stated,
}

/// Tells whether a parameter passes an integer two 32-bit words wide,
/// which a 32-bit procedure call standard puts in a pair of registers.
///
/// # Arguments
///
/// * `q` - How the parameter passes, `None` when its type is unknown.
fn pair(q: Option<Pass>) -> bool {
    !matches!(q, Some(Pass::Float(_))) && crate::analysis::typelib::words32(q) > 1
}

/// Tells whether a function's stated prototype passes an integer in a pair
/// of 32-bit registers ([`pair`]), which one register a parameter does not
/// place.
///
/// # Arguments
///
/// * `ctx` - The context: the overlay the prototype is stated in.
/// * `entry` - The function.
pub(super) fn stated_pair(ctx: &Ctx<'_>, entry: u64) -> bool {
    ctx.overlay.prototypes.get(&entry).is_some_and(|p| {
        p.params
            .iter()
            .any(|q| pair(q.ty.pass(&ctx.overlay.types, 32, ctx.program.format)))
    })
}

/// Returns the arity a declaration states for a function, when one does.
///
/// The declaration is the prototype an agent stated for the function,
/// else its signature (a `__FUNCSIG__` text
/// attributed to it), else the SDK's prototype for its own name: an export
/// such as kernel32's `SetLastError` is the API it is named after, whatever
/// its one jump shows.
///
/// # Arguments
///
/// * `ctx` - The function's context, for the names and the target.
/// * `f` - The function.
/// * `lead` - Positions before the declared parameters: `this` and the
///   hidden result.
///
/// # Returns
///
/// The positions the declaration lists with the lead, a bit per position
/// passed in a vector register, whether a variable list follows, and where
/// the declaration comes from; on a 32-bit x86 target an SDK prototype
/// counts stack words, and ARM32 and RV32 code counts positions as a
/// 64-bit target does, each in a register its procedure call standard
/// names. An RV32 declaration with a 64-bit integer, which takes a pair of
/// registers no position names, is not read; the body places the
/// parameters instead.
pub(super) fn declared_arity(
    ctx: &Ctx<'_>,
    f: &Function,
    lead: usize,
) -> Option<(usize, u8, bool, Declaration)> {
    let shifted = |floats: u8| floats.checked_shl(u32::try_from(lead).ok()?);
    let words = ctx.bitness == 32
        && !matches!(
            ctx.program.arch,
            crate::program::Arch::Arm | crate::program::Arch::RiscV32
        );
    if let Some(p) = ctx.overlay.prototypes.get(&f.entry) {
        let word = u8::try_from(ctx.bitness).unwrap_or(64);
        let passes: Vec<Option<Pass>> = p
            .params
            .iter()
            .map(|q| q.ty.pass(&ctx.overlay.types, word, ctx.program.format))
            .collect();
        if ctx.program.arch == crate::program::Arch::RiscV32 && passes.iter().any(|q| pair(*q)) {
            return None;
        }
        let floats = passes
            .iter()
            .take(8)
            .enumerate()
            .filter(|(_, q)| matches!(q, Some(Pass::Float(_))))
            .fold(0u8, |m, (j, _)| m | (1 << j));
        let count = if words {
            passes
                .iter()
                .map(|q| crate::analysis::typelib::words32(*q))
                .sum()
        } else {
            passes.len()
        };
        return Some((count, floats, p.variadic, Declaration::Stated));
    }
    match &f.signature {
        Some(s) => {
            let floats = s
                .params
                .iter()
                .take(8)
                .enumerate()
                .filter(|(_, t)| matches!(t.trim(), "float" | "double"))
                .fold(0u8, |m, (j, _)| m | (1 << j));
            Some((
                s.params.len() + lead,
                shifted(floats).unwrap_or(0),
                false,
                Declaration::Attributed,
            ))
        }
        None => {
            let (name, _) = header::c_name(ctx, f)?;
            let p = crate::analysis::prototypes::declared(&name, if words { 32 } else { 64 })?;
            Some((
                usize::from(p.params) + lead,
                shifted(p.floats).unwrap_or(0),
                p.variadic,
                Declaration::Prototype,
            ))
        }
    }
}

/// Returns the fixed argument count of a variadic function.
///
/// A variadic function stores every argument register from the first
/// variable one home, which reads them; the fixed ones are its parameters
/// and the rest is `...`. A wrapper that sets no argument register before
/// handing on to a variadic function (`atexit`'s, a logging shim) is as
/// variadic as it, up to four links; one that set any of them hands
/// nothing of its caller's on.
///
/// # Arguments
///
/// * `ctx` - The function's context.
/// * `entry` - The function's entry.
///
/// # Returns
///
/// The count, or `None` when the function is not variadic.
fn variadic_fixed(ctx: &Ctx<'_>, entry: u64) -> Option<usize> {
    /// Most wrappers followed to the variadic function.
    const FORWARD_MAX: usize = 4;
    let mut info = InstructionInfoFactory::new();
    let mut at = entry;
    for _ in 0..FORWARD_MAX {
        let l = lift::leading_reads(ctx, &mut info, ctx.conv, at)?;
        if l.fixed.is_some() || !l.written.is_empty() {
            return l.fixed;
        }
        at = l.forward.filter(|n| *n != entry)?;
    }
    None
}

/// Counts the stack words a function hands on to a callee through a tail
/// jump.
///
/// They are the caller's own arguments, above the return address the jump
/// leaves in place, which the callee reads as its parameters: `jmp
/// [__imp_MultiByteToWideChar]` hands on two of its six, so does `if (a1
/// != 0) return f(a1, a2, a3, a4, a5, a6);`.
///
/// # Arguments
///
/// * `ctx` - The function's context, for its block starts and the imports.
/// * `code` - Decoded instructions per block.
///
/// # Returns
///
/// The most words any tail jump's target takes: an import's by its
/// prototype, a function's by its frame scan; zero when none jumps out.
/// A variadic target ([`variadic_fixed`]) takes none: what its frame scan
/// finds above its return address is the list `va_start` points at, the
/// variable arguments, which the function jumping to it never had.
pub(super) fn forwarded_stack(ctx: &Ctx<'_>, code: &[Vec<Instruction>]) -> u32 {
    code.iter()
        .filter_map(|b| b.last())
        .filter(|i| {
            matches!(
                i.flow_control(),
                FlowControl::UnconditionalBranch | FlowControl::IndirectBranch
            )
        })
        .filter_map(lift::static_target)
        .filter(|t| !ctx.block_starts.contains(t))
        .filter_map(|t| match lift::import_prototype(ctx, Some(t)) {
            Some(p) if ctx.bitness == 32 => Some(u32::from(p.stack_params())),
            Some(p) => {
                let total = usize::from(p.params) + usize::from(p.this);
                u32::try_from(total.saturating_sub(ctx.conv.args.len())).ok()
            }
            None => ctx
                .analysis
                .function(t)
                .filter(|g| g.instr_count > 1 && variadic_fixed(ctx, t).is_none())
                .map(|g| g.stack_args),
        })
        .max()
        .unwrap_or(0)
}

/// Most stack-passed arguments a body is credited with: the cap discovery's
/// frame scan applies, so the two counts agree.
///
/// A read far above the frame is a corrupt displacement or a table indexed
/// off the stack, not the hundred-thousandth argument; left uncapped, one
/// such read made the signature list every slot up to it (a mutant read
/// one at six hundred thousand words, and the parameter list alone was
/// gigabytes).
pub(super) const STACK_PARAMS_MAX: u32 = 32;

/// Follows the stack pointer from the entry to the start of every block.
///
/// Every move of it is followed while it is known: a push or a pop, an
/// `add`, `sub` or `lea` of a constant, a call whose callee states what it
/// pops ([`lift::stated_pop`]). A block reached at two depths, or after a
/// move nothing states (`and esp, -16`, `mov esp, ebp`, a call through a
/// pointer on a 32-bit target), has no depth.
///
/// # Arguments
///
/// * `ctx` - The function's context, for the convention and the callees.
/// * `code` - Decoded instructions per block.
/// * `succs` - Successor block indices per block.
/// * `entry` - Index of the entry block.
///
/// # Returns
///
/// Per block, how many bytes the stack pointer stands from where it stood
/// at the entry when the block starts, or `None` where that is not known.
pub(super) fn block_depths(
    ctx: &Ctx<'_>,
    code: &[Vec<Instruction>],
    succs: &[Vec<usize>],
    entry: usize,
) -> Vec<Option<i64>> {
    /// Where the stack pointer stands at a block's start.
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Depth {
        /// No path from the entry reached the block yet.
        Unreached,
        /// This many bytes from where it stood at the entry.
        At(i64),
        /// Paths disagree, or a move nothing states came first.
        Unknown,
    }
    let mut factory = InstructionInfoFactory::new();
    let mut depth = vec![Depth::Unreached; code.len()];
    if let Some(start) = depth.get_mut(entry) {
        *start = Depth::At(0);
    }
    let mut work = vec![entry];
    while let Some(b) = work.pop() {
        let mut sp = match depth.get(b) {
            Some(Depth::At(sp)) => Some(*sp),
            _ => None,
        };
        for i in code.get(b).into_iter().flatten() {
            sp = sp.and_then(|sp| Some(sp + sp_move(ctx, &mut factory, i)?));
        }
        for &s in succs.get(b).into_iter().flatten() {
            let Some(d) = depth.get_mut(s) else { continue };
            *d = match (*d, sp) {
                (Depth::Unreached, Some(sp)) => Depth::At(sp),
                (Depth::At(at), Some(sp)) if at == sp => continue,
                (Depth::Unknown, _) => continue,
                _ => Depth::Unknown,
            };
            work.push(s);
        }
    }
    depth
        .into_iter()
        .map(|d| match d {
            Depth::At(sp) => Some(sp),
            Depth::Unreached | Depth::Unknown => None,
        })
        .collect()
}

/// Counts the stack-passed arguments the body reads through the stack
/// pointer, followed from the entry.
///
/// The frame scan at discovery places each read against the pushes and
/// pops before it in the image, and misses an argument read after a
/// callee popped what was pushed for it. Here the stack pointer is
/// followed through the blocks while every move of it is known
/// ([`block_depths`]), and a block where it is not reads nothing. A slot
/// read above the return address and the shadow space before its
/// block writes it is an argument; the highest one within
/// [`STACK_PARAMS_MAX`] sets the count, and a read beyond that is no
/// argument.
///
/// # Arguments
///
/// * `ctx` - The function's context, for the convention and the callees.
/// * `code` - Decoded instructions per block.
/// * `succs` - Successor block indices per block.
/// * `entry` - Index of the entry block.
///
/// # Returns
///
/// The number of stack arguments read, zero when none is.
pub(super) fn stack_params_read(
    ctx: &Ctx<'_>,
    code: &[Vec<Instruction>],
    succs: &[Vec<usize>],
    entry: usize,
) -> u32 {
    let mut factory = InstructionInfoFactory::new();
    let depths = block_depths(ctx, code, succs, entry);
    let word = ctx.conv.word;
    let first = word + ctx.conv.shadow;
    let mut most = 0u32;
    for (block, at) in code.iter().zip(&depths) {
        let Some(mut sp) = *at else {
            continue;
        };
        let mut written: BTreeSet<i64> = BTreeSet::new();
        for i in block {
            let operand = (0..i.op_count()).find(|k| i.op_kind(*k) == OpKind::Memory);
            if let Some(k) = operand
                && i.memory_base().full_register() == Register::RSP
                && i.memory_index() == Register::None
            {
                let o = sp + crate::disasm::displacement(i, ctx.bitness);
                match factory.info(i).op_access(k) {
                    OpAccess::Write | OpAccess::CondWrite => {
                        written.insert(o);
                    }
                    OpAccess::Read
                    | OpAccess::CondRead
                    | OpAccess::ReadWrite
                    | OpAccess::ReadCondWrite
                        if o >= first && (o - first) % word == 0 && !written.contains(&o) =>
                    {
                        let n = u32::try_from((o - first) / word + 1).unwrap_or(u32::MAX);
                        if n <= STACK_PARAMS_MAX {
                            most = most.max(n);
                        }
                    }
                    _ => {}
                }
            }
            let Some(moved) = sp_move(ctx, &mut factory, i) else {
                break;
            };
            sp += moved;
        }
    }
    most
}

/// Returns how far an instruction moves the stack pointer, when that is
/// known.
///
/// A push or a pop moves it a word, an `add`, `sub` or `lea` of a
/// constant by the constant, a call by what its callee pops
/// ([`lift::stated_pop`]), and an instruction that leaves it alone not at
/// all.
///
/// # Arguments
///
/// * `ctx` - The function's context, for the callees.
/// * `factory` - Reused instruction-info factory.
/// * `i` - The instruction.
///
/// # Returns
///
/// The bytes added to the stack pointer, or `None` when nothing says.
fn sp_move(ctx: &Ctx<'_>, factory: &mut InstructionInfoFactory, i: &Instruction) -> Option<i64> {
    /// Largest constant an `add` or `sub` is believed to move it by.
    const ADJUST_MAX: i64 = 0x10_0000;
    match i.flow_control() {
        FlowControl::Call | FlowControl::IndirectCall => {
            let target = lift::near_target(i);
            let reached = target.or_else(|| lift::static_target(i));
            return lift::stated_pop(ctx, target, reached).map(i64::from);
        }
        FlowControl::Return => return Some(0),
        _ => {}
    }
    if matches!(i.mnemonic(), Mnemonic::Enter | Mnemonic::Leave) {
        return None;
    }
    if i.is_stack_instruction() {
        return Some(i64::from(i.stack_pointer_increment()));
    }
    let writes_sp = factory.info(i).used_registers().iter().any(|u| {
        u.register().full_register() == Register::RSP
            && matches!(
                u.access(),
                OpAccess::Write
                    | OpAccess::ReadWrite
                    | OpAccess::CondWrite
                    | OpAccess::ReadCondWrite
            )
    });
    if !writes_sp {
        return Some(0);
    }
    let constant = || {
        i.try_immediate(1)
            .ok()
            .and_then(|v| i64::try_from(v).ok())
            .filter(|v| *v < ADJUST_MAX)
    };
    match i.mnemonic() {
        Mnemonic::Add => constant(),
        Mnemonic::Sub => constant().map(|v| -v),
        Mnemonic::Lea
            if i.memory_base().full_register() == Register::RSP
                && i.memory_index() == Register::None =>
        {
            Some(crate::disasm::displacement(i, ctx.bitness))
        }
        _ => None,
    }
}

/// Returns what a call's callee takes ([`Shape`]), read once per function
/// and overlay through [`Analysis::derived`].
///
/// # Arguments
///
/// * `ctx` - The calling function's context, for the program, the
///   analysis and the overlay.
/// * `target` - The callee's entry.
///
/// # Returns
///
/// The shape, or `None` when no function starts there, the function is an
/// import thunk, whose import's prototype says what it takes, or its whole
/// body is one instruction that hands nothing on to another function (a
/// bare `ret`, a `jmp $`): a body that reads nothing says nothing of what
/// its callers pass.
pub(super) fn callee_shape(ctx: &Ctx<'_>, target: u64) -> Option<std::sync::Arc<Shape>> {
    let forwards = |i: Instruction| {
        lift::near_target(&i)
            .is_some_and(|n| n != target && ctx.analysis.function(n).is_some_and(|g| g.entry == n))
    };
    let f = ctx.analysis.function(target).filter(|f| {
        f.entry == target
            && f.thunk.is_none()
            && (f.instr_count > 1 || ctx.decode(target).is_some_and(forwards))
    })?;
    Some(abi::shape(
        ctx.program,
        ctx.analysis,
        ctx.overlay,
        ctx.overlay_key,
        f,
        ctx.bitness,
    ))
}

/// Reads a function's [`Shape`] afresh: its blocks decoded, its context
/// built as its own decompilation builds it.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `analysis` - Discovery results.
/// * `overlay` - User names.
/// * `f` - The function.
/// * `bitness` - Decoder bitness.
pub(super) fn shape_built(
    program: &Program,
    analysis: &Analysis,
    overlay: &Overlay,
    f: &Function,
    bitness: u32,
) -> Shape {
    let idx: BTreeMap<u64, usize> = f
        .blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.start, i))
        .collect();
    let succs: Vec<Vec<usize>> = f
        .blocks
        .iter()
        .map(|b| {
            b.successors
                .iter()
                .filter_map(|s| idx.get(s).copied())
                .collect()
        })
        .collect();
    let mut ctx = new_ctx(
        program,
        analysis,
        overlay,
        f,
        bitness,
        idx.keys().copied().collect(),
        &[],
    );
    let code = decode_blocks(&ctx, f);
    let entry = idx.get(&f.entry).copied().unwrap_or(0);
    shape_of(&mut ctx, f, &code, &succs, entry)
}

/// Decodes every block of a function, in block order.
///
/// Each block is decoded by one decoder over bytes read once, not a decoder
/// per instruction. Results equal [`Ctx::decode`]'s: a walk's blocks lie
/// inside one executable section and end where an instruction does, so the
/// decoder sees the same file-backed bytes, cut at the same section end,
/// and stops where the per-instruction decode did (an instruction that does
/// not decode, or the block or the section's file bytes running out). The
/// entry's section counts when the headers do not mark it executable.
///
/// # Arguments
///
/// * `ctx` - The function's context, for the image and decoder bitness.
/// * `f` - The function.
pub(super) fn decode_blocks(ctx: &Ctx<'_>, f: &Function) -> Vec<Vec<Instruction>> {
    f.blocks
        .iter()
        .map(|b| {
            let mut v = Vec::new();
            if !crate::analysis::is_code_va(ctx.program, b.start) {
                return v;
            }
            let len = usize::try_from(b.end.saturating_sub(b.start)).unwrap_or(0);
            let Some(bytes) = ctx.program.read_va_upto(b.start, len) else {
                return v;
            };
            let mut d = Decoder::with_ip(ctx.bitness, bytes, b.start, DecoderOptions::NONE);
            while d.can_decode() {
                let i = d.decode();
                if i.is_invalid() {
                    break;
                }
                v.push(i);
            }
            v
        })
        .collect()
}

/// Counts the stack arguments a call's callee reads, when known.
///
/// An import's prototype says; a function in the image says through the
/// slots its body reads; a callee the call reaches through a register or
/// an unknown thunk says nothing.
///
/// # Arguments
///
/// * `ctx` - The program and its analysis.
/// * `instr` - The call.
pub(super) fn call_stack_arity(ctx: &Ctx<'_>, instr: &Instruction) -> Option<usize> {
    let target = lift::static_target(instr)?;
    if let Some(p) = lift::import_prototype(ctx, Some(target)) {
        return Some(usize::from(p.stack_params()));
    }
    let f = ctx.analysis.function(target)?;
    (f.instr_count > 1).then(|| usize::try_from(f.stack_args).unwrap_or(0))
}

/// Detects the function's parameters.
///
/// Calling-convention registers read before being written on some path
/// from the entry that no call precedes (a call clobbers them), whatever
/// the order of the blocks in the image. A slot's
/// argument travels in one register or the other, so where both are read
/// the one read as a value is taken over one only saved to the stack
/// ([`Homes::saves`]) or only merged into (`cvtsi2sd xmm0, eax` keeps
/// `xmm0`'s upper lane, [`reads_no_value`]), and the integer one where both
/// are alike. A
/// register passed on untouched to a callee or a jump's target that reads
/// it is read by proxy ([`lift::forwarded_reads`]): `this` reaches a
/// method's wrapper through `ecx` the wrapper never names. A push of a
/// register that the next call consumes as one of its arguments reads it
/// too, while a push beyond the callee's arity only makes room.
///
/// # Arguments
///
/// * `ctx` - Convention and bitness.
/// * `code` - Decoded instructions per block.
/// * `succs` - Successor block indices per block.
/// * `entry` - Index of the entry block.
///
/// # Returns
///
/// The registers in convention order.
pub(super) fn detect_params(
    ctx: &Ctx<'_>,
    code: &[Vec<Instruction>],
    succs: &[Vec<usize>],
    entry: usize,
) -> Vec<Register> {
    let mut found: Vec<Register> = Vec::new();
    let mut valued: BTreeSet<Register> = BTreeSet::new();
    let mut factory = InstructionInfoFactory::new();
    let forward = |found: &mut Vec<Register>, written: &BTreeSet<Register>, regs: Vec<Register>| {
        for r in regs {
            let r = lift::canon(r, ctx.bitness);
            if ctx.conv.slot(r).is_some() && !written.contains(&r) && !found.contains(&r) {
                found.push(r);
            }
        }
    };
    type Path = (
        usize,
        BTreeSet<Register>,
        Vec<Option<(Register, bool)>>,
        Homes,
    );
    let mut seen: BTreeSet<(usize, BTreeSet<Register>)> = BTreeSet::new();
    let start = (
        entry,
        BTreeSet::new(),
        Vec::new(),
        Homes::new(ctx.bitness, ctx.conv),
    );
    let mut work: Vec<Path> = vec![start];
    while let Some((b, mut written, mut pushed, mut homes)) = work.pop() {
        if !seen.insert((b, written.clone())) {
            continue;
        }
        let Some(instrs) = code.get(b) else {
            continue;
        };
        let mut stopped = false;
        let mut here = BTreeSet::new();
        for instr in instrs {
            let home = homes.step(instr, ctx.bitness);
            if instr.mnemonic() == Mnemonic::Push {
                if instr.op0_kind() == OpKind::Memory {
                    let mem = vec![instr.memory_base(), instr.memory_index()];
                    forward(&mut found, &written, mem);
                }
                pushed.push(pushed_arg(ctx, instr, &written));
                continue;
            }
            if matches!(
                instr.flow_control(),
                FlowControl::Call | FlowControl::IndirectCall
            ) {
                let arity = call_stack_arity(ctx, instr).unwrap_or(pushed.len());
                let args = stack_args(&pushed, arity);
                pushed.clear();
                forward(&mut found, &written, args);
                if crate::analysis::render::preserves_registers(ctx.analysis, ctx.overlay, instr)
                    || crate::analysis::render::frame_helper(ctx.analysis, ctx.overlay, instr)
                {
                    continue;
                }
                let reads = call_reads(ctx, &mut factory, instr, &here);
                forward(&mut found, &written, reads);
                stopped = true;
                break;
            }
            if matches!(
                instr.flow_control(),
                FlowControl::UnconditionalBranch | FlowControl::IndirectBranch
            ) {
                let reads = lift::forwarded_reads(ctx, &mut factory, instr);
                forward(&mut found, &written, reads);
                continue;
            }
            let info = factory.info(instr);
            let unread = |r| reads_no_value(instr, r, ctx.bitness);
            let mut writes: Vec<Register> = Vec::new();
            for ur in info.used_registers() {
                let r = lift::canon(ur.register(), ctx.bitness);
                if ctx.conv.slot(r).is_none() {
                    continue;
                }
                match ur.access() {
                    OpAccess::Read | OpAccess::CondRead if unread(r) => {}
                    OpAccess::ReadWrite | OpAccess::ReadCondWrite if unread(r) => writes.push(r),
                    OpAccess::Read
                    | OpAccess::CondRead
                    | OpAccess::ReadWrite
                    | OpAccess::ReadCondWrite => {
                        forward(&mut found, &written, vec![r]);
                        let saves = homes.saves(instr, home.as_ref(), r, ctx.bitness)
                            || rewrites_only(instr, ur.access(), r, ctx.bitness);
                        valued.extend(Some(r).filter(|r| !written.contains(r) && !saves));
                        if matches!(ur.access(), OpAccess::ReadWrite) {
                            writes.push(r);
                        }
                    }
                    OpAccess::Write => writes.push(r),
                    OpAccess::CondWrite | OpAccess::None | OpAccess::NoMemAccess => {}
                }
            }
            here.extend(writes.iter().copied());
            written.extend(writes);
        }
        if !stopped {
            for &next in succs.get(b).into_iter().flatten() {
                work.push((next, written.clone(), pushed.clone(), homes.clone()));
            }
        }
    }
    one_per_slot(ctx, found, &valued)
}

/// Returns the argument registers the last `arity` pushes put on the
/// stack unwritten, the last pushed first.
///
/// # Arguments
///
/// * `pushed` - Each push's register and whether the path wrote it first.
/// * `arity` - How many stack words the call takes.
fn stack_args(pushed: &[Option<(Register, bool)>], arity: usize) -> Vec<Register> {
    pushed
        .iter()
        .rev()
        .take(arity)
        .filter_map(|p| p.filter(|(_, written)| !written).map(|(r, _)| r))
        .collect()
}

/// Returns the argument register a `push` puts on the stack, with whether
/// the path wrote it first, or `None` for anything else pushed.
///
/// # Arguments
///
/// * `ctx` - Convention and bitness.
/// * `instr` - The `push`.
/// * `written` - The registers the path wrote so far.
fn pushed_arg(
    ctx: &Ctx<'_>,
    instr: &Instruction,
    written: &BTreeSet<Register>,
) -> Option<(Register, bool)> {
    (instr.op0_kind() == OpKind::Register)
        .then(|| lift::canon(instr.op0_register(), ctx.bitness))
        .filter(|r| ctx.conv.slot(*r).is_some())
        .map(|r| (r, written.contains(&r)))
}

/// Keeps one register per argument slot, in slot order: the one read as a
/// value over one only saved or merged into, and the integer one where
/// both are alike.
///
/// # Arguments
///
/// * `ctx` - Convention and bitness.
/// * `found` - The registers read before written.
/// * `valued` - Those of them some instruction reads as a value.
fn one_per_slot(
    ctx: &Ctx<'_>,
    mut found: Vec<Register>,
    valued: &BTreeSet<Register>,
) -> Vec<Register> {
    let rank = |r: &Register| (!valued.contains(r), !ctx.conv.args.contains(r));
    found.sort_by_key(|r| (ctx.conv.slot(*r), rank(r)));
    found.dedup_by_key(|r| ctx.conv.slot(*r));
    found
}

/// Tells whether an instruction reads a register for no value.
///
/// A set-only idiom does not ([`lift::sets_without_reading`]), and a
/// scalar write uses its vector destination only for the lanes it keeps:
/// it merges into it, so
/// `cvtsi2sd xmm0, eax` or `movss xmm0, xmm1` reads `xmm0` only for its
/// upper lanes, and a VEX form (`vcvtsi2sd xmm0, xmm1, eax`) takes them
/// from its first source, unless a mask merges into the destination
/// (`vsqrtss xmm0{k1}, xmm0, xmm1`) or the form stores (`vmovss [rcx],
/// xmm1`).
///
/// # Arguments
///
/// * `instr` - The instruction.
/// * `r` - The register read, canonical.
/// * `bitness` - 32 or 64.
fn reads_no_value(instr: &Instruction, r: Register, bitness: u32) -> bool {
    use Mnemonic as M;
    if lift::sets_without_reading(instr) {
        return lift::canon(instr.op0_register(), bitness) == r;
    }
    let kept = match instr.mnemonic() {
        M::Cvtsi2ss
        | M::Cvtsi2sd
        | M::Cvtss2sd
        | M::Cvtsd2ss
        | M::Sqrtss
        | M::Sqrtsd
        | M::Roundss
        | M::Roundsd
        | M::Rcpss
        | M::Rsqrtss
        | M::Movss
        | M::Movsd
        | M::Movlpd
        | M::Movlps
        | M::Movhpd
        | M::Movhps
        | M::Pinsrb
        | M::Pinsrw
        | M::Pinsrd
        | M::Pinsrq
        | M::Insertps
        | M::Cvtpi2ps => 0,
        M::Vcvtsi2ss
        | M::Vcvtsi2sd
        | M::Vcvtss2sd
        | M::Vcvtsd2ss
        | M::Vsqrtss
        | M::Vsqrtsd
        | M::Vroundss
        | M::Vroundsd
        | M::Vrcpss
        | M::Vrsqrtss
        | M::Vmovss
        | M::Vmovsd
        | M::Vcvtusi2ss
        | M::Vcvtusi2sd
        | M::Vrcp14ss
        | M::Vrcp14sd
        | M::Vrsqrt14ss
        | M::Vrsqrt14sd
        | M::Vrndscaless
        | M::Vrndscalesd
        | M::Vmovlpd
        | M::Vmovlps
        | M::Vmovhpd
        | M::Vmovhps
        | M::Vpinsrb
        | M::Vpinsrw
        | M::Vpinsrd
        | M::Vpinsrq
        | M::Vinsertps
            if instr.op0_kind() == OpKind::Register
                && instr.op_count() >= 3
                && instr.op_mask() == Register::None =>
        {
            1
        }
        _ => return false,
    };
    let names = |k: u32| {
        instr.op_kind(k) == OpKind::Register && lift::canon(instr.op_register(k), bitness) == r
    };
    names(kept) && (kept + 1..instr.op_count()).all(|k| !names(k))
}

/// Tells whether a legacy SSE instruction reads a vector register only as
/// the destination it rewrites.
///
/// That is `addsd xmm0, xmm1`, or a merge no list names, and may be no
/// value: such a read loses a slot to the integer register, as a register
/// only saved does.
///
/// # Arguments
///
/// * `instr` - The instruction.
/// * `access` - How it uses the register.
/// * `r` - The register read, canonical.
/// * `bitness` - 32 or 64.
fn rewrites_only(instr: &Instruction, access: OpAccess, r: Register, bitness: u32) -> bool {
    let names = |k: u32| {
        instr.op_kind(k) == OpKind::Register && lift::canon(instr.op_register(k), bitness) == r
    };
    instr.encoding() == crate::isa::x86::EncodingKind::Legacy
        && r.is_xmm()
        && matches!(access, OpAccess::ReadWrite | OpAccess::ReadCondWrite)
        && names(0)
        && (1..instr.op_count()).all(|k| !names(k))
}

/// The argument registers a call reads, as a call is rendered.
///
/// A callee whose body the scan reads, or whose prototype is declared,
/// reads what [`lift::forwarded_reads`] finds. One with no body (an import
/// no prototype declares, a thunk to one, a slot, a computed address) is
/// rendered with every argument slot up to the last register the caller
/// set in the call's own block, short of the register the call goes
/// through, the ones it never set named as the registers they are; so it
/// reads those, and a caller that hands its own `rcx` on that way takes
/// it as a parameter. On a 32-bit x86 target such a call takes its
/// arguments on the stack, as cdecl and stdcall do, so a register handed on
/// passes nothing.
///
/// # Arguments
///
/// * `ctx` - The rendering context, for the functions and prototypes.
/// * `factory` - Reused instruction-info factory.
/// * `instr` - The call.
/// * `here` - The argument registers the call's block set before it.
fn call_reads(
    ctx: &Ctx<'_>,
    factory: &mut InstructionInfoFactory,
    instr: &Instruction,
    here: &BTreeSet<Register>,
) -> Vec<Register> {
    let reads = lift::forwarded_reads(ctx, factory, instr);
    let target = lift::static_target(instr);
    let bodyless =
        target.is_none_or(|t| ctx.analysis.function(t).is_none_or(|f| f.thunk.is_some()));
    if !reads.is_empty()
        || !bodyless
        || ctx.bitness == 32
        || lift::import_prototype(ctx, target).is_some()
    {
        return reads;
    }
    let through = match instr.op0_kind() {
        OpKind::Register => Some(instr.op0_register()),
        OpKind::Memory => Some(instr.memory_base()),
        _ => None,
    }
    .map(|r| lift::canon(r, ctx.bitness));
    let top = ctx
        .conv
        .args
        .iter()
        .take_while(|r| through != Some(**r))
        .enumerate()
        .filter(|(_, r)| here.contains(r))
        .map(|(j, _)| j)
        .last();
    ctx.conv
        .args
        .get(..top.unwrap_or(0))
        .unwrap_or_default()
        .to_vec()
}

/// Tells whether block `b` is where the prologue's register saves happen.
///
/// That is the entry block, and the block right after it when the entry
/// block ends in a call to a frame helper: the compiler saves the callee-saved
/// registers after `__SEH_prolog4` returns, and a call ends a block. The
/// entry block need not be the lowest one.
///
/// # Arguments
///
/// * `ctx` - The analysis and overlay, to name the call's target.
/// * `code` - Decoded instructions per block.
/// * `b` - The block index.
pub(super) fn prologue_block(ctx: &Ctx<'_>, code: &[Vec<Instruction>], b: usize) -> bool {
    let entry = ctx.entry_block;
    b == entry
        || (b == entry + 1
            && code.get(entry).and_then(|c| c.last()).is_some_and(|i| {
                crate::analysis::render::frame_helper(ctx.analysis, ctx.overlay, i)
            }))
}

/// The unsigned integer type of the machine word: what a parameter or a
/// result is when nothing narrower or more specific is known.
///
/// # Arguments
///
/// * `bitness` - Decoder bitness (32 or 64).
pub(super) fn word_type(bitness: u32) -> &'static str {
    if bitness == 32 {
        "uint32_t"
    } else {
        "uint64_t"
    }
}

/// Returns the signature places of the parameters the code shows to be a
/// whole machine word, which [`type_parameters`] keeps at the word.
///
/// A position counts when the body typed it the word ([`param_types`],
/// [`home_spills`]) and the header prints it so, not a type a declaration,
/// the debug information or a hint gave it. The places are the header's
/// before a hidden result pointer moves to its own place, which only shifts
/// a later one when that pointer did not already sit there.
///
/// # Arguments
///
/// * `typed` - The types the body shows, by position.
/// * `params` - The header's parameters, by position, as `type name`.
/// * `bitness` - Decoder bitness (32 or 64).
pub(super) fn wide_params(
    typed: &BTreeMap<usize, String>,
    params: &[String],
    bitness: u32,
) -> BTreeSet<usize> {
    let word = word_type(bitness);
    typed
        .iter()
        .filter(|&(&i, ty)| {
            ty == word
                && params
                    .get(i)
                    .and_then(|p| p.strip_prefix(word))
                    .is_some_and(|n| n.starts_with(' '))
        })
        .map(|(&i, _)| i)
        .collect()
}

/// Tells whether the function runs under a structured exception handler.
///
/// A frame helper (`__SEH_prolog4`) does the registration in the callee;
/// an inline prologue stores `esp`, or a frame address, to `fs:[0]`
/// itself. A fragment that discovery split off its function has no
/// prologue, but the unlink it runs before returning, `fs:[0]` restored
/// from the frame, is the same evidence; in a function with a frame of its
/// own, that store alone restores a head the function read.
///
/// # Arguments
///
/// * `ctx` - Names, for the frame helper.
/// * `code` - Decoded instructions per block.
pub(super) fn seh_frame(ctx: &Ctx<'_>, code: &[Vec<Instruction>]) -> bool {
    let registers = |i: &Instruction| {
        lift::is_seh_link(i)
            && i.op1_kind() == OpKind::Register
            && i.op1_register() == Register::ESP
    };
    let framed = code.first().is_some_and(|entry| {
        entry.iter().any(|i| {
            i.mnemonic() == Mnemonic::Mov
                && i.op0_kind() == OpKind::Register
                && i.op0_register() == Register::EBP
                && i.op1_kind() == OpKind::Register
                && i.op1_register() == Register::ESP
        })
    });
    code.first().is_some_and(|entry| {
        entry
            .last()
            .is_some_and(|i| crate::analysis::render::frame_helper(ctx.analysis, ctx.overlay, i))
            || entry.iter().any(registers)
            || (framed && entry.iter().any(lift::is_seh_link))
    }) || (!framed
        && code
            .iter()
            .flatten()
            .any(|i| lift::is_seh_link(i) && !registers(i)))
}

/// Finds a Go function's stack-growth check, to fold it.
///
/// Every Go function the compiler did not mark `NOSPLIT` opens comparing
/// the stack pointer, or a register `lea`'d below it for a large frame,
/// with the goroutine's stack guard (`cmp rsp, [r14+0x10]`), and jumps
/// below-or-equal to a block that calls `runtime.morestack` and starts
/// over. It is the runtime's bookkeeping, not the function's logic: read
/// as a branch it doubles every body with a path that re-enters it. Only
/// a function taking Go's arguments ([`abi::takes_go_registers`]) is
/// looked at, and only when the slow path's call is named
/// `runtime.morestack*`.
///
/// # Arguments
///
/// * `ctx` - The function's context: its names.
/// * `entry` - The function's entry.
/// * `code` - Decoded instructions per block.
/// * `idx` - Block index by start address.
///
/// # Returns
///
/// The `jbe`'s address and the note the header prints, or `None` when the
/// function has no such check.
pub(super) fn go_stack_check(
    ctx: &Ctx<'_>,
    entry: u64,
    code: &[Vec<Instruction>],
    idx: &BTreeMap<u64, usize>,
) -> Option<(u64, String)> {
    /// The stack guard's offset in the goroutine (`g.stackguard0`).
    const STACKGUARD: u64 = 0x10;
    if !abi::takes_go_registers(ctx.program, entry) {
        return None;
    }
    let [.., cmp, jbe] = code.get(ctx.entry_block)?.as_slice() else {
        return None;
    };
    let guard = cmp.mnemonic() == Mnemonic::Cmp
        && cmp.op0_kind() == OpKind::Register
        && cmp.op1_kind() == OpKind::Memory
        && cmp.memory_base() == Register::R14
        && cmp.memory_index() == Register::None
        && cmp.memory_displacement64() == STACKGUARD;
    if !guard || jbe.condition_code() != ConditionCode::be {
        return None;
    }
    let slow = code.get(*idx.get(&lift::near_target(jbe)?)?)?;
    let callee = slow
        .iter()
        .filter(|i| i.flow_control() == FlowControl::Call)
        .filter_map(lift::near_target)
        .map(|t| name_of(ctx.analysis, ctx.overlay, t))
        .find(|name| name.starts_with("runtime.morestack"))?;
    let reg = format!("{:?}", cmp.op0_register()).to_lowercase();
    Some((
        jbe.ip(),
        format!("cmp {reg}, [r14+{STACKGUARD:#x}]; jbe {callee}"),
    ))
}

/// Tells whether any non-call instruction writes the return register.
///
/// # Arguments
///
/// * `ctx` - Bitness.
/// * `code` - Decoded instructions per block.
pub(super) fn writes_rax(ctx: &Ctx<'_>, code: &[Vec<Instruction>]) -> bool {
    let rax = lift::canon(Register::RAX, ctx.bitness);
    let mut factory = InstructionInfoFactory::new();
    code.iter().any(|instrs| {
        for instr in instrs {
            if matches!(
                instr.flow_control(),
                FlowControl::Call | FlowControl::IndirectCall
            ) {
                continue;
            }
            if factory.info(instr).used_registers().iter().any(|ur| {
                lift::canon(ur.register(), ctx.bitness) == rax
                    && matches!(
                        ur.access(),
                        OpAccess::Write
                            | OpAccess::ReadWrite
                            | OpAccess::CondWrite
                            | OpAccess::ReadCondWrite
                    )
            }) {
                return true;
            }
        }
        false
    })
}
