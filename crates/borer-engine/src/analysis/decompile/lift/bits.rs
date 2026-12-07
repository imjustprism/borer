//! The integer instructions past [`Exec::step`]'s own arms: the BMI1 and
//! BMI2 bit manipulations, `crc32`, and a low lane extract to memory.
//!
//! Each model is the instruction's exact value at its width; a form whose
//! value no expression here states (`bextr` with a control no constant
//! gives, an upper lane extract, an EVEX opmask or broadcast) stays
//! unmodeled. What C has no operator for (`pdep`, `pext`,
//! `crc32`) is a [`Helper`] call, whose value the helper defines. The
//! flags the manual leaves undefined after an instruction are never
//! claimed for a reader that needs them.

use super::step::widen64;
use super::*;
use crate::analysis::decompile::expr::ternary;

impl Exec<'_, '_> {
    /// The width a variable's written-out value renders at: 32 for the
    /// 32-bit write being recorded ([`Exec::low32_write`]) when C computes
    /// the value in `unsigned int`, which wraps there as the write does,
    /// and the variable's own width otherwise.
    ///
    /// # Arguments
    ///
    /// * `key` - The variable.
    /// * `val` - Its value.
    /// * `bits` - Its width.
    pub(super) fn written_bits(&self, key: Key, val: &Expr, bits: u8) -> u8 {
        if self.low32_write == Some(key) && val.computes_uint32() {
            32
        } else {
            bits
        }
    }

    /// Lifts an instruction [`Exec::step`] has no arm for: one this module
    /// models, else [`Exec::unmodeled`].
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction.
    pub(super) fn step_more(&mut self, instr: &Instruction) {
        let bits = op_bits(instr);
        let gpr = instr.op0_kind() == OpKind::Register && instr.op0_register().is_gpr();
        let modeled = match instr.mnemonic() {
            Mnemonic::Shlx | Mnemonic::Shrx | Mnemonic::Sarx | Mnemonic::Rorx
                if gpr && instr.op_count() == 3 =>
            {
                self.bmi_shift(instr, bits);
                true
            }
            Mnemonic::Andn | Mnemonic::Bzhi | Mnemonic::Bextr if gpr && instr.op_count() == 3 => {
                self.bmi_select(instr, bits)
            }
            Mnemonic::Blsr | Mnemonic::Blsi | Mnemonic::Blsmsk if gpr && instr.op_count() == 2 => {
                self.lowest_bit(instr, bits);
                true
            }
            Mnemonic::Mulx if gpr && instr.op_count() == 3 => {
                self.mulx(instr, bits);
                true
            }
            Mnemonic::Pdep | Mnemonic::Pext if gpr && instr.op_count() == 3 => {
                let h = if instr.mnemonic() == Mnemonic::Pdep {
                    Helper::Pdep(bits)
                } else {
                    Helper::Pext(bits)
                };
                let args = vec![self.val(instr, 1), self.val(instr, 2)];
                self.write_op0(instr, Expr::Helper(h, args));
                true
            }
            Mnemonic::Crc32 if gpr && instr.op_count() == 2 => {
                let bytes = match instr.op1_kind() {
                    OpKind::Register => instr.op1_register().size(),
                    _ => instr.memory_size().size(),
                };
                let width = u8::try_from(bytes * 8).unwrap_or(64);
                let args = vec![self.val(instr, 0), self.val(instr, 1)];
                self.write_op0(instr, Expr::Helper(Helper::Crc32c(width), args));
                true
            }
            Mnemonic::Vextracti128 | Mnemonic::Vextractf128
                if instr.op0_kind() == OpKind::Memory
                    && instr.op_count() == 3
                    && instr.immediate8() & 1 == 0 =>
            {
                let low = self.val(instr, 1);
                self.store(instr, low);
                true
            }
            _ => false,
        };
        if !modeled {
            self.unmodeled(instr);
        }
    }

    /// Lifts `shlx`, `shrx`, `sarx` and `rorx`: a shift by operand 2
    /// taken modulo the width, or a rotate right by it, flags untouched.
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction.
    /// * `bits` - The operand width, 32 or 64.
    fn bmi_shift(&mut self, instr: &Instruction, bits: u8) {
        let l = self.val(instr, 1);
        let count = fold(
            Op::And,
            self.val(instr, 2),
            Expr::Const(u64::from(bits) - 1),
            bits,
        );
        let (op, l) = match instr.mnemonic() {
            Mnemonic::Shrx if bits < 64 => (Op::Shr, mask(l, mask_bits(bits))),
            Mnemonic::Shrx => (Op::Shr, l),
            Mnemonic::Sarx if bits < 64 => (Op::Sar, sign_extend(l, bits)),
            Mnemonic::Sarx => (Op::Sar, l),
            Mnemonic::Rorx => (Op::Ror(bits), l),
            _ => (Op::Shl, l),
        };
        let (l, count) = if bits == 64 && self.bitness() == 64 {
            (widen64(l), widen64(count))
        } else {
            (l, count)
        };
        self.write_op0(instr, fold(op, l, count, bits));
    }

    /// Lifts `andn`, `bzhi` and `bextr`.
    ///
    /// SPEC: Intel SDM Vol. 2: `andn` is `~src1 & src2`; `bzhi` clears the
    /// bits of `src` from the index in the low byte of operand 2 up, and
    /// keeps `src` whole for an index at or past the width, CF saying so;
    /// `bextr` takes the field of `src` starting at the low byte of its
    /// control and as long as the next byte, zero past the operand's top.
    /// `andn` and `bextr` clear CF and OF, `bzhi` clears OF.
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction.
    /// * `bits` - The operand width, 32 or 64.
    ///
    /// # Returns
    ///
    /// Whether it was lifted: a `bextr` whose control is no constant is not.
    fn bmi_select(&mut self, instr: &Instruction, bits: u8) -> bool {
        let (a, b) = (self.bmi_val(instr, 1, bits), self.bmi_val(instr, 2, bits));
        let width = Expr::Const(u64::from(bits));
        let (v, carry, undefined) = match instr.mnemonic() {
            Mnemonic::Andn => (
                fold(Op::And, unary(UnOp::Not, a, bits), b, bits),
                Expr::Const(0),
                RflagsBits::PF | RflagsBits::AF,
            ),
            Mnemonic::Bzhi => {
                let n = fold(Op::And, b, Expr::Const(0xff), bits);
                let one = fold(Op::Shl, Expr::Const(1), n.clone(), bits);
                let low = fold(Op::Sub, one, Expr::Const(1), bits);
                let below = |cc| Cond {
                    cc: Cc(cc),
                    flags: Flags::Cmp(n.clone(), width.clone(), bits),
                };
                let kept = fold(Op::And, a.clone(), low, bits);
                (
                    ternary(below(ConditionCode::b), kept, a),
                    ternary(below(ConditionCode::ae), Expr::Const(1), Expr::Const(0)),
                    RflagsBits::PF | RflagsBits::AF,
                )
            }
            _ => {
                let Expr::Const(control) = b else {
                    return false;
                };
                let (start, len) = (control & 0xff, control >> 8 & 0xff);
                let field = if start >= u64::from(bits) {
                    Expr::Const(0)
                } else {
                    let whole = if bits < 64 {
                        mask(a, mask_bits(bits))
                    } else {
                        a
                    };
                    let shifted = fold(Op::Shr, whole, Expr::Const(start), bits);
                    let len = u8::try_from(len).unwrap_or(u8::MAX);
                    if len >= bits {
                        shifted
                    } else {
                        mask(shifted, mask_bits(len))
                    }
                };
                (
                    field,
                    Expr::Const(0),
                    RflagsBits::SF | RflagsBits::PF | RflagsBits::AF,
                )
            }
        };
        self.flags = self.bmi_flags(&v, carry, undefined, bits);
        self.write_op0(instr, v);
        true
    }

    /// Lifts `blsr` (`x & (x - 1)`), `blsi` (`x & -x`) and `blsmsk`
    /// (`x ^ (x - 1)`).
    ///
    /// SPEC: Intel SDM Vol. 2, BLSR/BLSI/BLSMSK: CF is set for a zero
    /// source by `blsr` and `blsmsk` and for a nonzero one by `blsi`, OF is
    /// cleared, and AF and PF are undefined; `blsmsk` clears ZF, which its
    /// never-zero result says too.
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction.
    /// * `bits` - The operand width, 32 or 64.
    fn lowest_bit(&mut self, instr: &Instruction, bits: u8) {
        let x = self.bmi_val(instr, 1, bits);
        let less = || fold(Op::Sub, x.clone(), Expr::Const(1), bits);
        let (v, carry_cc) = match instr.mnemonic() {
            Mnemonic::Blsr => (fold(Op::And, x.clone(), less(), bits), ConditionCode::e),
            Mnemonic::Blsi => (
                fold(Op::And, x.clone(), unary(UnOp::Neg, x.clone(), bits), bits),
                ConditionCode::ne,
            ),
            _ => (fold(Op::Xor, x.clone(), less(), bits), ConditionCode::e),
        };
        let zero = Cond {
            cc: Cc(carry_cc),
            flags: Flags::Test(x.clone(), x, bits),
        };
        let carry = ternary(zero, Expr::Const(1), Expr::Const(0));
        self.flags = self.bmi_flags(&v, carry, RflagsBits::PF | RflagsBits::AF, bits);
        self.write_op0(instr, v);
    }

    /// Returns operand `n` at the operation's width: in 64-bit code a
    /// 32-bit value a 64-bit operation reads is widened ([`widen64`]), so
    /// the `~` and `-` of C act on all 64 bits.
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction.
    /// * `n` - The operand index.
    /// * `bits` - The operand width, 32 or 64.
    fn bmi_val(&mut self, instr: &Instruction, n: u32, bits: u8) -> Expr {
        let v = self.val(instr, n);
        self.at_width(v, bits)
    }

    /// Returns `v` widened ([`widen64`]) when a 64-bit operation in 64-bit
    /// code reads it, else `v` itself.
    ///
    /// # Arguments
    ///
    /// * `v` - The value.
    /// * `bits` - The operand width, 32 or 64.
    fn at_width(&self, v: Expr, bits: u8) -> Expr {
        if bits == 64 && self.bitness() == 64 {
            widen64(v)
        } else {
            v
        }
    }

    /// Marks an EVEX instruction with an opmask, zeroing or an embedded
    /// broadcast unmodeled: no model here reads them.
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction.
    ///
    /// # Returns
    ///
    /// Whether it was one, so the caller lifts nothing more of it.
    pub(super) fn evex_masked(&mut self, instr: &Instruction) -> bool {
        let masked =
            instr.op_mask() != Register::None || instr.zeroing_masking() || instr.is_broadcast();
        if masked {
            self.unmodeled(instr);
        }
        masked
    }

    /// Lifts `mulx hi, lo, src`: the unsigned product of rdx (edx) and
    /// `src`, its high half to operand 0 and low half to operand 1, flags
    /// untouched. One register named twice gets the high half.
    ///
    /// # Arguments
    ///
    /// * `instr` - The instruction.
    /// * `bits` - The operand width, 32 or 64.
    fn mulx(&mut self, instr: &Instruction, bits: u8) {
        let a = self.reg_read(sized_register(self.rdx(), bits));
        let a = self.at_width(a, bits);
        let b = self.bmi_val(instr, 2, bits);
        let lo = fold(Op::Mul, a.clone(), b.clone(), bits);
        let hi = fold(Op::MulHi(bits), a, b, bits);
        self.reg_write_all(vec![(instr.op1_register(), lo), (instr.op0_register(), hi)]);
    }

    /// Returns the flags a BMI1 instruction leaves for the readers after it.
    ///
    /// Each one sets ZF and SF from its result and clears OF, as
    /// [`Flags::Test`] of the result states, and sets CF its own way. Where
    /// no reader needs CF unless it is clear, nor a flag the instruction
    /// leaves undefined, that is the record; where CF alone is read, a
    /// [`Flags::Truth`] of the carry; else a truth of ZF alone, every other
    /// code undecided.
    ///
    /// # Arguments
    ///
    /// * `v` - The result.
    /// * `carry` - CF as a 0 or 1 value.
    /// * `undefined` - The flags the manual leaves undefined ([`RflagsBits`]).
    /// * `bits` - The operand width.
    fn bmi_flags(&self, v: &Expr, carry: Expr, undefined: u32, bits: u8) -> Flags {
        let needed = self.flags_needed;
        let carry_clear = carry == Expr::Const(0);
        if needed & undefined == 0 && (needed & RflagsBits::CF == 0 || carry_clear) {
            return Flags::Test(v.clone(), v.clone(), bits);
        }
        if needed & !RflagsBits::CF == 0 {
            return Flags::Truth(carry, Cc(ConditionCode::b));
        }
        let zero = Cond {
            cc: Cc(ConditionCode::e),
            flags: Flags::Test(v.clone(), v.clone(), bits),
        };
        Flags::Truth(
            ternary(zero, Expr::Const(1), Expr::Const(0)),
            Cc(ConditionCode::e),
        )
    }
}
