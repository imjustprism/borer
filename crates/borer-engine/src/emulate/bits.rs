//! Bit-level integer instructions: one-bit tests and updates, scans and
//! counts, byte swaps, double-width shifts, and widening multiplies.
//!
//! These are the integer instructions a real binary uses that the core
//! arithmetic does not cover. Measured over five system binaries, a bit
//! test was the most common instruction the emulator stopped on: a flag
//! word is read with `bt`, a lock is taken with `lock bts`, and a string
//! routine finds its terminator with `bsf` or `tzcnt`.

use super::{Emulator, Stop, lo64, mask, op_bits, operand_bytes, remainder, sign_extend, sized_ax};
use crate::isa::x86::{Instruction, Mnemonic, OpKind, Register};
use crate::num::{lo32, saturating_usize};

/// Whether `m` is one of the BMI1 and BMI2 instructions, or `crc32`,
/// which [`Emulator::bmi`] runs.
///
/// # Arguments
///
/// * `m` - The mnemonic.
pub(super) fn is_bmi(m: Mnemonic) -> bool {
    matches!(
        m,
        Mnemonic::Shlx
            | Mnemonic::Shrx
            | Mnemonic::Sarx
            | Mnemonic::Rorx
            | Mnemonic::Andn
            | Mnemonic::Bzhi
            | Mnemonic::Bextr
            | Mnemonic::Blsr
            | Mnemonic::Blsi
            | Mnemonic::Blsmsk
            | Mnemonic::Mulx
            | Mnemonic::Pdep
            | Mnemonic::Pext
            | Mnemonic::Crc32
    )
}

/// The polynomial of CRC-32C (Castagnoli), bit-reflected.
const CRC32C_REFLECTED: u64 = 0x82f6_3b78;

/// Returns the CRC-32C `crc32` computes: `crc` carried over the low `bits`
/// of `v`, least significant bit first, with no inversion.
///
/// SPEC: Intel SDM Vol. 2, CRC32: the bit-reflected CRC of the source with
/// the polynomial `0x11edc6f41`; each bit of the source in turn, from bit
/// 0, is shifted into the reflected remainder.
///
/// # Arguments
///
/// * `crc` - The remainder so far; its low 32 bits are read.
/// * `v` - The data.
/// * `bits` - How many of its low bits to take: 8, 16, 32 or 64.
pub(crate) fn crc32c(crc: u64, v: u64, bits: u32) -> u64 {
    (0..bits.min(64)).fold(crc & 0xffff_ffff, |r, k| {
        let low = (r ^ v >> k) & 1;
        r >> 1 ^ (CRC32C_REFLECTED & low.wrapping_neg())
    })
}

/// Returns the set bits of `m` one at a time, lowest first, each as its
/// own value.
///
/// # Arguments
///
/// * `m` - The mask.
fn set_bits(m: u64) -> impl Iterator<Item = u64> {
    std::iter::successors((m != 0).then_some(m), |&rest| {
        let next = rest & (rest - 1);
        (next != 0).then_some(next)
    })
    .map(|rest| rest & rest.wrapping_neg())
}

/// Returns `pdep x, m`: the low bits of `x`, in order, at the set bits of
/// `m`.
///
/// # Arguments
///
/// * `x` - The source.
/// * `m` - The mask, already cut to the operand width.
pub(crate) fn pdep(x: u64, m: u64) -> u64 {
    set_bits(m)
        .zip(0u32..)
        .filter(|&(_, k)| x >> k & 1 == 1)
        .fold(0, |r, (bit, _)| r | bit)
}

/// Returns `pext x, m`: the bits of `x` at the set bits of `m`, packed
/// into the low bits in order.
///
/// # Arguments
///
/// * `x` - The source.
/// * `m` - The mask, already cut to the operand width.
pub(crate) fn pext(x: u64, m: u64) -> u64 {
    set_bits(m)
        .zip(0u32..)
        .filter(|&(bit, _)| x & bit != 0)
        .fold(0, |r, (_, k)| r | 1 << k)
}

impl Emulator<'_> {
    /// `bt`, `bts`, `btr` and `btc`: copies one bit of operand 0 into the
    /// carry flag, then leaves it, sets it, clears it or flips it.
    ///
    /// A register offset into memory addresses a bit string rather than the
    /// operand alone: its high bits, signed, move the address by whole
    /// operands, so `bt dword [rcx], eax` with `eax` 100 tests bit 4 of the
    /// fourth dword past `rcx`. An immediate offset, or any offset into a
    /// register, is taken modulo the width. Only the carry is defined after;
    /// the overflow goes unknown and the zero flag is kept.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction.
    /// * `m` - Its mnemonic.
    ///
    /// # Errors
    ///
    /// When an operand cannot be read or written.
    pub(super) fn bit_test(&mut self, i: &Instruction, m: Mnemonic) -> Result<Option<u64>, Stop> {
        let bits = op_bits(i);
        let offset = self.operand(i, 1)?;
        let (at, bit) = if i.op0_kind() == OpKind::Memory && i.op1_kind() == OpKind::Register {
            let signed = sign_extend(offset, bits);
            let width = i64::from(bits);
            let base = self.mem_addr(i)?;
            let moved = base.wrapping_add_signed(signed.div_euclid(width) * (width / 8));
            (
                Some(self.narrow(moved)),
                lo32(signed.rem_euclid(width).cast_unsigned()),
            )
        } else {
            (None, lo32(offset % u64::from(bits)))
        };
        let bytes = saturating_usize(u64::from(bits / 8));
        let v = match at {
            Some(a) => self.load(a, bytes)?,
            None => self.operand(i, 0)?,
        };
        self.flags_carry = v >> bit & 1 == 1;
        self.flags_over = None;
        let r = match m {
            Mnemonic::Bts => v | 1 << bit,
            Mnemonic::Btr => v & !(1 << bit),
            Mnemonic::Btc => v ^ 1 << bit,
            _ => return Ok(None),
        };
        match at {
            Some(a) => self.write(a, r, bytes)?,
            None => self.store(i, r)?,
        }
        Ok(None)
    }

    /// `bsf`, `bsr`, `tzcnt`, `lzcnt` and `popcnt`.
    ///
    /// A scan of zero sets the zero flag and leaves its destination as it
    /// was, which is what the hardware does though only AMD documents it;
    /// the counts define zero as the width. `tzcnt` and `lzcnt` are taken
    /// as themselves, not as the `bsf` and `bsr` an older CPU decodes them
    /// as.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction.
    /// * `m` - Its mnemonic.
    ///
    /// # Errors
    ///
    /// When an operand cannot be read or written.
    pub(super) fn bit_count(&mut self, i: &Instruction, m: Mnemonic) -> Result<Option<u64>, Stop> {
        let bits = op_bits(i);
        let v = mask(self.operand(i, 1)?, bits);
        self.flags_over = None;
        let r = match m {
            Mnemonic::Bsf | Mnemonic::Bsr => {
                self.flags_zero = v == 0;
                if v == 0 {
                    return Ok(None);
                }
                if m == Mnemonic::Bsf {
                    v.trailing_zeros()
                } else {
                    v.ilog2()
                }
            }
            Mnemonic::Tzcnt | Mnemonic::Lzcnt => {
                let r = if m == Mnemonic::Tzcnt {
                    v.trailing_zeros().min(bits)
                } else {
                    v.leading_zeros() - (64 - bits)
                };
                self.flags_carry = v == 0;
                self.flags_zero = r == 0;
                r
            }
            _ => {
                self.flags_zero = v == 0;
                self.flags_carry = false;
                self.flags_sign = false;
                self.flags_parity = false;
                self.flags_over = Some(false);
                v.count_ones()
            }
        };
        self.store(i, u64::from(r))?;
        Ok(None)
    }

    /// `bswap`: reverses the bytes of a 32- or 64-bit register, the step
    /// that reads a big-endian length or checksum.
    ///
    /// # Errors
    ///
    /// Unmodeled for the 16-bit form, whose result the manual leaves
    /// undefined.
    pub(super) fn byte_swap(&mut self, i: &Instruction) -> Result<Option<u64>, Stop> {
        let v = self.operand(i, 0)?;
        let r = match op_bits(i) {
            64 => v.swap_bytes(),
            32 => u64::from(lo32(v).swap_bytes()),
            _ => return Err(Stop::Unmodeled("16-bit Bswap".to_owned())),
        };
        self.store(i, r)?;
        Ok(None)
    }

    /// `shld` and `shrd`: shifts operand 0, filling the vacated bits from
    /// operand 1, by an immediate or `cl`. A compiler builds a 128-bit shift
    /// from these, and a 32-bit target every 64-bit one.
    ///
    /// SPEC: Intel SDM Vol. 2, SHLD/SHRD: a count of 0 affects no flag;
    /// otherwise CF is the last bit shifted out of operand 0, ZF, SF and PF
    /// follow the result, and OF is set on a change of sign for a count of
    /// 1 and undefined past it, which leaves it unknown here.
    ///
    /// # Errors
    ///
    /// When an operand cannot be read or written, or unmodeled for a 16-bit
    /// count past the width, whose result the manual leaves undefined.
    pub(super) fn double_shift(
        &mut self,
        i: &Instruction,
        m: Mnemonic,
    ) -> Result<Option<u64>, Stop> {
        let bits = op_bits(i);
        let a = mask(self.operand(i, 0)?, bits);
        let b = mask(self.operand(i, 1)?, bits);
        let modulo = if bits == 64 { 0x3f } else { 0x1f };
        let count = lo32(self.operand(i, 2)? & modulo);
        if count == 0 {
            self.store(i, a)?;
            return Ok(None);
        }
        if count > bits {
            return Err(Stop::Unmodeled(format!("{m:?} past the width")));
        }
        let (r, carry) = if m == Mnemonic::Shld {
            let wide = (u128::from(a) << bits | u128::from(b)) << count;
            (lo64(wide >> bits), a >> (bits - count) & 1 == 1)
        } else {
            let wide = (u128::from(b) << bits | u128::from(a)) >> count;
            (lo64(wide), a >> (count - 1) & 1 == 1)
        };
        let r = mask(r, bits);
        self.flags_carry = carry;
        self.set_flags(r, bits);
        self.flags_over = (count == 1).then(|| (r ^ a) >> (bits - 1) & 1 == 1);
        self.store(i, r)?;
        Ok(None)
    }

    /// The BMI1 and BMI2 instructions ([`is_bmi`]): `shlx`, `shrx` and
    /// `sarx` shift by a register taken modulo the width and leave the
    /// flags alone, `rorx` rotates by an immediate, `andn` ands the
    /// complement of its first source and sets the flags of the result, and
    /// the rest go to [`Emulator::bit_field`], [`Emulator::mulx`] and
    /// [`Emulator::bit_gather`].
    ///
    /// # Errors
    ///
    /// When an operand cannot be read or written.
    pub(super) fn bmi(&mut self, i: &Instruction, m: Mnemonic) -> Result<Option<u64>, Stop> {
        match m {
            Mnemonic::Bzhi
            | Mnemonic::Bextr
            | Mnemonic::Blsr
            | Mnemonic::Blsi
            | Mnemonic::Blsmsk => {
                return self.bit_field(i, m);
            }
            Mnemonic::Mulx => return self.mulx(i),
            Mnemonic::Pdep | Mnemonic::Pext | Mnemonic::Crc32 => return self.bit_gather(i, m),
            _ => {}
        }
        let bits = op_bits(i);
        let a = mask(self.operand(i, 1)?, bits);
        let b = self.operand(i, 2)?;
        let count = lo32(b & u64::from(bits - 1));
        let r = match m {
            Mnemonic::Shlx => a << count,
            Mnemonic::Shrx => a >> count,
            Mnemonic::Sarx => (sign_extend(a, bits) >> count).cast_unsigned(),
            Mnemonic::Rorx => {
                if count == 0 {
                    a
                } else {
                    a >> count | a << (bits - count)
                }
            }
            _ => {
                let r = mask(!a & b, bits);
                self.flags_carry = false;
                self.set_flags(r, bits);
                self.flags_over = Some(false);
                r
            }
        };
        self.store(i, mask(r, bits))?;
        Ok(None)
    }

    /// The BMI1 field instructions: `bzhi`, `bextr`, `blsr`, `blsi` and
    /// `blsmsk`.
    ///
    /// SPEC: Intel SDM Vol. 2. `bzhi` clears the bits of operand 1 from the
    /// index in the low byte of operand 2 up, CF set for an index at or past
    /// the width, which keeps the source whole. `bextr` takes the field of
    /// operand 1 starting at the control's low byte and as long as its next
    /// byte, zero past the operand's top, and clears CF. `blsr` is `x & (x -
    /// 1)` and `blsmsk` `x ^ (x - 1)`, CF set for a zero source; `blsi` is
    /// `x & -x`, CF set for a nonzero one. ZF and SF follow the result and
    /// OF is clear after each; AF and PF (and SF after `bextr`) are
    /// undefined, left here as the result gives them.
    ///
    /// # Errors
    ///
    /// When an operand cannot be read or written.
    pub(super) fn bit_field(&mut self, i: &Instruction, m: Mnemonic) -> Result<Option<u64>, Stop> {
        let bits = op_bits(i);
        let x = mask(self.operand(i, 1)?, bits);
        let (r, carry) = match m {
            Mnemonic::Bzhi => {
                let n = self.operand(i, 2)? & 0xff;
                if n < u64::from(bits) {
                    (x & ((1 << n) - 1), false)
                } else {
                    (x, true)
                }
            }
            Mnemonic::Bextr => {
                let control = self.operand(i, 2)?;
                let (start, len) = (control & 0xff, control >> 8 & 0xff);
                let field = x.checked_shr(lo32(start)).unwrap_or(0);
                (field & mask(u64::MAX, lo32(len)), false)
            }
            Mnemonic::Blsr => (x & x.wrapping_sub(1), x == 0),
            Mnemonic::Blsi => (x & x.wrapping_neg(), x != 0),
            _ => (x ^ x.wrapping_sub(1), x == 0),
        };
        let r = mask(r, bits);
        self.flags_carry = carry;
        self.set_flags(r, bits);
        self.flags_over = Some(false);
        self.store(i, r)?;
        Ok(None)
    }

    /// `mulx hi, lo, src`: the unsigned product of `edx` or `rdx` and
    /// operand 2, the low half to operand 1 and then the high half to
    /// operand 0, so one register named twice ends with the high half. The
    /// flags stay as they were.
    ///
    /// # Errors
    ///
    /// When the source cannot be read.
    pub(super) fn mulx(&mut self, i: &Instruction) -> Result<Option<u64>, Stop> {
        let bits = op_bits(i);
        let w = operand_bytes(i, 0);
        let p = u128::from(mask(self.reg_sized(remainder(w)), bits))
            * u128::from(mask(self.operand(i, 2)?, bits));
        self.set_reg_sized(i.op1_register(), mask(lo64(p), bits));
        self.set_reg_sized(i.op0_register(), mask(lo64(p >> bits), bits));
        Ok(None)
    }

    /// `pdep`, `pext` and `crc32`, which leave the flags alone.
    ///
    /// `pdep` and `pext` take their source from operand 1 and their mask
    /// from operand 2 ([`pdep`], [`pext`]). `crc32` carries the low 32 bits
    /// of operand 0 over operand 1 at its own width ([`crc32c`]); a 64-bit
    /// destination gets the remainder zero-extended.
    ///
    /// # Errors
    ///
    /// When an operand cannot be read or written.
    pub(super) fn bit_gather(&mut self, i: &Instruction, m: Mnemonic) -> Result<Option<u64>, Stop> {
        let bits = op_bits(i);
        let r = match m {
            Mnemonic::Crc32 => {
                let width = u32::try_from(operand_bytes(i, 1) * 8).unwrap_or(64);
                crc32c(self.operand(i, 0)?, self.operand(i, 1)?, width)
            }
            Mnemonic::Pdep => pdep(self.operand(i, 1)?, mask(self.operand(i, 2)?, bits)),
            _ => pext(self.operand(i, 1)?, mask(self.operand(i, 2)?, bits)),
        };
        self.store(i, mask(r, bits))?;
        Ok(None)
    }

    /// The one-operand `mul` and `imul`: the accumulator times operand 0,
    /// the double-width product in `ah:al`, `dx:ax`, `edx:eax` or
    /// `rdx:rax`. A compiler divides by a constant with the high half of
    /// one, and a hash mixes with the whole product.
    ///
    /// Carry and overflow say the product needs its high half: any bit of
    /// it for `mul`, anything but the low half's sign for `imul`.
    ///
    /// # Errors
    ///
    /// When the operand cannot be read.
    pub(super) fn widening_multiply(
        &mut self,
        i: &Instruction,
        m: Mnemonic,
    ) -> Result<Option<u64>, Stop> {
        let w = operand_bytes(i, 0);
        let bits = op_bits(i);
        let src = self.operand(i, 0)?;
        let acc = self.reg_sized(sized_ax(w));
        let (lo, hi, wide) = if m == Mnemonic::Mul {
            let p = u128::from(mask(acc, bits)) * u128::from(mask(src, bits));
            let hi = mask(lo64(p >> bits), bits);
            (mask(lo64(p), bits), hi, hi != 0)
        } else {
            let p = i128::from(sign_extend(acc, bits)) * i128::from(sign_extend(src, bits));
            let lo = mask(lo64(p.cast_unsigned()), bits);
            (
                lo,
                mask(lo64((p >> bits).cast_unsigned()), bits),
                p != i128::from(sign_extend(lo, bits)),
            )
        };
        if w == 1 {
            self.set_reg_sized(Register::AX, hi << 8 | lo);
        } else {
            self.set_reg_sized(sized_ax(w), lo);
            self.set_reg_sized(remainder(w), hi);
        }
        self.flags_carry = wide;
        self.set_flags(lo, bits);
        self.flags_over = Some(wide);
        Ok(None)
    }

    /// The two- and three-operand `imul`: a product truncated to operand 0's
    /// width, with carry and overflow set when the truncation lost anything.
    ///
    /// Rust checks every multiply for overflow this way (`imul` then `jo` or
    /// `seto`), so a product that left the flags as they were took whichever
    /// branch the instruction before had chosen.
    ///
    /// # Arguments
    ///
    /// * `i` - The instruction.
    /// * `a` - The multiplicand.
    /// * `b` - The multiplier.
    ///
    /// # Errors
    ///
    /// When the destination cannot be written.
    pub(super) fn truncating_multiply(
        &mut self,
        i: &Instruction,
        a: u64,
        b: u64,
    ) -> Result<Option<u64>, Stop> {
        let bits = op_bits(i);
        let p = i128::from(sign_extend(a, bits)) * i128::from(sign_extend(b, bits));
        let r = mask(lo64(p.cast_unsigned()), bits);
        let lost = p != i128::from(sign_extend(r, bits));
        self.flags_carry = lost;
        self.set_flags(r, bits);
        self.flags_over = Some(lost);
        self.store(i, r)?;
        Ok(None)
    }
}

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests {
    use super::super::tests::{image, returned};

    /// A bit test copies the bit into the carry; a register offset into
    /// memory walks a bit string, whole dwords at a time and backward for a
    /// negative offset.
    #[test]
    fn bit_tests_read_and_write_a_bit_string() {
        let emu = returned(image(
            &[
                0xb8, 0x10, 0x00, 0x00, 0x00, 0x0f, 0xba, 0xe0, 0x04, 0x0f, 0x92, 0xc1, 0xbe, 0x00,
                0x20, 0x00, 0x00, 0xba, 0x64, 0x00, 0x00, 0x00, 0x0f, 0xab, 0x16, 0xba, 0xff, 0xff,
                0xff, 0xff, 0x0f, 0xab, 0x56, 0x10, 0x44, 0x8b, 0x46, 0x0c, 0x0f, 0xba, 0xf8, 0x04,
                0x0f, 0x92, 0xc3, 0xc3,
            ],
            &[],
        ));
        assert_eq!(emu.register("rcx"), Some(1), "bit 4 of 0x10 is set");
        assert_eq!(
            emu.register("r8"),
            Some(0x8000_0010),
            "bit 100 is bit 4 of the fourth dword; bit -1 is bit 31 of the one before 0x2010"
        );
        assert_eq!(emu.register("rax"), Some(0), "btc cleared the bit");
        assert_eq!(emu.register("rbx"), Some(1), "btc reported it was set");
    }

    /// `mul` and one-operand `imul` fill the high half and say whether it
    /// was needed; a truncating `imul` says whether it lost bits.
    #[test]
    fn multiplies_widen_or_report_what_they_lost() {
        let emu = returned(image(
            &[
                0x48, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff, 0x48, 0xc7, 0xc1, 0x02, 0x00, 0x00, 0x00,
                0x48, 0xf7, 0xe1, 0x0f, 0x92, 0xc3, 0x49, 0x89, 0xc0, 0x49, 0x89, 0xd1, 0xb8, 0xfd,
                0xff, 0xff, 0xff, 0xb9, 0x05, 0x00, 0x00, 0x00, 0xf7, 0xe9, 0x41, 0x0f, 0x90, 0xc2,
                0xb8, 0x00, 0x00, 0x00, 0x40, 0x6b, 0xc0, 0x04, 0x41, 0x0f, 0x90, 0xc3, 0xb0, 0xc8,
                0xb1, 0x03, 0xf6, 0xe1, 0xc3,
            ],
            &[],
        ));
        assert_eq!(emu.register("r8"), Some(0xffff_ffff_ffff_fffe));
        assert_eq!(emu.register("r9"), Some(1));
        assert_eq!(emu.register("rbx"), Some(1), "the high half was needed");
        assert_eq!(
            emu.register("rdx"),
            Some(0xffff_ffff),
            "-15 spread into edx"
        );
        assert_eq!(emu.register("r10"), Some(0), "-15 fits eax");
        assert_eq!(emu.register("r11"), Some(1), "2^32 does not fit eax");
        assert_eq!(emu.register("rax"), Some(0x258), "200 * 3 fills ax");
    }

    /// Scans find the lowest and highest set bit, the counts count, and a
    /// scan of zero leaves its destination and sets the zero flag.
    #[test]
    fn scans_and_counts_find_the_bits() {
        let emu = returned(image(
            &[
                0xb8, 0xf0, 0x00, 0x00, 0x00, 0x0f, 0xbc, 0xc8, 0x0f, 0xbd, 0xd0, 0xf3, 0x44, 0x0f,
                0xbc, 0xc0, 0xf3, 0x44, 0x0f, 0xbd, 0xc8, 0xf3, 0x44, 0x0f, 0xb8, 0xd0, 0x31, 0xf6,
                0xbf, 0x07, 0x00, 0x00, 0x00, 0x0f, 0xbc, 0xfe, 0x41, 0x0f, 0x94, 0xc3, 0xf3, 0x44,
                0x0f, 0xbc, 0xe6, 0xc3,
            ],
            &[],
        ));
        assert_eq!(emu.register("rcx"), Some(4));
        assert_eq!(emu.register("rdx"), Some(7));
        assert_eq!(emu.register("r8"), Some(4));
        assert_eq!(emu.register("r9"), Some(24));
        assert_eq!(emu.register("r10"), Some(4));
        assert_eq!(
            emu.register("rdi"),
            Some(7),
            "a scan of zero writes nothing"
        );
        assert_eq!(emu.register("r11"), Some(1));
        assert_eq!(emu.register("r12"), Some(32), "tzcnt of zero is the width");
    }

    /// The BMI shifts take their count modulo the width from a register.
    #[test]
    fn bmi_shifts_count_modulo_the_width() {
        let emu = returned(image(
            &[
                0xb8, 0x01, 0x00, 0x00, 0x00, 0xb9, 0x21, 0x00, 0x00, 0x00, 0xc4, 0xe2, 0x71, 0xf7,
                0xd0, 0xc3,
            ],
            &[],
        ));
        assert_eq!(emu.register("rdx"), Some(2), "33 is 1 modulo 32");
    }

    /// The BMI1 field instructions give the SDM's values.
    ///
    /// Worked by hand from `rax = 0x8000_0000_0000_f0f0`: `bzhi` at index 8 keeps the low
    /// byte and at index 64 (and 96 for a dword) keeps the source whole
    /// and sets CF; `bextr` takes four bits up for a byte, and a field
    /// running past the top reads zero there; `blsr`, `blsi` and `blsmsk`
    /// clear, isolate and mask up to the lowest set bit, and `blsr` of zero
    /// sets CF.
    #[test]
    fn bmi1_fields_match_the_manual() {
        let emu = returned(image(
            &[
                0x48, 0xb8, 0xf0, 0xf0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0xb9, 0x08, 0x00, 0x00,
                0x00, 0xc4, 0xe2, 0xf0, 0xf5, 0xd0, 0xb9, 0x40, 0x01, 0x00, 0x00, 0xc4, 0xe2, 0xf0,
                0xf5, 0xf0, 0x41, 0x0f, 0x92, 0xc0, 0xb9, 0x04, 0x08, 0x00, 0x00, 0xc4, 0xe2, 0xf0,
                0xf7, 0xf8, 0xb9, 0x3c, 0x40, 0x00, 0x00, 0xc4, 0x62, 0xf0, 0xf7, 0xc8, 0xc4, 0xe2,
                0xa8, 0xf3, 0xc8, 0x45, 0x31, 0xdb, 0xc4, 0xc2, 0xa0, 0xf3, 0xcb, 0x0f, 0x92, 0xc3,
                0xc4, 0xe2, 0x98, 0xf3, 0xd8, 0xc4, 0xe2, 0x90, 0xf3, 0xd0, 0xb9, 0x0c, 0x01, 0x00,
                0x00, 0xc4, 0x62, 0x70, 0xf5, 0xf0, 0xb9, 0x60, 0x00, 0x00, 0x00, 0xc4, 0x62, 0x70,
                0xf5, 0xf8, 0xc3,
            ],
            &[],
        ));
        assert_eq!(emu.register("rdx"), Some(0xf0), "bzhi rdx, rax, 8");
        assert_eq!(
            emu.register("rsi"),
            Some(0x8000_0000_0000_f0f0),
            "bzhi at 64"
        );
        assert_eq!(emu.register("r8"), Some(1), "an index at the width sets CF");
        assert_eq!(emu.register("rdi"), Some(0x0f), "bextr start 4, length 8");
        assert_eq!(emu.register("r9"), Some(8), "bextr start 60, length 64");
        assert_eq!(emu.register("r10"), Some(0x8000_0000_0000_f0e0), "blsr");
        assert_eq!(emu.register("r11"), Some(0), "blsr of zero");
        assert_eq!(emu.register("rbx"), Some(1), "blsr of zero sets CF");
        assert_eq!(emu.register("r12"), Some(0x10), "blsi");
        assert_eq!(emu.register("r13"), Some(0x1f), "blsmsk");
        assert_eq!(emu.register("r14"), Some(0x0f0), "bzhi r14d, eax, 12");
        assert_eq!(emu.register("r15"), Some(0xf0f0), "bzhi r15d, eax, 96");
    }

    /// `mulx` splits the product of `rdx` and its source, high half first:
    /// `(2^64 - 1) * 3` is `2 : 2^64 - 3`, the dword `0x8000_0001 * 6` is
    /// `3 : 6`, and a register named twice keeps the high half.
    #[test]
    fn mulx_splits_the_product() {
        let emu = returned(image(
            &[
                0x48, 0xc7, 0xc2, 0xff, 0xff, 0xff, 0xff, 0xb9, 0x03, 0x00, 0x00, 0x00, 0xc4, 0x62,
                0xb3, 0xf6, 0xc1, 0xba, 0x01, 0x00, 0x00, 0x80, 0xb9, 0x06, 0x00, 0x00, 0x00, 0xc4,
                0x62, 0x23, 0xf6, 0xd1, 0x48, 0xc7, 0xc2, 0xff, 0xff, 0xff, 0xff, 0xbe, 0x03, 0x00,
                0x00, 0x00, 0xc4, 0xe2, 0xcb, 0xf6, 0xf6, 0xc3,
            ],
            &[],
        ));
        assert_eq!(emu.register("r8"), Some(2));
        assert_eq!(emu.register("r9"), Some(0xffff_ffff_ffff_fffd));
        assert_eq!(emu.register("r10"), Some(3));
        assert_eq!(emu.register("r11"), Some(6));
        assert_eq!(emu.register("rsi"), Some(2), "one register named twice");
    }

    /// `crc32` at every source width gives CRC-32C's published check value.
    ///
    /// From all ones over `"123456789"`, by dwords, by a qword, by words
    /// and a byte register, then inverted, each reads `0xe306_9283`.
    /// `pdep` puts `0b1011` at the low four bits of mask `0xf0f0` (`0xb0`),
    /// `pext` packs `0xabcd` through `0xff00` (`0xab`) and the two end bits
    /// of a qword (3), and a dword `pdep` of all ones fills its mask.
    #[test]
    fn crc32_pdep_and_pext_match_the_manual() {
        let emu = returned(image(
            &[
                0xb8, 0xff, 0xff, 0xff, 0xff, 0xf2, 0x0f, 0x38, 0xf1, 0x05, 0xf2, 0x0f, 0x00, 0x00,
                0xf2, 0x0f, 0x38, 0xf1, 0x05, 0xed, 0x0f, 0x00, 0x00, 0xf2, 0x0f, 0x38, 0xf0, 0x05,
                0xe8, 0x0f, 0x00, 0x00, 0xf7, 0xd0, 0x49, 0x89, 0xc0, 0x48, 0xc7, 0xc0, 0xff, 0xff,
                0xff, 0xff, 0xf2, 0x48, 0x0f, 0x38, 0xf1, 0x05, 0xca, 0x0f, 0x00, 0x00, 0xf2, 0x0f,
                0x38, 0xf0, 0x05, 0xc9, 0x0f, 0x00, 0x00, 0xf7, 0xd0, 0x49, 0x89, 0xc1, 0xb9, 0xff,
                0xff, 0xff, 0xff, 0x66, 0xf2, 0x0f, 0x38, 0xf1, 0x0d, 0xad, 0x0f, 0x00, 0x00, 0x66,
                0xf2, 0x0f, 0x38, 0xf1, 0x0d, 0xa5, 0x0f, 0x00, 0x00, 0x66, 0xf2, 0x0f, 0x38, 0xf1,
                0x0d, 0x9d, 0x0f, 0x00, 0x00, 0x66, 0xf2, 0x0f, 0x38, 0xf1, 0x0d, 0x95, 0x0f, 0x00,
                0x00, 0x8a, 0x15, 0x91, 0x0f, 0x00, 0x00, 0xf2, 0x0f, 0x38, 0xf0, 0xca, 0xf7, 0xd1,
                0x49, 0x89, 0xca, 0xbe, 0x0b, 0x00, 0x00, 0x00, 0xbf, 0xf0, 0xf0, 0x00, 0x00, 0xc4,
                0x62, 0xcb, 0xf5, 0xdf, 0xbe, 0xcd, 0xab, 0x00, 0x00, 0xbf, 0x00, 0xff, 0x00, 0x00,
                0xc4, 0x62, 0xca, 0xf5, 0xe7, 0x48, 0xbe, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
                0x80, 0xc4, 0x62, 0xca, 0xf5, 0xee, 0xbe, 0xff, 0xff, 0xff, 0xff, 0xbf, 0x01, 0x00,
                0x00, 0x80, 0xc4, 0x62, 0x4b, 0xf5, 0xf7, 0xc3,
            ],
            b"123456789",
        ));
        assert_eq!(
            emu.register("r8"),
            Some(0xe306_9283),
            "by dwords and a byte"
        );
        assert_eq!(
            emu.register("r9"),
            Some(0xe306_9283),
            "by a qword and a byte"
        );
        assert_eq!(
            emu.register("r10"),
            Some(0xe306_9283),
            "by words and a byte register"
        );
        assert_eq!(emu.register("r11"), Some(0xb0), "pdep");
        assert_eq!(emu.register("r12"), Some(0xab), "pext");
        assert_eq!(emu.register("r13"), Some(3), "pext of a qword's end bits");
        assert_eq!(
            emu.register("r14"),
            Some(0x8000_0001),
            "a dword pdep fills its mask"
        );
    }

    /// Byte swaps, double-width shifts, and the flags `lahf`, `setp` and
    /// `cmc` read and write.
    #[test]
    fn swaps_double_shifts_and_flag_moves() {
        let emu = returned(image(
            &[
                0xbb, 0x44, 0x33, 0x22, 0x11, 0x0f, 0xcb, 0x48, 0xb9, 0x08, 0x07, 0x06, 0x05, 0x04,
                0x03, 0x02, 0x01, 0x48, 0x0f, 0xc9, 0xb8, 0x01, 0x00, 0x00, 0x80, 0xba, 0x00, 0x00,
                0x00, 0xf0, 0x0f, 0xa4, 0xd0, 0x04, 0xbe, 0xf1, 0x00, 0x00, 0x00, 0xbf, 0x0a, 0x00,
                0x00, 0x00, 0x0f, 0xac, 0xfe, 0x04, 0x41, 0x0f, 0x92, 0xc0, 0x41, 0xb9, 0x03, 0x00,
                0x00, 0x00, 0x45, 0x85, 0xc9, 0x41, 0x0f, 0x9a, 0xc2, 0x9f, 0xf9, 0xf5, 0x41, 0x0f,
                0x92, 0xc3, 0xc3,
            ],
            &[],
        ));
        assert_eq!(emu.register("rbx"), Some(0x4433_2211));
        assert_eq!(emu.register("rcx"), Some(0x0807_0605_0403_0201));
        assert_eq!(
            emu.register("rsi"),
            Some(0xa000_000f),
            "edi's low bits fill from the top"
        );
        assert_eq!(
            emu.register("r8"),
            Some(0),
            "bit 3 of 0xf1 was shifted out last"
        );
        assert_eq!(emu.register("r10"), Some(1), "3 has an even count of ones");
        assert_eq!(
            emu.register("rax"),
            Some(0x061f),
            "shld made eax 0x1f; lahf put PF and the fixed bit in ah"
        );
        assert_eq!(
            emu.register("r11"),
            Some(0),
            "cmc flipped the carry stc set"
        );
    }
}
