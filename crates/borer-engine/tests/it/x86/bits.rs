//! The BMI1 and BMI2 instructions and the AVX lane extract to memory,
//! lifted and checked against the emulator.
//!
//! Each block runs under sixteen seeds of random registers, and again with
//! the count, index or source at the edges the manual defines apart: a
//! shift count at and past the width (`shlx` masks it), a `bzhi` index at
//! and past the width and in the byte above the one it reads, a zero
//! source for the lowest-bit instructions.

use super::*;

/// The counts and indexes where the BMI instructions change behavior:
/// either side of 32 and 64, a low byte past both, and a bit set above the
/// byte `bzhi` reads.
const EDGES: [u32; 9] = [0, 1, 31, 32, 33, 63, 64, 0xff, 0x105];

/// The shifts and rotates by a register.
///
/// ASM: shlx eax, edx, ecx; shrx r8d, edx, ecx; sarx r9d, edx, ecx; shlx
/// r10, rdx, rcx; shrx r11, rdx, rcx; sarx rsi, rdx, rcx; rorx edi, edx,
/// 13; rorx rbx, rdx, 45; ret.
const SHIFTS: [u8; 43] = [
    0xc4, 0xe2, 0x71, 0xf7, 0xc2, 0xc4, 0x62, 0x73, 0xf7, 0xc2, 0xc4, 0x62, 0x72, 0xf7, 0xca, 0xc4,
    0x62, 0xf1, 0xf7, 0xd2, 0xc4, 0x62, 0xf3, 0xf7, 0xda, 0xc4, 0xe2, 0xf2, 0xf7, 0xf2, 0xc4, 0xe3,
    0x7b, 0xf0, 0xfa, 0x0d, 0xc4, 0xe3, 0xfb, 0xf0, 0xda, 0x2d, 0xc3,
];

/// The BMI1 value instructions and `mulx`.
///
/// ASM: andn eax, ecx, edx; bzhi r8d, edx, ecx; bzhi r9, rdx, rcx; blsr
/// r10d, edx; blsi r11, rdx; blsmsk esi, edx; mov edi, 0x0a05; bextr edi,
/// edx, edi; mov ebx, 0x3020; bextr rbx, rdx, rbx; mulx r12, r13, rcx;
/// mulx r14d, r15d, ecx; ret.
const VALUES: [u8; 61] = [
    0xc4, 0xe2, 0x70, 0xf2, 0xc2, 0xc4, 0x62, 0x70, 0xf5, 0xc2, 0xc4, 0x62, 0xf0, 0xf5, 0xca, 0xc4,
    0xe2, 0x28, 0xf3, 0xca, 0xc4, 0xe2, 0xa0, 0xf3, 0xda, 0xc4, 0xe2, 0x48, 0xf3, 0xd2, 0xbf, 0x05,
    0x0a, 0x00, 0x00, 0xc4, 0xe2, 0x40, 0xf7, 0xfa, 0xbb, 0x20, 0x30, 0x00, 0x00, 0xc4, 0xe2, 0xe0,
    0xf7, 0xda, 0xc4, 0x62, 0x93, 0xf6, 0xe1, 0xc4, 0x62, 0x03, 0xf6, 0xf1, 0xc3,
];

/// `code` after `mov ecx, edge`.
///
/// # Arguments
///
/// * `edge` - The count or index.
/// * `code` - The block.
fn with_ecx(edge: u32, code: &[u8]) -> Vec<u8> {
    [&[0xb9][..], &edge.to_le_bytes(), code].concat() // ASM: mov ecx, edge
}

/// The register shifts and rotates agree with the emulator on random
/// counts and at every edge, the count taken modulo the width.
#[test]
fn bmi_shifts_agree_with_the_emulator() {
    agrees_with_the_emulator_64(&SHIFTS);
    for edge in EDGES {
        agrees_with_the_emulator_64(&with_ecx(edge, &SHIFTS));
    }
}

/// The BMI1 values and `mulx` agree with the emulator on random operands,
/// at every `bzhi` index edge, and with a zero source.
#[test]
fn bmi_values_agree_with_the_emulator() {
    agrees_with_the_emulator_64(&VALUES);
    for edge in EDGES {
        agrees_with_the_emulator_64(&with_ecx(edge, &VALUES));
    }
    agrees_with_the_emulator_64(&[&[0x31, 0xd2][..], &VALUES].concat()); // ASM: xor edx, edx
}

/// The flags each BMI1 instruction defines agree with the emulator.
///
/// One reader after each: ZF, CF and SF after `andn`, ZF and CF after `blsr`
/// and `bzhi`, CF after `blsi` and `blsmsk`, SF after a 64-bit `bzhi`, ZF
/// after `bextr`, each on random operands, a zero source and every index
/// edge.
#[test]
fn bmi_flags_agree_with_the_emulator() {
    let sete = [0x0f, 0x94, 0xc0]; // ASM: sete al
    let setb = [0x0f, 0x92, 0xc0]; // ASM: setb al
    let sets = [0x0f, 0x98, 0xc0]; // ASM: sets al
    let andn = [0xc4, 0xe2, 0x70, 0xf2, 0xc2]; // ASM: andn eax, ecx, edx
    let blsr = [0xc4, 0xe2, 0x78, 0xf3, 0xca]; // ASM: blsr eax, edx
    let blsi = [0xc4, 0xe2, 0xf8, 0xf3, 0xda]; // ASM: blsi rax, rdx
    let blsmsk = [0xc4, 0xe2, 0x78, 0xf3, 0xd2]; // ASM: blsmsk eax, edx
    let bzhi = [0xc4, 0xe2, 0x70, 0xf5, 0xc2]; // ASM: bzhi eax, edx, ecx
    let bzhi64 = [0xc4, 0xe2, 0xf0, 0xf5, 0xc2]; // ASM: bzhi rax, rdx, rcx
    let bextr = [
        0xb9, 0x04, 0x10, 0x00, 0x00, // ASM: mov ecx, 0x1004
        0xc4, 0xe2, 0x70, 0xf7, 0xc2, // ASM: bextr eax, edx, ecx
    ];
    let cases: [(&[u8], [u8; 3]); 12] = [
        (&andn, sete),
        (&andn, setb),
        (&andn, sets),
        (&blsr, sete),
        (&blsr, setb),
        (&blsi, setb),
        (&blsmsk, setb),
        (&bzhi, sete),
        (&bzhi, setb),
        (&bzhi64, sets),
        (&bextr, sete),
        (&bextr, setb),
    ];
    for (op, read) in cases {
        let block = [op, &read[..], &[0xc3]].concat(); // ASM: ret
        agrees_with_the_emulator_64(&block);
        agrees_with_the_emulator_64(&[&[0x31, 0xd2][..], &block].concat()); // ASM: xor edx, edx
        for edge in EDGES {
            agrees_with_the_emulator_64(&with_ecx(edge, &block));
        }
    }
}

/// `mulx` naming one register twice keeps the high half there, as the
/// emulator does.
#[test]
fn mulx_into_one_register_agrees_with_the_emulator() {
    agrees_with_the_emulator_64(&[
        0xc4, 0xc2, 0xf3, 0xf6, 0xc8, // ASM: mulx rcx, rcx, r8
        0xc3, // ASM: ret
    ]);
}

/// `bextr` agrees with the emulator at the controls the manual tells
/// apart: an empty field, a start at and past a dword's top, a field
/// running past the top, a length past the width, and a start of 255.
#[test]
fn bextr_controls_agree_with_the_emulator() {
    for control in [
        0x0000_u16, 0x0005, 0x0820, 0x2000, 0x201f, 0x2010, 0xff3c, 0x00ff, 0x40ff,
    ] {
        let [start, len] = control.to_le_bytes();
        let mov = [0xbf, start, len, 0x00, 0x00]; // ASM: mov edi, control
        let dword = [0xc4, 0xe2, 0x40, 0xf7, 0xc2, 0xc3]; // ASM: bextr eax, edx, edi; ret
        let qword = [0xc4, 0xe2, 0xc0, 0xf7, 0xc2, 0xc3]; // ASM: bextr rax, rdx, rdi; ret
        agrees_with_the_emulator_64(&[&mov[..], &dword].concat());
        agrees_with_the_emulator_64(&[&mov[..], &qword].concat());
    }
}

/// The BMI instructions agree with the emulator in 32-bit code, where
/// `mulx` reads `edx`.
#[test]
fn bmi_in_32_bit_code_agrees_with_the_emulator() {
    agrees_with_the_emulator(&[
        0xc4, 0xe2, 0x70, 0xf2, 0xc2, // ASM: andn eax, ecx, edx
        0xc4, 0xe2, 0x70, 0xf5, 0xda, // ASM: bzhi ebx, edx, ecx
        0xc4, 0xe2, 0x4b, 0xf6, 0xf9, // ASM: mulx edi, esi, ecx
        0xc4, 0xe2, 0x71, 0xf7, 0xea, // ASM: shlx ebp, edx, ecx
        0xc3, // ASM: ret
    ]);
}

/// A low lane extract to memory is the sixteen-byte store of the `xmm`
/// register the machine writes.
#[test]
fn a_low_lane_extract_to_memory_agrees_with_the_emulator() {
    agrees_with_the_emulator_64(&[
        0xc4, 0xe3, 0x7d, 0x19, 0x51, 0x10, 0x00, // ASM: vextractf128 [rcx + 0x10], ymm2, 0
        0xc3, // ASM: ret
    ]);
}

/// The BMI instructions read as the C they compute, not as assembly: a
/// shift by the count modulo 32, a complement and, and the bits below an
/// index (the source whole at or past 32).
#[test]
fn bmi_instructions_read_as_c() {
    let text = dc64(&[
        0xc4, 0xe2, 0x71, 0xf7, 0xc2, // ASM: shlx eax, edx, ecx
        0xc4, 0xc2, 0x78, 0xf2, 0xc0, // ASM: andn eax, eax, r8d
        0xc4, 0xe2, 0x30, 0xf5, 0xc0, // ASM: bzhi eax, eax, r9d
        0xc3, // ASM: ret
    ]);
    assert!(
        text.ends_with(
            "return (a4 < 32 ? ~(a2 << (a1 & 0x1f)) & a3 & (((uint64_t)1 << a4) - 1) : ~(a2 << \
             (a1 & 0x1f)) & a3);\n"
        ),
        "{text}"
    );
}

/// A low lane extract to memory reads as the sixteen-byte store of the
/// `xmm` register, and an upper lane extract, whose value the lifter does
/// not track, stays assembly.
#[test]
fn a_lane_extract_to_memory_reads_as_a_store_or_asm() {
    let low = dc64(&[
        0xc4, 0xe3, 0x7d, 0x39, 0x01, 0x00, // ASM: vextracti128 xmmword ptr [rcx], ymm0, 0
        0xc3, // ASM: ret
    ]);
    let high = dc64(&[
        0xc4, 0xe3, 0x7d, 0x39, 0x01, 0x01, // ASM: vextracti128 xmmword ptr [rcx], ymm0, 1
        0xc3, // ASM: ret
    ]);
    assert!(low.ends_with("\n*(uint128_t*)a1 = xmm0;\n"), "{low}");
    assert!(
        high.ends_with("\n/* asm: vextracti128 [rcx],ymm0,1 */\n"),
        "{high}"
    );
}

/// An EVEX opmask stays assembly: a merge-masked `vaddss` read as the
/// unmasked sum would claim a lane the mask may keep.
#[test]
fn an_evex_opmask_stays_asm() {
    let text = dc64(&[
        0x62, 0xf1, 0x76, 0x09, 0x58, 0xc2, // ASM: vaddss xmm0 {k1}, xmm1, xmm2
        0xc3, // ASM: ret
    ]);
    assert!(
        text.ends_with("\n/* asm: vaddss xmm0{k1},xmm1,xmm2 */\nreturn xmm0;\n"),
        "{text}"
    );
}

/// `pdep`, `pext` and `crc32` at every width agree with the emulator as
/// the helper calls they lift to, on random operands, a zero mask and an
/// all-ones mask.
///
/// ASM: pdep eax, ecx, edx; pext r8d, ecx, edx; pdep r9, rcx, rdx; pext
/// r10, rcx, rdx; crc32 r11d, cl; crc32 esi, dx; crc32 edi, ecx; crc32
/// rbx, rdx; ret.
#[test]
fn pdep_pext_and_crc32_agree_with_the_emulator() {
    let code = [
        0xc4, 0xe2, 0x73, 0xf5, 0xc2, 0xc4, 0x62, 0x72, 0xf5, 0xc2, 0xc4, 0x62, 0xf3, 0xf5, 0xca,
        0xc4, 0x62, 0xf2, 0xf5, 0xd2, 0xf2, 0x44, 0x0f, 0x38, 0xf0, 0xd9, 0x66, 0xf2, 0x0f, 0x38,
        0xf1, 0xf2, 0xf2, 0x0f, 0x38, 0xf1, 0xf9, 0xf2, 0x48, 0x0f, 0x38, 0xf1, 0xda, 0xc3,
    ];
    agrees_with_the_emulator_64(&code);
    agrees_with_the_emulator_64(&[&[0x31, 0xd2][..], &code].concat()); // ASM: xor edx, edx
    let ones = [0x48, 0xc7, 0xc2, 0xff, 0xff, 0xff, 0xff]; // ASM: mov rdx, -1
    agrees_with_the_emulator_64(&[&ones[..], &code].concat());
}

/// `crc32`, `pdep` and `pext` read as the helper calls they are, not as
/// assembly, and a 32-bit result read as 64 bits needs no mask.
#[test]
fn crc32_pdep_and_pext_read_as_helper_calls() {
    let text = dc64(&[
        0xf2, 0x0f, 0x38, 0xf0, 0xc1, // ASM: crc32 eax, cl
        0xc4, 0xe2, 0xfb, 0xf5, 0xc2, // ASM: pdep rax, rax, rdx
        0xc3, // ASM: ret
    ]);
    let pext = dc64(&[
        0xc4, 0xe2, 0x72, 0xf5, 0xc2, // ASM: pext eax, ecx, edx
        0xc4, 0xc2, 0xfb, 0xf5, 0xc0, // ASM: pdep rax, rax, r8
        0xc3, // ASM: ret
    ]);
    assert!(
        pext.ends_with("\nreturn pdep64(pext32(a1, a2), a3);\n"),
        "{pext}"
    );
    assert!(
        text.ends_with("\nreturn pdep64(crc32c8(rax, a1), a2);\n"),
        "{text}"
    );
    assert!(text.contains("static inline uint32_t crc32c8(uint64_t a, uint64_t b) {"));
}

/// `crc32` from memory at every width and into a 64-bit register from a
/// byte agrees with the emulator, the remainder zero-extended.
#[test]
fn crc32_forms_agree_with_the_emulator() {
    let forms: [&[u8]; 5] = [
        &[0xf2, 0x48, 0x0f, 0x38, 0xf0, 0xc1, 0xc3], // ASM: crc32 rax, cl; ret
        &[0xf2, 0x0f, 0x38, 0xf0, 0x01, 0xc3],       // ASM: crc32 eax, byte [rcx]; ret
        &[0x66, 0xf2, 0x0f, 0x38, 0xf1, 0x01, 0xc3], // ASM: crc32 eax, word [rcx]; ret
        &[0xf2, 0x0f, 0x38, 0xf1, 0x01, 0xc3],       // ASM: crc32 eax, dword [rcx]; ret
        &[0xf2, 0x48, 0x0f, 0x38, 0xf1, 0x01, 0xc3], // ASM: crc32 rax, qword [rcx]; ret
    ];
    for code in forms {
        agrees_with_the_emulator_64(code);
    }
}

/// `pdep`, `pext` and `crc32` agree with the emulator in 32-bit code.
#[test]
fn pdep_pext_and_crc32_in_32_bit_code_agree_with_the_emulator() {
    agrees_with_the_emulator(&[
        0xc4, 0xe2, 0x73, 0xf5, 0xda, // ASM: pdep ebx, ecx, edx
        0xc4, 0xe2, 0x72, 0xf5, 0xf2, // ASM: pext esi, ecx, edx
        0xf2, 0x0f, 0x38, 0xf0, 0xc1, // ASM: crc32 eax, cl
        0xc3, // ASM: ret
    ]);
}

/// A 64-bit BMI operation on a zero-extended dword load reads it as 64
/// bits: the complement of `andn` and the decrement of `blsmsk` act on
/// all of them, so a zero dword gives all ones, not `0xffffffff`.
#[test]
fn a_64_bit_bmi_operation_widens_a_dword_load() {
    let andn = dc64(&[
        0x8b, 0x0f, // ASM: mov ecx, [rdi]
        0xc4, 0xe2, 0xf0, 0xf2, 0xc2, // ASM: andn rax, rcx, rdx
        0xc3, // ASM: ret
    ]);
    let blsmsk = dc64(&[
        0x8b, 0x0f, // ASM: mov ecx, [rdi]
        0xc4, 0xe2, 0xf8, 0xf3, 0xd1, // ASM: blsmsk rax, rcx
        0xc3, // ASM: ret
    ]);
    assert!(
        andn.ends_with("\nreturn ~(uint64_t)*(uint32_t*)rdi & a2;\n"),
        "{andn}"
    );
    assert!(
        blsmsk.ends_with("\nreturn (uint64_t)*(uint32_t*)rdi ^ ((uint64_t)*(uint32_t*)rdi - 1);\n"),
        "{blsmsk}"
    );
}

/// A 64-bit `bzhi` by a register prints its mask from a 64-bit one, the
/// shift guarded below 64 and the index a byte.
#[test]
fn a_64_bit_bzhi_shifts_a_64_bit_one() {
    let text = dc64(&[
        0xc4, 0xe2, 0xe8, 0xf5, 0xc1, // ASM: bzhi rax, rcx, rdx
        0xc3, // ASM: ret
    ]);
    assert!(
        text.ends_with("\nreturn (a2 < 64 ? a1 & (((uint64_t)1 << a2) - 1) : a1);\n"),
        "{text}"
    );
    assert!(text.contains("(uint64_t a1, uint8_t a2)"), "{text}");
}

/// A reader of CF and ZF together after `bzhi` never gets a condition the
/// machine disagrees with, at every index edge: CF is set from 64 on, so
/// `setbe` must read 1 there.
#[test]
fn bzhi_then_setbe_never_disagrees_with_the_emulator() {
    let block = [
        0xc4, 0xe2, 0xf0, 0xf5, 0xc2, // ASM: bzhi rax, rdx, rcx
        0x0f, 0x96, 0xc0, // ASM: setbe al
        0xc3, // ASM: ret
    ];
    for edge in EDGES {
        never_disagrees_with_the_emulator(&raw::image(Arch::X86_64, &with_ecx(edge, &block), &[]));
    }
}

/// A 64-bit `mulx` of two zero-extended dword loads multiplies them as 64
/// unsigned bits.
///
/// 65536 times 65536 is `0x1_0000_0000` and not 0, and `0xffffffff`
/// squared wraps as the machine's product does, where an `int64_t` product
/// would overflow.
#[test]
fn a_64_bit_mulx_widens_dword_loads() {
    let text = dc64(&[
        0x8b, 0x17, // ASM: mov edx, dword ptr [rdi]
        0x8b, 0x0e, // ASM: mov ecx, dword ptr [rsi]
        0xc4, 0x62, 0xfb, 0xf6, 0xc1, // ASM: mulx r8, rax, rcx
        0xc3, // ASM: ret
    ]);
    assert!(
        text.ends_with("\nreturn (uint64_t)*(uint32_t*)rdi * (uint64_t)*(uint32_t*)rsi;\n"),
        "{text}"
    );
}

/// A 64-bit left shift of a zero-extended dword load shifts it as an
/// unsigned value, past bit 63 without a signed overflow.
#[test]
fn a_widened_dword_shifts_left_unsigned() {
    let text = dc64(&[
        0x8b, 0x0f, // ASM: mov ecx, [rdi]
        0x48, 0xc1, 0xe1, 0x28, // ASM: shl rcx, 40
        0x48, 0x89, 0xc8, // ASM: mov rax, rcx
        0xc3, // ASM: ret
    ]);
    assert!(
        text.ends_with("\nreturn (uint64_t)*(uint32_t*)rdi << 40;\n"),
        "{text}"
    );
}

/// A float truncated to an integer is the signed conversion the machine
/// makes, whatever holds the float: a parameter in the first or second
/// register, at either width, or rounded first.
#[test]
fn a_float_parameter_converts_to_a_signed_integer() {
    let cases: [(&[u8], &str); 4] = [
        (&[0xf3, 0x0f, 0x2c, 0xc0], "(int32_t)a1"), // ASM: cvttss2si eax, xmm0
        (&[0xf2, 0x48, 0x0f, 0x2c, 0xc0], "(int64_t)a1"), // ASM: cvttsd2si rax, xmm0
        (&[0xf2, 0x0f, 0x2c, 0xc1], "(int32_t)a2"), // ASM: cvttsd2si eax, xmm1
        (&[0xf3, 0x0f, 0x2d, 0xc0], "(int32_t)rint(a1)"), // ASM: cvtss2si eax, xmm0
    ];
    for (code, want) in cases {
        let text = dc64(&[code, &[0xc3]].concat()); // ASM: ret
        assert!(text.ends_with(&format!("\nreturn {want};\n")), "{text}");
    }
}

/// A compare of a float truncated to an integer keeps the machine's
/// signedness: `setb` compares the conversion unsigned, `setl` signed.
#[test]
fn a_float_conversion_compares_with_the_machines_signedness() {
    let compare = |setcc: u8| {
        dc64(&[
            0xf3, 0x0f, 0x2c, 0xc0, // ASM: cvttss2si eax, xmm0
            0x83, 0xf8, 0x05, // ASM: cmp eax, 5
            0x0f, setcc, 0xc0, // ASM: setb al / setl al
            0xc3, // ASM: ret
        ])
    };
    let below = compare(0x92);
    let less = compare(0x9c);
    assert!(
        below.ends_with("\nreturn (uint32_t)(int32_t)a1 < 5;\n"),
        "{below}"
    );
    assert!(less.ends_with("\nreturn (int32_t)a1 < 5;\n"), "{less}");
    let wide = dc64(&[
        0xf2, 0x48, 0x0f, 0x2c, 0xc0, // ASM: cvttsd2si rax, xmm0
        0x48, 0x83, 0xf8, 0x05, // ASM: cmp rax, 5
        0x0f, 0x92, 0xc0, // ASM: setb al
        0xc3, // ASM: ret
    ]);
    assert!(
        wide.ends_with("\nreturn (uint64_t)(int64_t)a1 < 5;\n"),
        "{wide}"
    );
}

/// An operator whose C result depends on the sign reads a float truncated
/// to an integer as the machine's unsigned bits.
///
/// `shr` and `div` are unsigned, and `bswap` of an `int32_t` is an
/// `int32_t` a later `>>` would shift in sign bits. A 64-bit difference
/// of the zero-extended conversion is computed at 64 bits, where C's
/// `unsigned int` one would wrap at 2^32. The parameter stays the float
/// the cast converts, not its bits.
#[test]
fn an_operator_reads_a_float_conversion_unsigned() {
    let cases: [(&[u8], &str); 4] = [
        (
            &[
                0xf2, 0x48, 0x0f, 0x2c, 0xc0, // ASM: cvttsd2si rax, xmm0
                0x48, 0xc1, 0xe8, 0x03, // ASM: shr rax, 3
            ],
            "(uint64_t)(int64_t)a1 >> 3",
        ),
        (
            &[
                0xf3, 0x0f, 0x2c, 0xc0, // ASM: cvttss2si eax, xmm0
                0x0f, 0xc8, // ASM: bswap eax
                0xc1, 0xe8, 0x03, // ASM: shr eax, 3
            ],
            "bswap((uint32_t)(int32_t)a1) >> 3",
        ),
        (
            &[
                0xf3, 0x0f, 0x2c, 0xc8, // ASM: cvttss2si ecx, xmm0
                0x48, 0x83, 0xe9, 0x05, // ASM: sub rcx, 5
                0x48, 0x89, 0xc8, // ASM: mov rax, rcx
            ],
            "(uint64_t)((int32_t)a1 & 0xffffffff) - 5",
        ),
        (
            &[
                0xf3, 0x0f, 0x2c, 0xc0, // ASM: cvttss2si eax, xmm0
                0x31, 0xd2, // ASM: xor edx, edx
                0xb9, 0x07, 0x00, 0x00, 0x00, // ASM: mov ecx, 7
                0xf7, 0xf1, // ASM: div ecx
            ],
            "(uint64_t)((int32_t)a1 & 0xffffffff) / 7",
        ),
    ];
    for (code, want) in cases {
        let text = dc64(&[code, &[0xc3]].concat()); // ASM: ret
        assert!(text.ends_with(&format!("\nreturn {want};\n")), "{text}");
    }
}

/// A sum of two zero-extended dword loads shifts right and divides as the
/// unsigned 64-bit value the machine computes.
#[test]
fn a_widened_dword_sum_shifts_and_divides_unsigned() {
    let sum: &[u8] = &[
        0x8b, 0x07, // ASM: mov eax, [rdi]
        0x8b, 0x0e, // ASM: mov ecx, [rsi]
        0x48, 0x01, 0xc8, // ASM: add rax, rcx
    ];
    let cases: [(&[u8], &str); 2] = [
        (
            &[0x48, 0xd1, 0xe8], // ASM: shr rax, 1
            "((uint64_t)*(uint32_t*)rdi + (uint64_t)*(uint32_t*)rsi) >> 1",
        ),
        (
            &[
                0xb9, 0x03, 0x00, 0x00, 0x00, // ASM: mov ecx, 3
                0x31, 0xd2, // ASM: xor edx, edx
                0x48, 0xf7, 0xf1, // ASM: div rcx
            ],
            "((uint64_t)*(uint32_t*)rdi + (uint64_t)*(uint32_t*)rsi) / 3",
        ),
    ];
    for (tail, want) in cases {
        let text = dc64(&[sum, tail, &[0xc3]].concat()); // ASM: ret
        assert!(text.ends_with(&format!("\nreturn {want};\n")), "{text}");
    }
}

/// `cvtsi2sd` of a constant past `INT_MAX`, which C reads unsigned in hex,
/// casts it to the signed type first, and the check agrees with the
/// machine.
#[test]
fn a_signed_conversion_of_a_constant_agrees() {
    let code = [
        0x48, 0xb8, 0, 0, 0, 0, 0xfe, 0xff, 0xff, 0xff, // ASM: mov rax, 0xfffffffe00000000
        0xf2, 0x48, 0x0f, 0x2a, 0xc0, // ASM: cvtsi2sd xmm0, rax
        0xc3, // ASM: ret
    ];
    let text = dc64(&code);
    assert!(
        text.ends_with("\nreturn (double)(int64_t)0xfffffffe00000000;\n"),
        "{text}"
    );
    agrees_with_the_emulator_64(&code);
}

/// On x86-32 `cvtsi2sd` of a negative dword constant converts it signed.
#[test]
fn a_signed_conversion_of_a_dword_constant_agrees() {
    let code = [
        0xb8, 0x60, 0x79, 0xfe, 0xff, // ASM: mov eax, 0xfffe7960
        0xf2, 0x0f, 0x2a, 0xc0, // ASM: cvtsi2sd xmm0, eax
        0x8b, 0x4c, 0x24, 0x04, // ASM: mov ecx, [esp+4]
        0xf2, 0x0f, 0x11, 0x01, // ASM: movsd [ecx], xmm0
        0xc3, // ASM: ret
    ];
    let text = dc(&code);
    assert!(
        text.contains("*(double*)a1 = (double)(int64_t)0xfffffffffffe7960;"),
        "{text}"
    );
    agrees_with_the_emulator(&code);
}

/// A 64-bit difference of a zero-extended dword load is a 64-bit one: C's
/// `unsigned int` difference would wrap at 2^32.
#[test]
fn a_stored_difference_of_a_dword_load_widens_it() {
    let code = [
        0x8b, 0x07, // ASM: mov eax, [rdi]
        0x48, 0x8d, 0x40, 0xfb, // ASM: lea rax, [rax-5]
        0x48, 0x89, 0x06, // ASM: mov [rsi], rax
        0xc3, // ASM: ret
    ];
    let text = dc64(&code);
    assert!(
        text.contains("*(uint64_t*)rsi = (uint64_t)*(uint32_t*)rdi - 5;"),
        "{text}"
    );
    agrees_with_the_emulator_64(&code);
}

/// A truncated float put in a vector lane zero-extends from its 64 bits
/// through `uint64_t`, as every other cast operand does.
#[test]
fn a_truncated_float_in_a_lane_zero_extends() {
    let code = [
        0xf2, 0x48, 0x0f, 0x2c, 0xc0, // ASM: cvttsd2si rax, xmm0
        0x66, 0x48, 0x0f, 0x6e, 0xc8, // ASM: movq xmm1, rax
        0x66, 0x0f, 0xd4, 0xca, // ASM: paddq xmm1, xmm2
        0xf3, 0x0f, 0x7f, 0x0f, // ASM: movdqu [rdi], xmm1
        0xc3, // ASM: ret
    ];
    let text = dc64(&code);
    assert!(
        text.contains("(uint128_t)(uint64_t)(int64_t)a1 +"),
        "{text}"
    );
    agrees_with_the_emulator_64(&code);
}

/// A 64-bit sum or difference of two zero-extended dword loads is an
/// unsigned one, so a difference wraps as the machine's does.
#[test]
fn a_widened_dword_sum_and_difference_are_unsigned() {
    let sum = dc64(&[
        0x8b, 0x0f, // ASM: mov ecx, [rdi]
        0x8b, 0x16, // ASM: mov edx, [rsi]
        0x48, 0x01, 0xd1, // ASM: add rcx, rdx
        0x48, 0x89, 0xc8, // ASM: mov rax, rcx
        0xc3, // ASM: ret
    ]);
    let difference = dc64(&[
        0x8b, 0x0f, // ASM: mov ecx, [rdi]
        0x8b, 0x16, // ASM: mov edx, [rsi]
        0x48, 0x29, 0xd1, // ASM: sub rcx, rdx
        0x48, 0x89, 0xc8, // ASM: mov rax, rcx
        0xc3, // ASM: ret
    ]);
    assert!(
        sum.ends_with("\nreturn (uint64_t)*(uint32_t*)rdi + (uint64_t)*(uint32_t*)rsi;\n"),
        "{sum}"
    );
    assert!(
        difference.ends_with("\nreturn (uint64_t)*(uint32_t*)rdi - (uint64_t)*(uint32_t*)rsi;\n"),
        "{difference}"
    );
}

/// A compare of a widened dword difference keeps the machine's
/// signedness: `jb` compares it unsigned as it stands, `jl` casts it to
/// `int64_t`.
#[test]
fn a_widened_difference_compares_with_the_machines_signedness() {
    let compare = |setcc: u8| {
        dc64(&[
            0x8b, 0x0f, // ASM: mov ecx, [rdi]
            0x8b, 0x16, // ASM: mov edx, [rsi]
            0x48, 0x29, 0xd1, // ASM: sub rcx, rdx
            0x48, 0x83, 0xf9, 0x05, // ASM: cmp rcx, 5
            0x0f, setcc, 0xc0, // ASM: setb al / setl al
            0xc3, // ASM: ret
        ])
    };
    let below = compare(0x92);
    let less = compare(0x9c);
    assert!(
        below.ends_with("\nreturn (uint64_t)*(uint32_t*)rdi - (uint64_t)*(uint32_t*)rsi < 5;\n"),
        "{below}"
    );
    assert!(
        less.ends_with(
            "\nreturn (int64_t)((uint64_t)*(uint32_t*)rdi - (uint64_t)*(uint32_t*)rsi) < 5;\n"
        ),
        "{less}"
    );
}

/// `cvtsi2sd` of a 64-bit register converts all 64 bits: a dword
/// constant past `INT_MAX` there is positive, and its text casts it to
/// `int64_t`, not to the `int32_t` it would be negative in.
#[test]
fn a_qword_conversion_of_a_dword_constant_is_positive() {
    let code = [
        0xb8, 0x00, 0x00, 0x00, 0x80, // ASM: mov eax, 0x80000000
        0xf2, 0x48, 0x0f, 0x2a, 0xc0, // ASM: cvtsi2sd xmm0, rax
        0xc3, // ASM: ret
    ];
    let text = dc64(&code);
    assert!(
        text.contains("return (double)(int64_t)0x80000000;"),
        "{text}"
    );
    agrees_with_the_emulator_64(&code);
}

/// `fild qword` converts the 64-bit integer it loads as a signed one.
#[test]
fn a_qword_integer_load_converts_signed() {
    let code = [
        0xdf, 0x29, // ASM: fild qword [rcx]
        0xdd, 0x1a, // ASM: fstp qword [rdx]
        0xc3, // ASM: ret
    ];
    let text = dc64(&code);
    assert!(
        text.contains("*(double*)a2 = (double)(int64_t)*(uint64_t*)a1;"),
        "{text}"
    );
    agrees_with_the_emulator_64(&code);
}

/// A float parameter moved into a general register is its bits under a
/// shift, and its truncation is the number converted.
///
/// `movd eax, xmm0; sar eax, 23` shifts the encoding; `cvttss2si eax,
/// xmm0; sar eax, 3` shifts the integer the float truncates to. A
/// `double` passed on the stack and loaded as an integer is its bits too.
#[test]
fn a_float_parameter_shifts_its_bits_unless_converted() {
    let bits = dc64(&[
        0x66, 0x0f, 0x7e, 0xc0, // ASM: movd eax, xmm0
        0xc1, 0xf8, 0x17, // ASM: sar eax, 23
        0xc3, // ASM: ret
    ]);
    assert!(bits.contains("(int32_t)*(uint32_t*)&a1 >> 23;"), "{bits}");
    let number = dc64(&[
        0xf3, 0x0f, 0x2c, 0xc0, // ASM: cvttss2si eax, xmm0
        0xc1, 0xf8, 0x03, // ASM: sar eax, 3
        0xc3, // ASM: ret
    ]);
    assert!(number.contains("(int32_t)a1 >> 3;"), "{number}");
    assert!(!number.contains("&a1"), "{number}");
    let stacked = dc64(&[
        0xf2, 0x0f, 0x10, 0x44, 0x24, 0x28, // ASM: movsd xmm0, [rsp+0x28]
        0x48, 0x8b, 0x44, 0x24, 0x28, // ASM: mov rax, [rsp+0x28]
        0x48, 0xc1, 0xe8, 0x20, // ASM: shr rax, 32
        0xc3, // ASM: ret
    ]);
    assert!(
        stacked.contains("return *(uint64_t*)&a5 >> 32;"),
        "{stacked}"
    );
}

/// A shift of a promoted word into bit 31 stored as a dword computes in
/// `unsigned int`: C's `int` shift there is undefined.
#[test]
fn a_narrow_shift_into_the_sign_bit_is_unsigned() {
    let code = [
        0x0f, 0xb7, 0x07, // ASM: movzx eax, word [rdi]
        0xc1, 0xe0, 0x10, // ASM: shl eax, 16
        0x89, 0x06, // ASM: mov [rsi], eax
        0xc3, // ASM: ret
    ];
    let text = dc64(&code);
    assert!(
        text.contains("*(uint32_t*)rsi = (uint32_t)*(uint16_t*)rdi << 16;"),
        "{text}"
    );
    agrees_with_the_emulator_64(&code);
}

/// A 32-bit sum returned from a 64-bit function zero-extends, so its text
/// is the `unsigned int` sum, while the other path's 64-bit sum stays
/// 64 bits.
#[test]
fn a_returned_dword_sum_wraps_at_32_bits() {
    let text = dc64(&[
        0x85, 0xd2, // ASM: test edx, edx
        0x74, 0x05, // ASM: je +5
        0x8b, 0x07, // ASM: mov eax, [rdi]
        0x03, 0x06, // ASM: add eax, [rsi]
        0xc3, // ASM: ret
        0x48, 0x8b, 0x07, // ASM: mov rax, [rdi]
        0x48, 0x03, 0x06, // ASM: add rax, [rsi]
        0xc3, // ASM: ret
    ]);
    assert!(
        text.contains("return *(uint32_t*)rdi + *(uint32_t*)rsi;"),
        "{text}"
    );
    assert!(
        text.contains("return *(uint64_t*)rdi + *(uint64_t*)rsi;"),
        "{text}"
    );
}

/// A float parameter moved whole into a general register reads its
/// width: `movq` reads a `double`'s 64 bits, which the header declares,
/// and a `movd` single shifted past 32 bits widens before the shift.
#[test]
fn a_float_parameter_moved_to_a_general_register_reads_its_width() {
    let double = dc64(&[
        0x66, 0x48, 0x0f, 0x7e, 0xc0, // ASM: movq rax, xmm0
        0x48, 0xc1, 0xe8, 0x3f, // ASM: shr rax, 63
        0xc3, // ASM: ret
    ]);
    assert!(
        double.contains("// signature: uint64_t sub_401000(double a1)\n"),
        "{double}"
    );
    assert!(double.contains("return *(uint64_t*)&a1 >> 63;"), "{double}");
    let single = dc64(&[
        0x66, 0x0f, 0x7e, 0xc0, // ASM: movd eax, xmm0
        0x48, 0xc1, 0xe0, 0x20, // ASM: shl rax, 32
        0xc3, // ASM: ret
    ]);
    assert!(
        single.contains("// signature: uint64_t sub_401000(float a1)\n"),
        "{single}"
    );
    assert!(
        single.contains("return (uint64_t)*(uint32_t*)&a1 << 32;"),
        "{single}"
    );
}
