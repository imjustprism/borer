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

/// A 64-bit shift of a zero-extended dword load shifts it as an unsigned
/// value: left past bit 63 without a signed overflow, right logically.
#[test]
fn a_widened_dword_shifts_unsigned() {
    let left = dc64(&[
        0x8b, 0x0f, // ASM: mov ecx, [rdi]
        0x48, 0xc1, 0xe1, 0x28, // ASM: shl rcx, 40
        0x48, 0x89, 0xc8, // ASM: mov rax, rcx
        0xc3, // ASM: ret
    ]);
    let right = dc64(&[
        0x8b, 0x0f, // ASM: mov ecx, [rdi]
        0x48, 0xc1, 0xe9, 0x04, // ASM: shr rcx, 4
        0x48, 0x89, 0xc8, // ASM: mov rax, rcx
        0xc3, // ASM: ret
    ]);
    assert!(
        left.ends_with("\nreturn (uint64_t)*(uint32_t*)rdi << 40;\n"),
        "{left}"
    );
    assert!(
        right.ends_with("\nreturn (uint64_t)*(uint32_t*)rdi >> 4;\n"),
        "{right}"
    );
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
