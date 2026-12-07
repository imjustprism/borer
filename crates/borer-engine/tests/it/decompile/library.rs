//! Functions named after a library function: when the type library's
//! prototype is what the function is, and when the program or the code
//! says otherwise.

use super::*;
use borer_engine::dwarf::Subprogram;
use borer_engine::program::{Arch, BinaryFormat, Program, Symbol, SymbolKind};

/// Builds the image of `code` at 0x401000 for `arch` in `format`, a
/// read-only page at 0x402000, and a symbol of `kind` for each name.
///
/// # Arguments
///
/// * `arch` - The instruction set.
/// * `format` - The container the image claims.
/// * `code` - The bytes of `.text`.
/// * `symbols` - `(name, address, kind)` of each symbol.
fn image(
    arch: Arch,
    format: BinaryFormat,
    code: &[u8],
    symbols: &[(&str, u64, SymbolKind)],
) -> Program {
    let mut p = crate::raw::image(arch, code, &[]);
    p.format = format;
    p.symbols = symbols
        .iter()
        .map(|&(name, addr, kind)| Symbol {
            name: name.to_owned(),
            addr,
            kind,
        })
        .collect();
    p
}

/// Decompiles the function at `at`, named `name` by the agent when given.
///
/// # Arguments
///
/// * `p` - The image.
/// * `at` - The function's entry.
/// * `name` - The agent's name for it, if any.
fn render(p: &Program, at: u64, name: Option<&str>) -> String {
    let a = Analysis::compute(p);
    let mut o = Overlay::default();
    if let Some(n) = name {
        o.names.insert(at, n.to_owned());
    }
    decompile(p, &a, &o, at).unwrap_or_default()
}

/// Little-endian bytes of arm64 instruction words.
fn words(code: &[u32]) -> Vec<u8> {
    code.iter().flat_map(|w| w.to_le_bytes()).collect()
}

/// The entry of every image.
const T: u64 = 0x40_1000;

use SymbolKind::Local;

/// `mov eax, edi; mov [rip+0xff8], eax; ret`: stores and returns its
/// first System V argument.
const CLOSE_SYSV: [u8; 9] = [
    0x8b, 0xc7, // ASM: mov eax, edi
    0x89, 0x05, 0xf8, 0x0f, 0x00, 0x00, // ASM: mov [rip+0xff8], eax
    0xc3, // ASM: ret
];

/// `mov eax, [esp+4]; ret`: returns its one stack argument.
const FIRST_WORD: [u8; 5] = [
    0x8b, 0x44, 0x24, 0x04, // ASM: mov eax, [esp+4]
    0xc3, // ASM: ret
];

/// An Itanium-mangled name spells no C function: `_Z5closei` is a C++
/// `close(int)`, so it takes no `int close(int)` row, which the C name
/// `close` over the same code does.
#[test]
fn an_itanium_name_matches_no_c_row() {
    let elf = |name| {
        image(
            Arch::X86_64,
            BinaryFormat::Elf,
            &CLOSE_SYSV,
            &[(name, T, Local)],
        )
    };
    let text = render(&elf("_Z5closei"), T, None);
    assert!(
        text.contains("// signature: uint32_t close(uint32_t a1)\n"),
        "{text}"
    );
    let c = render(&elf("close"), T, None);
    assert!(c.contains("// signature: int close(int a1)\n"), "{c}");
}

/// An MSVC-decorated name spells no C function: `?close@@YAXH@Z` is a
/// C++ `void close(int)`.
#[test]
fn an_msvc_name_matches_no_c_row() {
    let code = [
        0x8b, 0xc1, // ASM: mov eax, ecx
        0x89, 0x05, 0xf8, 0x0f, 0x00, 0x00, // ASM: mov [rip+0xff8], eax
        0xc3, // ASM: ret
    ];
    let pe = image(
        Arch::X86_64,
        BinaryFormat::Pe,
        &code,
        &[("?close@@YAXH@Z", T, Local)],
    );
    let text = render(&pe, T, None);
    assert!(
        text.contains("// signature: uint32_t close(uint32_t a1)\n"),
        "{text}"
    );
}

/// A mangled 32-bit name spells no C function either, nor its arity:
/// `_Z3logPKc` is a C++ `log(const char *)`, one word, not a two-word
/// `double log(double)`.
#[test]
fn a_mangled_32_bit_name_matches_no_c_row() {
    let elf = |name| {
        image(
            Arch::X86,
            BinaryFormat::Elf,
            &FIRST_WORD,
            &[(name, T, Local)],
        )
    };
    let mangled = render(&elf("_Z5closei"), T, None);
    assert!(
        mangled.contains("// signature: uint32_t close(uint32_t a1)\n"),
        "{mangled}"
    );
    let c = render(&elf("close"), T, None);
    assert!(c.contains("// signature: int close(int a1)\n"), "{c}");
    let code = [
        0xff, 0x74, 0x24, 0x04, // ASM: push dword [esp+4]
        0xe8, 0x07, 0x00, 0x00, 0x00, // ASM: call 0x401010
        0x83, 0xc4, 0x04, // ASM: add esp, 4
        0xc3, // ASM: ret
        0x90, 0x90, 0x90, // ASM: nop
        0xc3, // ASM: ret
    ];
    let symbols = [("_Z3logPKc", T, Local), ("puts", T + 0x10, Local)];
    let log = render(
        &image(Arch::X86, BinaryFormat::Elf, &code, &symbols),
        T,
        None,
    );
    assert!(
        log.contains("// signature: uint32_t log(char *a1)\n"),
        "{log}"
    );
}

/// A 32-bit PE symbol `_name@N` is the `__stdcall` C function `name`
/// popping `N` bytes: `_Sleep@4` is `void Sleep(DWORD)`, and `_Sleep@8`,
/// whose eight bytes are not the one word `Sleep` takes, is not.
#[test]
fn a_stdcall_decoration_names_its_c_function_and_its_bytes() {
    let code = [
        0x8b, 0x44, 0x24, 0x04, // ASM: mov eax, [esp+4]
        0xa3, 0x00, 0x20, 0x40, 0x00, // ASM: mov [0x402000], eax
        0xc2, 0x04, 0x00, // ASM: ret 4
    ];
    let pe = |name| image(Arch::X86, BinaryFormat::Pe, &code, &[(name, T, Local)]);
    let four = render(&pe("_Sleep@4"), T, None);
    assert!(
        four.contains("// signature: void _Sleep_4(DWORD a1)\n"),
        "{four}"
    );
    assert!(!four.contains("return"), "{four}");
    let eight = render(&pe("_Sleep@8"), T, None);
    assert!(
        eight.contains("// signature: uint32_t _Sleep_8(uint32_t a1)\n"),
        "{eight}"
    );
}

/// A 32-bit PE symbol `_name` is the `__cdecl` C function `name`, while
/// an export is spelled as it is: `_strlen` is `strlen` as a symbol of
/// the program's own table, and no library function as an export.
#[test]
fn a_cdecl_decoration_names_its_c_function() {
    let pe = |kind| {
        image(
            Arch::X86,
            BinaryFormat::Pe,
            &FIRST_WORD,
            &[("_strlen", T, kind)],
        )
    };
    let local = render(&pe(Local), T, None);
    assert!(
        local.contains("// signature: size_t _strlen(const char *a1)\n"),
        "{local}"
    );
    let export = render(&pe(SymbolKind::Export), T, None);
    assert!(
        export.contains("// signature: uint32_t _strlen(uint32_t a1)\n"),
        "{export}"
    );
}

/// A function the debug information records is no library function's
/// copy, though the record says only `void clock(void)`: no result type
/// and no parameters.
#[test]
fn a_debug_entry_rules_out_the_library() {
    let code = [
        0x8b, 0x05, 0xfa, 0x0f, 0x00, 0x00, // ASM: mov eax, [rip+0xffa]
        0x83, 0xc0, 0x04, // ASM: add eax, 4
        0x89, 0x05, 0xf1, 0x0f, 0x00, 0x00, // ASM: mov [rip+0xff1], eax
        0xc3, // ASM: ret
    ];
    let mut p = image(
        Arch::X86_64,
        BinaryFormat::Elf,
        &code,
        &[("clock", T, Local)],
    );
    let library = render(&p, T, None);
    assert!(
        library.contains("// signature: clock_t clock()\n"),
        "{library}"
    );
    p.debug_functions.push(Subprogram {
        low_pc: T,
        name: "clock".to_owned(),
        parameters: Vec::new(),
        return_type: None,
        locals: std::collections::BTreeMap::new(),
    });
    let debug = render(&p, T, None);
    assert!(
        debug.contains("// signature: uint32_t clock()\n"),
        "{debug}"
    );
}

/// Microsoft x64 passes `log`'s `double` in `xmm0`; code reading `rcx`
/// is no `log`.
#[test]
fn a_win64_integer_read_refuses_a_float_parameter() {
    let code = [
        0x48, 0x8d, 0x41, 0x01, // ASM: lea rax, [rcx+1]
        0xc3, // ASM: ret
    ];
    let text = render(
        &image(Arch::X86_64, BinaryFormat::Pe, &code, &[]),
        T,
        Some("log"),
    );
    assert!(
        text.contains("// signature: uint64_t log(uint64_t a1)\n"),
        "{text}"
    );
    assert!(text.contains("\nreturn a1 + 1;"), "{text}");
}

/// System V passes `log`'s `double` in `xmm0`; code reading `rdi` is
/// no `log`.
#[test]
fn a_sysv_integer_read_refuses_a_float_parameter() {
    let code = [
        0x48, 0x8d, 0x47, 0x01, // ASM: lea rax, [rdi+1]
        0xc3, // ASM: ret
    ];
    let text = render(
        &image(Arch::X86_64, BinaryFormat::Elf, &code, &[]),
        T,
        Some("log"),
    );
    assert!(
        text.contains("// signature: uint64_t log(uint64_t a1)\n"),
        "{text}"
    );
    assert!(text.contains("\nreturn a1 + 1;"), "{text}");
}

/// A 32-bit `double` takes two stack words; `log`'s one `double` is two
/// header positions, not the one C parameter, so it is not followed.
#[test]
fn a_32_bit_double_counts_two_words() {
    let code = [
        0x8b, 0x44, 0x24, 0x04, // ASM: mov eax, [esp+4]
        0x40, // ASM: inc eax
        0xc3, // ASM: ret
    ];
    let text = render(
        &image(Arch::X86, BinaryFormat::Pe, &code, &[]),
        T,
        Some("log"),
    );
    assert!(
        text.contains("// signature: uint32_t log(uint32_t a1, uint32_t a2)\n"),
        "{text}"
    );
}

/// arm64 passes `log`'s `double` in `d0`; code reading `x0` is no
/// `log`, nor does it take `log`'s arity.
#[test]
fn an_arm64_integer_read_refuses_a_float_parameter() {
    let code = words(&[
        0x9100_0400, // ASM: add x0, x0, #1
        0xd65f_03c0, // ASM: ret
    ]);
    let text = render(
        &image(Arch::Arm64, BinaryFormat::Elf, &code, &[]),
        T,
        Some("log"),
    );
    assert!(
        text.contains("// signature: uint64_t log(uint64_t a1)\n"),
        "{text}"
    );
    assert!(text.contains("\nreturn a1 + 1;"), "{text}");
}

/// A library function returning a `double` returns the float register:
/// arm64 `sqrt`, reached only by a tail branch, returns `d0`.
#[test]
fn an_arm64_library_float_result_is_returned() {
    let code = words(&[
        0x1400_0001, // ASM: b 0x401004
        0x1e61_c000, // ASM: fsqrt d0, d0
        0xd65f_03c0, // ASM: ret
    ]);
    let symbols = [("my_sqrt", T, Local), ("sqrt", T + 4, Local)];
    let text = render(
        &image(Arch::Arm64, BinaryFormat::Elf, &code, &symbols),
        T + 4,
        None,
    );
    assert!(
        text.contains("// signature: double sqrt(double a1)\n"),
        "{text}"
    );
    assert!(text.contains("\nreturn (double)sqrt(a1);"), "{text}");
}

/// A library function returning a `double` returns `xmm0` on x64, though
/// no instruction of its own writes it.
#[test]
fn an_x64_library_float_result_is_returned() {
    let code = [
        0x66, 0x0f, 0x28, 0xc8, // ASM: movapd xmm1, xmm0
        0xc3, // ASM: ret
    ];
    let text = render(
        &image(Arch::X86_64, BinaryFormat::Elf, &code, &[]),
        T,
        Some("sqrt"),
    );
    assert!(
        text.contains("// signature: double sqrt(double a1)\n"),
        "{text}"
    );
    assert!(text.contains("\nreturn a1;"), "{text}");
}

/// A caller reading the result contradicts a `void` library prototype:
/// `free` here hands back `ecx`, which its caller tests.
#[test]
fn a_read_result_refuses_a_void_library_function() {
    let mut code = vec![
        0xb9, 0x05, 0x00, 0x00, 0x00, // ASM: mov ecx, 5
        0xe8, 0x16, 0x00, 0x00, 0x00, // ASM: call 0x401020
        0x85, 0xc0, // ASM: test eax, eax
        0x74, 0x01, // ASM: je 0x40100f
        0xc3, // ASM: ret
        0xc3, // ASM: ret
    ];
    code.resize(0x20, 0);
    code.extend_from_slice(&[
        0x89, 0xc8, // ASM: mov eax, ecx
        0xc3, // ASM: ret
    ]);
    let text = render(
        &image(Arch::X86_64, BinaryFormat::Pe, &code, &[]),
        T + 0x20,
        Some("free"),
    );
    assert!(
        text.contains("// signature: uint32_t free(uint32_t a1)\n"),
        "{text}"
    );
    assert!(text.contains("\nreturn a1;"), "{text}");
}

/// An SDK float typedef passes as a float: `VarI2FromR8`'s `DOUBLE` comes
/// in `xmm0` as its code reads it.
#[test]
fn an_sdk_float_typedef_is_a_float_parameter() {
    let code = [
        0xf2, 0x0f, 0x2c, 0xc0, // ASM: cvttsd2si eax, xmm0
        0x66, 0x89, 0x02, // ASM: mov [rdx], ax
        0x31, 0xc0, // ASM: xor eax, eax
        0xc3, // ASM: ret
    ];
    let pe = image(Arch::X86_64, BinaryFormat::Pe, &code, &[]);
    let text = render(&pe, T, Some("VarI2FromR8"));
    assert!(
        text.contains("// signature: HRESULT VarI2FromR8(DOUBLE a1, SHORT *a2)\n"),
        "{text}"
    );
}

/// A `void` library function's tail jump is a call statement: `free`
/// jumps to `wipe` and hands nothing back.
#[test]
fn a_void_library_tail_jump_is_a_statement() {
    let mut code = vec![0xe9, 0x0b, 0x00, 0x00, 0x00]; // ASM: jmp 0x401010
    code.resize(0x10, 0);
    code.extend_from_slice(&[
        0x48, 0x85, 0xc9, // ASM: test rcx, rcx
        0x74, 0x03, // ASM: je 0x401018
        0xc6, 0x01, 0x00, // ASM: mov byte [rcx], 0
        0xc3, // ASM: ret
    ]);
    let pe = image(
        Arch::X86_64,
        BinaryFormat::Pe,
        &code,
        &[("wipe", T + 0x10, Local)],
    );
    let text = render(&pe, T, Some("free"));
    assert!(
        text.contains("// signature: void free(void *a1)\n"),
        "{text}"
    );
    assert!(text.ends_with("\nwipe(a1);\n"), "{text}");
}

/// Windows' `long double` is a `double` in `xmm0`: `remquol` reading
/// `xmm0` and `r8` is `remquol`.
#[test]
fn a_windows_long_double_is_a_float_parameter() {
    let code = [
        0xf2, 0x41, 0x0f, 0x11, 0x00, // ASM: movsd [r8], xmm0
        0xc3, // ASM: ret
    ];
    let pe = image(Arch::X86_64, BinaryFormat::Pe, &code, &[]);
    let text = render(&pe, T, Some("remquol"));
    assert!(
        text.contains(
            "// signature: long double remquol(long double a1, long double a2, int *a3)\n"
        ),
        "{text}"
    );
}

/// The bytes of ucrtbase's `cbrt` (10.0.26100, RVA 0x538b0 to 0x53ca6), as
/// hex: it spills `xmm0` home and reads it as a value
/// (`movq r8, xmm0; movaps xmm5, xmm0`), and reads no `rcx` before writing it.
const CBRT: [&str; 22] = [
    "488bc4488958104889681848897020f20f1140085741544155415641574883ec304533e40f2970c8beff07000066490f",
    "7ec0498bd80f28e848c1eb34418bc46623de418d7c240148bdffffffffffff0f00663bde0f84a80200006685db0f84cd",
    "02000048b8ffffffffffffefbf4c23c048b8000000000000e03f4c0bc0b8fe0300004c89442460662bd866490f6ee80f",
    "bfcbb856555555f7e9458bf449bd00000000000000808bc249ba0000000000001000c1e81f41bf4000000003d049b9ff",
    "ffffffffff0f808d04523bc10f84870000006603dfb8565555550fbfcb442bf7f7e98bc2c1e81f03d08d04523bc175e2",
    "4585f67964498bc048c1e8346623c6663bc674556685c075284c85c5744b488d4c2460e8380400004c8b44246049b9ff",
    "ffffffffff0f8049ba000000000000100098428d0c30f7d8413bc60f8d61010000498bc04863c948c1e1344923c14c8b",
    "c14c0bc066490f6ee849c1e83f4d85c074070f572de7030b00f20f101dcfee0a000f28e5f20f59252cef0a000f28c50f",
    "28f5f20f593516ef0a00f20f5805feee0a00f20f582516ef0a000f28d6f20f59e5f20f59ebf20f5825ebee0a000f28cd",
    "f20f5ee00f28c4f20f59c4f20f5eccf20f58c8f20f5ed1f20f58d4f20f59d30f28c2f20f59c2f20f5eeaf20f58c5f20f",
    "5ef0f20f58f2f20f59f3f20f117424604585c0740d0f573554030b00f20f117424600fbfcbb856555555f7e966490f7e",
    "f0498bc048c1e8348bdac1eb1f6623c603da663bc674516685c075144c85c57447488d4c2460e8150300004c8b442460",
    "0fbfc885db7e0a2bf13bf30f8e8d0000008bc1f7d83bc37d6a8d04194863c848b8ffffffffffff0f804c23c048c1e134",
    "490bc866480f6ef10f28c6eb030f28c5488b5c2468488b6c2470488b7424780f287424204883c430415f415e415d415c",
    "5fc3498bd08d41ff4923d583f8cb0f8db500000066480f6eea66490f7ee8e996feffff498bd08d41ff4923d503c383f8",
    "cb0f8dd300000066480f6ef2eb9a48b8000000000000f0ff4c23c048b8000000000000f07f4c0bc066490f6ef0e976ff",
    "ffff498bc0410fb7dc4823c548f7d81bc9f7d903cf0f8462ffffff2bcf0f845affffff3bcf0f8564fdffffe94dffffff",
    "4c85c50f8444ffffff488d4c2460e80d020000f20f106c24600fb7d88bc766490f7ee86685db0f8507fdffff3bc70f84",
    "fffcffffe914ffffff85c00f8943ffffff4c23c566f7d84d0bc2984d8bc8418bcf2bc849d3e18bc849d3e84c0bc24d3b",
    "cd770f0f85bbfdffff4484c70f84b2fdffff4c03c7e9aafdffff85c00f8925ffffff4c23c548b900000000000010004c",
    "0bc166f7d84d8bc898442bf8418acf49d3e18bc849d3e84c0bc24d3bcd770f0f8513ffffff4484c70f840affffff4c03",
    "c7e902ffffff",
];

/// Decodes [`CBRT`].
fn cbrt_bytes() -> Vec<u8> {
    let hex: String = CBRT.concat();
    (0..hex.len())
        .step_by(2)
        .filter_map(|i| u8::from_str_radix(hex.get(i..i + 2)?, 16).ok())
        .collect()
}

/// ucrtbase's `cbrt` is `double cbrt(double)`: it reads `xmm0` as a value,
/// and its `sbb ecx, ecx` spreads a carry without reading `rcx`.
#[test]
fn ucrtbase_cbrt_takes_its_double() {
    let pe = image(Arch::X86_64, BinaryFormat::Pe, &cbrt_bytes(), &[]);
    let text = render(&pe, T, Some("cbrt"));
    assert!(
        text.contains("// signature: double cbrt(double a1)\n"),
        "{text}"
    );
    assert!(
        text.contains("\nif (((*(uint64_t*)&a1 >> 0x34) & 0x7ff) == 0x7ff) {\n"),
        "{text}"
    );
}

/// A Microsoft x64 position whose float register the code reads is a
/// float, though the code spills the integer one home.
#[test]
fn a_home_spill_leaves_a_win64_float_position() {
    let code = [
        0x48, 0x89, 0x4c, 0x24, 0x08, // ASM: mov [rsp+8], rcx
        0xf2, 0x0f, 0x51, 0xc0, // ASM: sqrtsd xmm0, xmm0
        0xc3, // ASM: ret
    ];
    let pe = image(Arch::X86_64, BinaryFormat::Pe, &code, &[]);
    let text = render(&pe, T, Some("sqrt"));
    assert!(
        text.contains("// signature: double sqrt(double a1)\n"),
        "{text}"
    );
    assert!(text.contains("\nreturn sqrt(a1);"), "{text}");
}

/// A function that never returns has no result for a caller to read:
/// `_endthreadex` ends in `ExitThread`, so the `eax` its caller's
/// handler reads after the call is no result, and it stays `void`.
#[test]
fn a_read_after_a_no_return_call_is_no_result() {
    let mut code = vec![
        0x85, 0xd2, // ASM: test edx, edx
        0x75, 0x0a, // ASM: jne 0x40100e
        0xb9, 0x05, 0x00, 0x00, 0x00, // ASM: mov ecx, 5
        0xe8, 0x12, 0x00, 0x00, 0x00, // ASM: call 0x401020
        0x89, 0xc1, // ASM: mov ecx, eax
        0x89, 0x0d, 0xf2, 0x0f, 0x00, 0x00, // ASM: mov [rip+0xff2], ecx
        0xc3, // ASM: ret
    ];
    code.resize(0x20, 0);
    code.extend_from_slice(&[
        0xff, 0x15, 0xda, 0x0f, 0x00, 0x00, // ASM: call [rip+0xfda]
        0xcc, // ASM: int3
    ]);
    let imports = [("kernel32.dll!ExitThread", 0x40_2000, SymbolKind::Import)];
    let pe = image(Arch::X86_64, BinaryFormat::Pe, &code, &imports);
    let text = render(&pe, T + 0x20, Some("_endthreadex"));
    assert!(
        text.contains("// signature: void _endthreadex(unsigned int a1)\n"),
        "{text}"
    );
}

/// A position whose integer and float registers the code only saves to
/// the stack, as a delay-load thunk saves every argument register, stays
/// an integer.
#[test]
fn saves_of_both_registers_leave_an_integer_position() {
    let code = [
        0x48, 0x89, 0x4c, 0x24, 0x08, // ASM: mov [rsp+8], rcx
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp, 0x28
        0x66, 0x0f, 0x7f, 0x04, 0x24, // ASM: movdqa [rsp], xmm0
        0x48, 0x83, 0xc4, 0x28, // ASM: add rsp, 0x28
        0xc3, // ASM: ret
    ];
    let pe = image(Arch::X86_64, BinaryFormat::Pe, &code, &[]);
    let text = render(&pe, T, None);
    assert!(
        text.contains("// signature: void sub_401000(uint64_t a1)\n"),
        "{text}"
    );
}

/// A library `int` result is checked in the lane the code writes:
/// `_tolower`'s `lea eax, [rcx+0x20]` hands back 32 bits, so its
/// `return a1 + 32;` is proved, not only tested at all 64.
#[test]
fn a_library_int_result_is_proved_in_its_lane() {
    use borer_engine::analysis::decompile::checked_header;
    let code = [
        0x8d, 0x41, 0x20, // ASM: lea eax, [rcx+0x20]
        0xc3, // ASM: ret
    ];
    let p = image(Arch::X86_64, BinaryFormat::Pe, &code, &[]);
    let a = Analysis::compute(&p);
    let mut o = Overlay::default();
    o.names.insert(T, "_tolower".to_owned());
    let text = decompile(&p, &a, &o, T).unwrap_or_default();
    assert!(
        text.contains("// signature: int _tolower(int a1)\n"),
        "{text}"
    );
    assert_eq!(
        checked_header(&p, &a, &o, T).unwrap_or_default(),
        "// checked vs binary: statements as emitted, 1/1 blocks: 1 proved vs lift; unchecked: C spelling, later text passes"
    );
}

/// MSVC `/Od` `double f(int a) { return a; }`: `cvtsi2sd xmm0, [rsp+8]`
/// writes `xmm0` and keeps its upper lane, which reads no argument, so the
/// home-spilled `ecx` is the parameter.
#[test]
fn a_merged_scalar_destination_is_no_float_argument() {
    let legacy = [
        0x89, 0x4c, 0x24, 0x08, // ASM: mov [rsp+8], ecx
        0xf2, 0x0f, 0x2a, 0x44, 0x24, 0x08, // ASM: cvtsi2sd xmm0, dword [rsp+8]
        0xc3, // ASM: ret
    ];
    let vex = [
        0x89, 0x4c, 0x24, 0x08, // ASM: mov [rsp+8], ecx
        0xc5, 0xfb, 0x2a, 0x44, 0x24, 0x08, // ASM: vcvtsi2sd xmm0, xmm0, dword [rsp+8]
        0xc3, // ASM: ret
    ];
    for code in [legacy, vex] {
        let pe = image(Arch::X86_64, BinaryFormat::Pe, &code, &[]);
        let text = render(&pe, T, None);
        assert!(
            text.contains("// signature: double sub_401000(int32_t a1)\n"),
            "{text}"
        );
        assert!(text.contains("\nreturn (double)a1;"), "{text}");
    }
}

/// `sbb edx, edx` spreads the carry without reading `edx`: the branch on
/// the carry after it reads the compare (`(uint32_t)a1 < 5`, `a1` being
/// a `uint32_t`), not an undeclared `rdx`.
#[test]
fn a_carry_after_sbb_of_a_register_with_itself_reads_the_compare() {
    let code = [
        0x83, 0xf9, 0x05, // ASM: cmp ecx, 5
        0x1b, 0xd2, // ASM: sbb edx, edx
        0x72, 0x03, // ASM: jb 0x40100a
        0x8b, 0xc2, // ASM: mov eax, edx
        0xc3, // ASM: ret
        0x33, 0xc0, // ASM: xor eax, eax
        0xc3, // ASM: ret
    ];
    let pe = image(Arch::X86_64, BinaryFormat::Pe, &code, &[]);
    let text = render(&pe, T, None);
    assert!(text.contains("\nif (a1 < 5) {\n"), "{text}");
    assert!(!text.contains("rdx"), "{text}");
}

/// A store of `rcx` into the outgoing argument area is a value, no home
/// spill, so it stands beside the read of `xmm0` and the integer one is
/// taken.
#[test]
fn an_outgoing_argument_store_is_a_value_read() {
    let code = [
        0x48, 0x83, 0xec, 0x38, // ASM: sub rsp, 0x38
        0x48, 0x89, 0x4c, 0x24, 0x20, // ASM: mov [rsp+0x20], rcx
        0xf2, 0x0f, 0x58, 0xc0, // ASM: addsd xmm0, xmm0
        0x48, 0x83, 0xc4, 0x38, // ASM: add rsp, 0x38
        0xc3, // ASM: ret
    ];
    let pe = image(Arch::X86_64, BinaryFormat::Pe, &code, &[]);
    let text = render(&pe, T, None);
    assert!(
        text.contains("// signature: double sub_401000(uint64_t a1)\n"),
        "{text}"
    );
}

/// A VEX scalar store (`vmovss [rcx], xmm1`) reads the float it stores:
/// the pass-through rule of a three-operand merge does not apply to it,
/// under either convention.
#[test]
fn a_vex_scalar_store_reads_its_float() {
    let cases: [(&[u8], BinaryFormat); 2] = [
        (&[0xc5, 0xfa, 0x11, 0x09, 0xc3], BinaryFormat::Pe), // ASM: vmovss [rcx], xmm1; ret
        (&[0xc5, 0xfa, 0x11, 0x07, 0xc3], BinaryFormat::Elf), // ASM: vmovss [rdi], xmm0; ret
    ];
    for (code, format) in cases {
        let text = render(&image(Arch::X86_64, format, code, &[]), T, None);
        assert!(
            text.contains("// signature: void sub_401000(uint32_t *a1, float a2)\n"),
            "{text}"
        );
        assert!(text.contains("\n*(float*)a1 = a2;\n"), "{text}");
    }
}

/// An EVEX merge reads no float through its pass-through source, unless
/// masked.
///
/// `vcvtusi2sd xmm0, xmm0, [rsp+8]` reads no float, so the home-spilled
/// `ecx` is the parameter; a merge-masked destination
/// (`vsqrtss xmm0{k1}, xmm0, xmm1`) does read `xmm0`.
#[test]
fn an_evex_pass_through_reads_no_float_unless_masked() {
    let unmasked = [
        0x89, 0x4c, 0x24, 0x08, // ASM: mov [rsp+8], ecx
        0x62, 0xf1, 0x7f, 0x08, 0x7b, 0x44, 0x24, 0x02, // ASM: vcvtusi2sd xmm0, xmm0, [rsp+8]
        0xc3, // ASM: ret
    ];
    let masked = [
        0x89, 0x4c, 0x24, 0x08, // ASM: mov [rsp+8], ecx
        0x62, 0xf1, 0x7e, 0x09, 0x51, 0xc1, // ASM: vsqrtss xmm0{k1}, xmm0, xmm1
        0xc3, // ASM: ret
    ];
    let text = render(
        &image(Arch::X86_64, BinaryFormat::Pe, &unmasked, &[]),
        T,
        None,
    );
    assert!(
        text.contains("// signature: double sub_401000(uint64_t a1)\n"),
        "{text}"
    );
    let text = render(
        &image(Arch::X86_64, BinaryFormat::Pe, &masked, &[]),
        T,
        None,
    );
    assert!(
        text.contains("// signature: float sub_401000(float a1, float a2)\n"),
        "{text}"
    );
}

/// A `movapd` save of `xmm0` is a save like `movdqa`'s, so beside the
/// home spill of `rcx` the position stays an integer.
#[test]
fn a_movapd_save_leaves_an_integer_position() {
    let code = [
        0x48, 0x89, 0x4c, 0x24, 0x08, // ASM: mov [rsp+8], rcx
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp, 0x28
        0x66, 0x0f, 0x29, 0x04, 0x24, // ASM: movapd [rsp], xmm0
        0x48, 0x83, 0xc4, 0x28, // ASM: add rsp, 0x28
        0xc3, // ASM: ret
    ];
    let text = render(&image(Arch::X86_64, BinaryFormat::Pe, &code, &[]), T, None);
    assert!(
        text.contains("// signature: void sub_401000(uint64_t a1)\n"),
        "{text}"
    );
}
