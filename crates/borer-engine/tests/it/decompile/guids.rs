//! GUID arguments: an SDK interface's IID by name at its one home, any
//! other GUID in a read-only section spelled beside its address, in the
//! text and in `borer://calls` rows alike.

use super::*;
use borer_engine::analysis::render::calls_tsv;
use borer_engine::num::from_usize;
use borer_engine::program::{Arch, BinaryFormat, Program, Section, Symbol, SymbolKind};

/// The slot `CoCreateInstance` is imported through, in `.rdata`.
const SLOT: u64 = 0x1_4000_2000;
/// A GUID no table knows, in `.rdata`.
const UNKNOWN: u64 = 0x1_4000_2010;
/// `IID_ID3D11Device`, in `.rdata`.
const IID: u64 = 0x1_4000_2020;
/// The same 16 bytes as `IID_ID3D11Device`, in writable `.data`.
const WRITABLE: u64 = 0x1_4000_3000;
/// The unknown GUID's bytes again, in executable `.text`.
const IN_CODE: u64 = 0x1_4000_1800;
/// The unknown GUID's bytes again, in writable `.data`.
const IN_DATA: u64 = 0x1_4000_3010;
/// The unknown GUID's bytes again, in a section no one may read.
const UNREADABLE: u64 = 0x1_4000_4000;
/// A second copy of `IID_ID3D11Device`, in `.rdata`.
const COPY: u64 = 0x1_4000_2030;
/// `IID_ID3D11Device` again, in the section no one may read.
const UNREADABLE_IID: u64 = 0x1_4000_4010;

/// `{12345678-9ABC-DEF0-1122-334455667788}` as a binary holds it.
const UNKNOWN_BYTES: [u8; 16] = [
    0x78, 0x56, 0x34, 0x12, 0xbc, 0x9a, 0xf0, 0xde, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88,
];
/// `IID_ID3D11Device`, `{DB6F6DDB-AC77-4E88-8253-819DF9BBF140}`, as a
/// binary holds it.
const D3D11_DEVICE: [u8; 16] = [
    0xdb, 0x6d, 0x6f, 0xdb, 0x77, 0xac, 0x88, 0x4e, 0x82, 0x53, 0x81, 0x9d, 0xf9, 0xbb, 0xf1, 0x40,
];

/// Appends one instruction ending in a `rip`-relative displacement to
/// `target`.
///
/// # Arguments
///
/// * `code` - The code so far, at 0x140001000.
/// * `head` - The instruction's bytes before its displacement.
/// * `target` - The address it reaches.
fn rip(code: &mut Vec<u8>, head: &[u8], target: u64) {
    code.extend_from_slice(head);
    let end = 0x1_4000_1000 + from_usize(code.len() + 4);
    let disp = i32::try_from(target.cast_signed() - end.cast_signed()).unwrap_or_default();
    code.extend_from_slice(&disp.to_le_bytes());
}

/// Appends `CoCreateInstance(class, 0, 1, &IID_ID3D11Device, ..)`, its last
/// argument already on the stack.
///
/// # Arguments
///
/// * `code` - The code so far, at 0x140001000.
/// * `class` - The address passed as the class.
fn create(code: &mut Vec<u8>, class: u64) {
    rip(code, &[0x4c, 0x8d, 0x0d], IID); // ASM: lea r9,[rip+IID]
    code.extend_from_slice(&[
        0x41, 0xb8, 0x01, 0x00, 0x00, 0x00, // ASM: mov r8d,1
        0x31, 0xd2, // ASM: xor edx,edx
    ]);
    rip(code, &[0x48, 0x8d, 0x0d], class); // ASM: lea rcx,[rip+class]
    rip(code, &[0xff, 0x15], SLOT); // ASM: call [rip+SLOT]
}

/// Builds an x64 PE whose one function creates two COM objects.
///
/// It calls `CoCreateInstance(&UNKNOWN, 0, 1, &IID_ID3D11Device, &p)`, asks
/// `p->QueryInterface(&UNKNOWN, &q)`, and creates another with the IID's
/// bytes from writable data as its class.
fn creator() -> Program {
    let mut code = vec![
        0x48, 0x83, 0xec, 0x48, // ASM: sub rsp,0x48
        0x48, 0x8d, 0x44, 0x24, 0x38, // ASM: lea rax,[rsp+0x38]
        0x48, 0x89, 0x44, 0x24, 0x20, // ASM: mov [rsp+0x20],rax
    ];
    create(&mut code, UNKNOWN);
    code.extend_from_slice(&[
        0x48, 0x8b, 0x4c, 0x24, 0x38, // ASM: mov rcx,[rsp+0x38]
        0x4c, 0x8d, 0x44, 0x24, 0x30, // ASM: lea r8,[rsp+0x30]
    ]);
    rip(&mut code, &[0x48, 0x8d, 0x15], UNKNOWN); // ASM: lea rdx,[rip+UNKNOWN]
    code.extend_from_slice(&[
        0x48, 0x8b, 0x01, // ASM: mov rax,[rcx]
        0xff, 0x10, // ASM: call [rax]
        0x48, 0x8d, 0x44, 0x24, 0x28, // ASM: lea rax,[rsp+0x28]
        0x48, 0x89, 0x44, 0x24, 0x20, // ASM: mov [rsp+0x20],rax
    ]);
    create(&mut code, WRITABLE);
    code.extend_from_slice(&[
        0x48, 0x83, 0xc4, 0x48, // ASM: add rsp,0x48
        0xc3, // ASM: ret
    ]);
    pe64(&code, "ole32.dll!CoCreateInstance")
}

/// Builds an x64 PE of `code` at 0x140001000 importing `import` at
/// [`SLOT`].
///
/// It holds the GUIDs at [`UNKNOWN`], [`IID`], [`WRITABLE`],
/// [`IN_CODE`], [`IN_DATA`], [`UNREADABLE`], [`COPY`] and
/// [`UNREADABLE_IID`].
///
/// # Arguments
///
/// * `code` - The bytes of `.text`.
/// * `import` - The import's name.
fn pe64(code: &[u8], import: &str) -> Program {
    let mut bytes = vec![0u8; 0x4000];
    bytes[..code.len()].copy_from_slice(code);
    bytes[0x1010..0x1020].copy_from_slice(&UNKNOWN_BYTES);
    bytes[0x1020..0x1030].copy_from_slice(&D3D11_DEVICE);
    bytes[0x2000..0x2010].copy_from_slice(&D3D11_DEVICE);
    bytes[0x1030..0x1040].copy_from_slice(&D3D11_DEVICE);
    bytes[0x3010..0x3020].copy_from_slice(&D3D11_DEVICE);
    for at in [0x800, 0x2010, 0x3000] {
        bytes[at..at + 16].copy_from_slice(&UNKNOWN_BYTES);
    }
    let mut p = Program::raw(
        bytes,
        Arch::X86_64,
        0x1_4000_0000,
        Some(0x1_4000_1000),
        vec![
            Section::mapped(".text", 0x1_4000_1000, 0, 0x1000, false, true),
            Section::mapped(".rdata", 0x1_4000_2000, 0x1000, 0x1000, false, false),
            Section::mapped(".data", WRITABLE, 0x2000, 0x1000, true, false),
            Section {
                readable: false,
                ..Section::mapped(".noread", UNREADABLE, 0x3000, 0x1000, false, false)
            },
        ],
    );
    p.format = BinaryFormat::Pe;
    p.symbols = vec![Symbol {
        name: import.to_owned(),
        addr: SLOT,
        kind: SymbolKind::Import,
    }];
    p
}

/// The text names `IID_ID3D11Device` and spells the unknown GUID.
///
/// The GUID is spelled beside its address for `CoCreateInstance`'s
/// declared `REFCLSID` and for `QueryInterface`'s IID; the IID's bytes
/// in writable data are no fact of the file, so they print as the global
/// they are and not as the IID.
#[test]
fn guid_arguments_name_an_iid_and_spell_any_other() {
    let text = decompiled(&creator(), 0x1_4000_1000);
    let spelled = "0x140002010 /* {12345678-9ABC-DEF0-1122-334455667788} */";
    assert!(
        text.contains(&format!(
            "CoCreateInstance({spelled}, NULL, CLSCTX_INPROC_SERVER, &IID_ID3D11Device, &"
        )),
        "{text}"
    );
    assert!(
        text.contains(&format!("->QueryInterface({spelled}, &")),
        "{text}"
    );
    assert!(
        text.contains(
            "CoCreateInstance(&g64_140003000, NULL, CLSCTX_INPROC_SERVER, &IID_ID3D11Device, &"
        ),
        "{text}"
    );
}

/// certify reads every name a text gives back to the address it prints
/// for.
///
/// A function returning the IID or its copy in writable data, by its
/// first argument, names one `IID_ID3D11Device` and one global, where both
/// read as the IID's name and the copy read back as the IID.
#[test]
fn an_iid_name_reads_back_to_the_address_it_prints_for() {
    use borer_engine::analysis::render::certify_tsv;
    let mut code = Vec::new();
    rip(&mut code, &[0x48, 0x8d, 0x05], IID); // ASM: lea rax,[rip+IID]
    code.extend_from_slice(&[
        0x85, 0xc9, // ASM: test ecx,ecx
        0x74, 0x07, // ASM: je ret
    ]);
    rip(&mut code, &[0x48, 0x8d, 0x05], WRITABLE); // ASM: lea rax,[rip+WRITABLE]
    code.push(0xc3); // ASM: ret
    let p = pe64(&code, "ole32.dll!CoCreateInstance");
    let text = decompiled(&p, 0x1_4000_1000);
    assert!(text.contains("&IID_ID3D11Device"), "{text}");
    assert!(text.contains("&g64_140003000"), "{text}");
    let a = Analysis::compute(&p);
    let page = certify_tsv(&p, &a, &Overlay::default(), "0x140001000").expect("a page");
    assert!(
        page.contains(
            "
text	64 of 64 inputs agree"
        ),
        "{page}"
    );
}

/// A `borer://calls` row shows the same arguments as the text.
#[test]
fn calls_rows_name_an_iid_and_spell_any_other() {
    let p = creator();
    let a = Analysis::compute(&p);
    let out = calls_tsv(&p, &a, &Overlay::default(), "CoCreateInstance").expect("calls");
    assert!(
        out.contains(
            "CoCreateInstance(0x140002010 /* {12345678-9ABC-DEF0-1122-334455667788} */, 0, 1, &IID_ID3D11Device, &"
        ),
        "{out}"
    );
    assert!(
        out.contains("CoCreateInstance(&g64_140003000, 0, 1, &IID_ID3D11Device, &"),
        "{out}"
    );
}

/// A 32-bit `EventWriteTransfer` spells its `ActivityId`, not its
/// `EventDescriptor`.
///
/// Its first parameter, a `REGHANDLE`, takes two stack words, so the
/// GUID parameters sit one position past their index in the declaration.
#[test]
fn a_wide_parameter_moves_the_guid_parameters_on_32_bit() {
    let code = [
        0x6a, 0x00, // ASM: push 0
        0x6a, 0x00, // ASM: push 0
        0x6a, 0x00, // ASM: push 0
        0x68, 0x20, 0x21, 0x40, 0x00, // ASM: push 0x402120
        0x68, 0x10, 0x21, 0x40, 0x00, // ASM: push 0x402110
        0x6a, 0x00, // ASM: push 0
        0x6a, 0x05, // ASM: push 5
        0xff, 0x15, 0x00, 0x20, 0x40, 0x00, // ASM: call [EventWriteTransfer]
        0xc3, // ASM: ret
    ];
    let mut data = vec![0u8; 0x130];
    data[0x110..0x120].copy_from_slice(&[
        0x01, 0x00, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e,
        0x0f,
    ]);
    data[0x120..0x130].copy_from_slice(&UNKNOWN_BYTES);
    let mut p = crate::raw::image(Arch::X86, &code, &data);
    p.format = BinaryFormat::Pe;
    p.symbols = vec![Symbol {
        name: "ADVAPI32.dll!EventWriteTransfer".to_owned(),
        addr: 0x402000,
        kind: SymbolKind::Import,
    }];
    let text = decompiled(&p, 0x401000);
    let a = Analysis::compute(&p);
    let rows = calls_tsv(&p, &a, &Overlay::default(), "EventWriteTransfer").expect("calls");
    for out in [&text, &rows] {
        assert!(
            out.contains("0x402120 /* {12345678-9ABC-DEF0-1122-334455667788} */"),
            "{out}"
        );
        assert!(!out.contains("0x402110 /*"), "{out}");
    }
}

/// `CoGetClassObject`, which the SDK table declares with `const IID *`
/// for both its class and its IID, spells the class and types the local
/// it hands back by the IID beside the `void **`.
#[test]
fn an_sdk_guid_pointer_is_a_guid_parameter() {
    let mut code = vec![
        0x48, 0x83, 0xec, 0x38, // ASM: sub rsp,0x38
        0x48, 0x8d, 0x44, 0x24, 0x28, // ASM: lea rax,[rsp+0x28]
        0x48, 0x89, 0x44, 0x24, 0x20, // ASM: mov [rsp+0x20],rax
    ];
    rip(&mut code, &[0x4c, 0x8d, 0x0d], IID); // ASM: lea r9,[rip+IID]
    code.extend_from_slice(&[
        0x45, 0x31, 0xc0, // ASM: xor r8d,r8d
        0xba, 0x01, 0x00, 0x00, 0x00, // ASM: mov edx,1
    ]);
    rip(&mut code, &[0x48, 0x8d, 0x0d], UNKNOWN); // ASM: lea rcx,[rip+UNKNOWN]
    rip(&mut code, &[0xff, 0x15], SLOT); // ASM: call [rip+SLOT]
    code.extend_from_slice(&[
        0x48, 0x8b, 0x4c, 0x24, 0x28, // ASM: mov rcx,[rsp+0x28]
        0x48, 0x8b, 0x01, // ASM: mov rax,[rcx]
        0xff, 0x50, 0x10, // ASM: call [rax+0x10]
        0x48, 0x83, 0xc4, 0x38, // ASM: add rsp,0x38
        0xc3, // ASM: ret
    ]);
    let text = decompiled(&pe64(&code, "ole32.dll!CoGetClassObject"), 0x1_4000_1000);
    assert!(
        text.contains(
            "CoGetClassObject(0x140002010 /* {12345678-9ABC-DEF0-1122-334455667788} */, 1, NULL, &IID_ID3D11Device, &"
        ),
        "{text}"
    );
    assert!(text.contains("->Release()"), "{text}");
}

/// Returns the text and the `CoCreateInstance` rows of a function that
/// creates an object of class `class` with `IID_ID3D11Device` at [`IID`].
///
/// # Arguments
///
/// * `class` - The address passed as the class.
#[expect(clippy::expect_used, reason = "a test helper: no rows fails the test")]
fn created(class: u64) -> (Program, String, String) {
    let mut code = vec![
        0x48, 0x83, 0xec, 0x38, // ASM: sub rsp,0x38
        0x48, 0x8d, 0x44, 0x24, 0x28, // ASM: lea rax,[rsp+0x28]
        0x48, 0x89, 0x44, 0x24, 0x20, // ASM: mov [rsp+0x20],rax
    ];
    create(&mut code, class);
    code.extend_from_slice(&[
        0x48, 0x83, 0xc4, 0x38, // ASM: add rsp,0x38
        0xc3, // ASM: ret
    ]);
    let p = pe64(&code, "ole32.dll!CoCreateInstance");
    let text = decompiled(&p, 0x1_4000_1000);
    let a = Analysis::compute(&p);
    let rows = calls_tsv(&p, &a, &Overlay::default(), "CoCreateInstance").expect("calls");
    (p, text, rows)
}

/// A GUID in writable data or in a section no one may read stays a bare
/// address, in the text and in the calls rows.
#[test]
fn a_guid_in_writable_or_unreadable_memory_is_not_spelled() {
    for class in [IN_DATA, UNREADABLE] {
        let (_, text, rows) = created(class);
        for out in [&text, &rows] {
            assert!(out.contains("CoCreateInstance("), "{class:#x}: {out}");
            assert!(!out.contains("/* {12345678"), "{class:#x}: {out}");
        }
    }
}

/// A GUID in code, which the image maps readable and not writable, is
/// spelled, in the text and in the calls rows.
#[test]
fn a_guid_in_code_is_spelled() {
    let (_, text, rows) = created(IN_CODE);
    for out in [&text, &rows] {
        assert!(
            out.contains(
                "CoCreateInstance(0x140001800 /* {12345678-9ABC-DEF0-1122-334455667788} */, "
            ),
            "{out}"
        );
    }
}

/// Two read-only copies of one IID the code refers to are two homes: the
/// identifier would name both, so neither prints it, each GUID argument
/// names the interface in its comment, and certify agrees.
#[test]
fn two_homes_of_one_iid_print_their_addresses() {
    use borer_engine::analysis::render::certify_tsv;
    let (p, text, rows) = created(COPY);
    assert!(
        text.contains(
            "CoCreateInstance(0x140002030 /* IID_ID3D11Device */, NULL, CLSCTX_INPROC_SERVER, 0x140002020 /* IID_ID3D11Device */, &"
        ),
        "{text}"
    );
    assert!(
        rows.contains(
            "CoCreateInstance(0x140002030 /* IID_ID3D11Device */, 0, 1, 0x140002020 /* IID_ID3D11Device */, &"
        ),
        "{rows}"
    );
    assert!(
        !text.contains("&IID_") && !rows.contains("&IID_"),
        "{text}{rows}"
    );
    let a = Analysis::compute(&p);
    let page = certify_tsv(&p, &a, &Overlay::default(), "0x140001000").expect("a page");
    assert!(page.contains("\ntext\t64 of 64 inputs agree"), "{page}");
}

/// An IID's bytes in a section no one may read are no fact of the file:
/// the address the function returns names no interface.
#[test]
fn an_iid_no_one_may_read_is_not_named() {
    let mut code = Vec::new();
    rip(&mut code, &[0x48, 0x8d, 0x05], UNREADABLE_IID); // ASM: lea rax,[rip+UNREADABLE_IID]
    code.push(0xc3); // ASM: ret
    let text = decompiled(&pe64(&code, "ole32.dll!CoCreateInstance"), 0x1_4000_1000);
    assert!(text.contains("0x140004010"), "{text}");
    assert!(!text.contains("IID_"), "{text}");
}

/// The bytes of a PE's headers are no section: an IID's bytes there name
/// no interface.
#[test]
fn an_iid_in_the_headers_is_not_named() {
    let code = [
        0xb8, 0x40, 0x00, 0x40, 0x00, // ASM: mov eax,0x400040
        0xc3, // ASM: ret
    ];
    let mut bytes = vec![0u8; 0x2000];
    bytes[0x40..0x50].copy_from_slice(&D3D11_DEVICE);
    bytes[0x1000..0x1000 + code.len()].copy_from_slice(&code);
    let mut p = Program::raw(
        bytes,
        Arch::X86,
        0x40_0000,
        Some(0x40_1000),
        vec![Section::mapped(
            ".text", 0x40_1000, 0x1000, 0x1000, false, true,
        )],
    );
    p.format = BinaryFormat::Pe;
    assert!(p.in_headers(0x40_0040));
    let text = decompiled(&p, 0x40_1000);
    assert!(text.contains("0x400040"), "{text}");
    assert!(!text.contains("IID_"), "{text}");
}

/// On x86 no parameter after a structure passed by value pairs with a
/// position.
///
/// `AssocCreate`'s `CLSID` passes in four stack words, which nothing in
/// the library counts: no parameter after it pairs with a
/// position, so the word that would be its `REFIID` by one word per
/// parameter (the class's second word) is not spelled.
#[test]
fn a_structure_by_value_ends_the_pairing_on_32_bit() {
    let code = [
        0x6a, 0x00, // ASM: push 0
        0x68, 0x30, 0x21, 0x40, 0x00, // ASM: push 0x402130
        0x6a, 0x00, // ASM: push 0
        0x6a, 0x00, // ASM: push 0
        0x68, 0x20, 0x21, 0x40, 0x00, // ASM: push 0x402120
        0x6a, 0x00, // ASM: push 0
        0xff, 0x15, 0x00, 0x20, 0x40, 0x00, // ASM: call [AssocCreate]
        0xc3, // ASM: ret
    ];
    let mut data = vec![0u8; 0x140];
    data[0x120..0x130].copy_from_slice(&UNKNOWN_BYTES);
    data[0x130..0x140].copy_from_slice(&UNKNOWN_BYTES);
    let mut p = crate::raw::image(Arch::X86, &code, &data);
    p.format = BinaryFormat::Pe;
    p.symbols = vec![Symbol {
        name: "SHELL32.dll!AssocCreate".to_owned(),
        addr: 0x402000,
        kind: SymbolKind::Import,
    }];
    let text = decompiled(&p, 0x401000);
    let a = Analysis::compute(&p);
    let rows = calls_tsv(&p, &a, &Overlay::default(), "AssocCreate").expect("calls");
    for out in [&text, &rows] {
        assert!(out.contains("AssocCreate("), "{out}");
        assert!(!out.contains("/* {"), "{out}");
    }
}

/// On Microsoft x64 `AssocCreate`'s `CLSID` passes by hidden reference in
/// one slot, so its `REFIID` in `rdx` is spelled.
#[test]
fn a_structure_by_value_keeps_the_guid_pairing_on_x64() {
    let mut code = vec![
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
        0x45, 0x31, 0xc0, // ASM: xor r8d,r8d
    ];
    rip(&mut code, &[0x48, 0x8d, 0x15], UNKNOWN); // ASM: lea rdx,[rip+UNKNOWN]
    code.extend_from_slice(&[
        0x31, 0xc9, // ASM: xor ecx,ecx
    ]);
    rip(&mut code, &[0xff, 0x15], SLOT); // ASM: call [rip+SLOT]
    code.extend_from_slice(&[
        0x48, 0x83, 0xc4, 0x28, // ASM: add rsp,0x28
        0xc3, // ASM: ret
    ]);
    let p = pe64(&code, "SHELL32.dll!AssocCreate");
    let text = decompiled(&p, 0x1_4000_1000);
    let a = Analysis::compute(&p);
    let rows = calls_tsv(&p, &a, &Overlay::default(), "AssocCreate").expect("calls");
    for out in [&text, &rows] {
        assert!(
            out.contains("0x140002010 /* {12345678-9ABC-DEF0-1122-334455667788} */"),
            "{out}"
        );
    }
}

/// On ARM32 `EventWriteTransfer`'s 64-bit `REGHANDLE` takes `r0:r1`, so
/// its descriptor is `r2` and its `ActivityId` `r3`, spelled.
#[test]
fn a_64_bit_value_takes_a_register_pair_on_arm32() {
    use borer_engine::isa::a32::{Mode, Modes};
    let halves = [
        0xb500, // ASM: push {lr}
        0x2005, // ASM: movs r0,#5
        0x2100, // ASM: movs r1,#0
        0x2200, // ASM: movs r2,#0
        0xf241, 0x0300, // ASM: movw r3,#0x1000
        0xf2c0, 0x0301, // ASM: movt r3,#0x1
        0xf000, 0xf806, // ASM: bl 0x10020
        0xbd00, // ASM: pop {pc}
        0xbf00, 0xbf00, 0xbf00, 0xbf00, 0xbf00, // ASM: nop
        0xf242, 0x0c00, // ASM: movw r12,#0x2000
        0xf2c0, 0x0c01, // ASM: movt r12,#0x1
        0xf8dc, 0xf000u16, // ASM: ldr.w pc,[r12]
    ];
    let mut bytes: Vec<u8> = halves.iter().flat_map(|h| h.to_le_bytes()).collect();
    bytes.resize(0x1000, 0);
    bytes.extend_from_slice(&UNKNOWN_BYTES);
    bytes.resize(0x2004, 0);
    let mut p = Program::raw(
        bytes,
        Arch::Arm,
        0x8000,
        Some(0x1_0000),
        vec![
            Section::mapped(".text", 0x1_0000, 0, 0x1000, false, true),
            Section::mapped(".rdata", 0x1_1000, 0x1000, 0x1000, false, false),
            Section::mapped(".idata", 0x1_2000, 0x2000, 4, false, false),
        ],
    );
    p.format = BinaryFormat::Pe;
    p.modes = Modes::from_marks(vec![(0x1_0000, Mode::Thumb)]);
    p.symbols = vec![Symbol {
        name: "ADVAPI32.dll!EventWriteTransfer".to_owned(),
        addr: 0x1_2000,
        kind: SymbolKind::Import,
    }];
    let text = decompiled(&p, 0x1_0000);
    let a = Analysis::compute(&p);
    let rows = calls_tsv(&p, &a, &Overlay::default(), "EventWriteTransfer").expect("calls");
    assert!(text.contains("EventWriteTransfer(5, "), "{text}");
    assert!(
        text.contains(", 0x11000 /* {12345678-9ABC-DEF0-1122-334455667788} */)"),
        "{text}"
    );
    assert!(
        rows.contains(
            "EventWriteTransfer(5, 0, 0, 0x11000 /* {12345678-9ABC-DEF0-1122-334455667788} */)"
        ),
        "{rows}"
    );
}

/// certify reads `return &IID_ID3D11Device;` as the IID's address, which
/// the code returns: `rip`-relative on x64, an immediate on x86.
#[test]
fn certify_reads_an_iid_by_name() {
    use borer_engine::analysis::render::certify_tsv;
    let mut code = Vec::new();
    rip(&mut code, &[0x48, 0x8d, 0x05], IID); // ASM: lea rax,[rip+IID]
    code.push(0xc3); // ASM: ret
    let wide = pe64(&code, "ole32.dll!CoCreateInstance");
    let code = [
        0xb8, 0x00, 0x21, 0x40, 0x00, // ASM: mov eax,0x402100
        0xc3, // ASM: ret
    ];
    let mut data = vec![0u8; 0x110];
    data[0x100..].copy_from_slice(&D3D11_DEVICE);
    let mut narrow = crate::raw::image(Arch::X86, &code, &data);
    narrow.format = BinaryFormat::Pe;
    for (p, entry) in [(wide, 0x1_4000_1000), (narrow, 0x401000)] {
        let text = decompiled(&p, entry);
        assert!(text.contains("return &IID_ID3D11Device;"), "{text}");
        let a = Analysis::compute(&p);
        let page =
            certify_tsv(&p, &a, &Overlay::default(), &format!("{entry:#x}")).expect("a page");
        assert!(page.contains("\ntext\t64 of 64 inputs agree"), "{page}");
    }
}
