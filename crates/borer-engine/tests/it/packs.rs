//! Import prototypes a pack states, on PE-shaped images whose code calls
//! an import through its address-table slot.

#![expect(
    clippy::missing_panics_doc,
    clippy::expect_used,
    reason = "assertions are the point of a test"
)]

use std::sync::Arc;

use borer_engine::analysis::decompile::{checked_header, decompile};
use borer_engine::analysis::packimports::{
    LINE_MAX, PackImports, ROWS_MAX, Refusal, pack_imports_tsv,
};
use borer_engine::analysis::protos::{CallConv, Proto};
use borer_engine::analysis::render::calls_tsv;
use borer_engine::analysis::utypes::{TypeExpr, UserStruct, UserType};
use borer_engine::analysis::{Analysis, Overlay};
use borer_engine::pack::{Pack, Packs};
use borer_engine::program::{Arch, BinaryFormat, Program, Symbol, SymbolKind};

/// The address-table slot every image imports through.
const SLOT: u64 = 0x40_2000;
/// The entry of every image's code.
const ENTRY: u64 = 0x40_1000;

/// Builds a PE-shaped image whose code at [`ENTRY`] is `code`, importing
/// `import` at [`SLOT`].
///
/// # Arguments
///
/// * `arch` - [`Arch::X86`] or [`Arch::X86_64`].
/// * `code` - The calling function's bytes.
/// * `import` - The import symbol's name.
fn image(arch: Arch, code: &[u8], import: &str) -> Program {
    let mut p = crate::raw::image(arch, code, &[0u8; 8]);
    p.format = BinaryFormat::Pe;
    p.symbols = vec![Symbol {
        name: import.to_owned(),
        addr: SLOT,
        kind: SymbolKind::Import,
    }];
    p
}

/// Reads pack texts, the first from `plat.borer`, the second from
/// `more.borer`.
///
/// # Arguments
///
/// * `texts` - The packs' texts, in load order.
fn packs(texts: &[&str]) -> Packs {
    Packs {
        packs: texts
            .iter()
            .zip(["plat.borer", "more.borer"])
            .map(|(t, source)| Pack::parse(t, source).expect("reads").0)
            .collect(),
    }
}

/// A pack of one `[imports]` section holding `rows`, its first row on
/// line 3.
///
/// # Arguments
///
/// * `rows` - The rows, one per line.
fn rows(rows: &[&str]) -> String {
    format!("pack plat 1\n[imports]\n{}\n", rows.join("\n"))
}

/// The analysis of `p` with `packs` and the decompiled text of its entry.
///
/// # Arguments
///
/// * `p` - The image.
/// * `packs` - The packs.
/// * `o` - The overlay.
fn text(p: &Program, packs: Packs, o: &Overlay) -> (Analysis, String) {
    let a = Analysis::compute_with(p, Arc::new(packs));
    let text = decompile(p, &a, o, ENTRY).expect("decompiles");
    (a, text)
}

/// The call column of every `borer://calls` row of `name`.
///
/// # Arguments
///
/// * `p` - The image.
/// * `a` - Its analysis.
/// * `name` - The callee.
fn calls(p: &Program, a: &Analysis, name: &str) -> Vec<String> {
    calls_tsv(p, a, &Overlay::default(), name)
        .expect("calls reads")
        .lines()
        .filter(|l| !l.starts_with('#'))
        .map(|l| l.split_whitespace().skip(2).collect::<Vec<_>>().join(" "))
        .collect()
}

/// The refusals the packs' rows met, by line.
///
/// # Arguments
///
/// * `a` - The analysis.
fn refused(a: &Analysis) -> Vec<(usize, Refusal)> {
    a.pack_imports
        .refused
        .kept
        .iter()
        .map(|r| (r.line, r.why.clone()))
        .collect()
}

/// `sub esp,8; push 100; call [slot]; mov eax,[esp+0xc]; add esp,8; ret`
/// on 32-bit x86: the function returns its first argument when the
/// callee pops the word pushed for it.
const SLEEP_CALLER: [u8; 19] = [
    0x83, 0xec, 0x08, // ASM: sub esp,8
    0x6a, 0x64, // ASM: push 100
    0xff, 0x15, 0x00, 0x20, 0x40, 0x00, // ASM: call [0x402000]
    0x8b, 0x44, 0x24, 0x0c, // ASM: mov eax,[esp+0xc]
    0x83, 0xc4, 0x08, // ASM: add esp,8
    0xc3, // ASM: ret
];

/// A pack row for `Sleep` without a convention keeps the library's
/// `__stdcall`: the text is the one `WINAPI` gives, and its body the one
/// no pack gives.
#[test]
fn a_row_without_a_convention_keeps_who_pops() {
    let p = image(Arch::X86, &SLEEP_CALLER, "KERNEL32.dll!Sleep");
    let o = Overlay::default();
    let (_, bare) = text(&p, packs(&[]), &o);
    let body = "// sub_401000 @ 0x401000: 6 instructions, 2 blocks\n// signature: uint32_t sub_401000(uint32_t a1)\n\nSleep(100);\nreturn a1;\n";
    assert_eq!(bare, body);
    let plain = rows(&["proto kernel32.dll!Sleep void Sleep(uint32_t ms)"]);
    let winapi = rows(&["proto kernel32.dll!Sleep void WINAPI Sleep(uint32_t ms)"]);
    let (_, unstated) = text(&p, packs(&[&plain]), &o);
    let (_, stated) = text(&p, packs(&[&winapi]), &o);
    assert_eq!(unstated, stated);
    let kept: String = unstated
        .lines()
        .filter(|l| !l.starts_with("extern ") && !l.starts_with("#define "))
        .map(|l| format!("{l}\n"))
        .collect();
    assert_eq!(kept, body);
    assert!(
        unstated.contains("\nextern void Sleep(uint32_t ms);\n"),
        "{unstated}"
    );
}

/// `sub rsp,0x28; mov ecx,1; mov edx,2; call [slot]; add rsp,0x28; ret`
/// on x86-64.
const FOO_CALLER: [u8; 25] = [
    0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
    0xb9, 0x01, 0x00, 0x00, 0x00, // ASM: mov ecx,1
    0xba, 0x02, 0x00, 0x00, 0x00, // ASM: mov edx,2
    0xff, 0x15, 0xec, 0x0f, 0x00, 0x00, // ASM: call [rip+0xfec]
    0x48, 0x83, 0xc4, 0x28, // ASM: add rsp,0x28
    0xc3, // ASM: ret
];

/// A pack row types an import no table knows: `calls` lists the two
/// arguments it takes, and the unit declares its unknown pointee
/// incomplete before declaring it.
#[test]
fn a_row_types_an_import_no_table_knows() {
    let p = image(Arch::X86_64, &FOO_CALLER, "fake.dll!Foo");
    let row = rows(&["proto fake.dll!Foo int Foo(const BAR *b, uint32_t n)"]);
    let (a, text) = text(&p, packs(&[&row]), &Overlay::default());
    assert_eq!(calls(&p, &a, "Foo"), ["Foo(1, 2)"]);
    let lines: Vec<&str> = text.lines().collect();
    let alias = lines.iter().position(|l| *l == "#define BAR struct BAR");
    let extern_ = lines
        .iter()
        .position(|l| *l == "extern int Foo(const BAR *b, uint32_t n);");
    assert!(
        alias.is_some() && extern_.is_some() && alias < extern_,
        "{text}"
    );
}

/// `push 2; push 1; call [slot]; mov eax,[esp+4]; ret` on 32-bit x86.
const TWO_PUSHES: [u8; 15] = [
    0x6a, 0x02, // ASM: push 2
    0x6a, 0x01, // ASM: push 1
    0xff, 0x15, 0x00, 0x20, 0x40, 0x00, // ASM: call [0x402000]
    0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
    0xc3, // ASM: ret
];

/// A row's type the project defines is passed as the project defines it:
/// `QW`, an alias of `uint64_t`, takes both pushed words, so the callee
/// pops 8 and the function returns its own first argument.
///
/// The unit does not declare `Foo`: it reads only the C library's and the
/// debug information's type names, and `QW` passed by value is neither.
#[test]
fn a_row_reads_the_project_s_types() {
    let p = image(Arch::X86, &TWO_PUSHES, "fake.dll!Foo");
    let mut o = Overlay::default();
    o.types
        .insert("QW".to_owned(), UserType::Alias(TypeExpr::U64));
    let row = rows(&["proto fake.dll!Foo int __stdcall Foo(QW a)"]);
    let (_, text) = text(&p, packs(&[&row]), &o);
    assert_eq!(
        text,
        "// sub_401000 @ 0x401000: 5 instructions, 2 blocks\n// signature: uint32_t sub_401000(uint32_t a1)\n\nFoo(1, 2);\nreturn a1;\n"
    );
}

/// An overlay holding one user type, the 12-byte structure `S`.
fn twelve_byte_s() -> Overlay {
    let mut o = Overlay::default();
    o.types.insert(
        "S".to_owned(),
        UserType::Struct(UserStruct {
            size: 12,
            fields: std::collections::BTreeMap::new(),
        }),
    );
    o
}

/// A struct a row passes by value counts one stack word at the call.
///
/// It does so for a prototype `set_type` states and an SDK row too: its
/// size is not read, so the call shows one argument. Counting a struct by
/// its size is a separate fix.
///
/// Since borer cannot size the 12-byte `S`, the row's `__stdcall` states
/// no pop: the code after the call decides, and its `ret` shows the callee
/// popped both pushed words, so the function returns its first stack
/// argument. That no mark is set is pinned by
/// `only_a_sized_pop_is_contradicted`.
#[test]
fn a_struct_passed_by_value_counts_one_word() {
    let p = image(Arch::X86, &TWO_PUSHES, "fake.dll!Foo");
    let o = twelve_byte_s();
    let row = rows(&["proto fake.dll!Foo int __stdcall Foo(S s)"]);
    let (_, text) = text(&p, packs(&[&row]), &o);
    assert_eq!(
        text,
        "// sub_401000 @ 0x401000: 5 instructions, 2 blocks\n// signature: uint32_t sub_401000()\nuint32_t arg_0;\n\nFoo(1);\nreturn arg_0;\n"
    );
}

/// An `ordinal` row is no row this build reads: the pack reader warns of
/// it by its key, and the import report neither reads nor refuses it.
#[test]
fn an_ordinal_row_is_an_unknown_key() {
    let text = rows(&["ordinal fake.dll 7 Baz"]);
    let (_, warnings) = Pack::parse(&text, "plat.borer").expect("reads");
    assert_eq!(
        warnings,
        ["plat.borer:3: borer reads no `ordinal` in [imports]; kept"]
    );
    let p = image(Arch::X86_64, &FOO_CALLER, "fake.dll!Foo");
    let a = Analysis::compute_with(&p, Arc::new(packs(&[&text])));
    assert_eq!(pack_imports_tsv(&a.pack_imports, &p, &a.packs), "");
}

/// Of two rows for one import the first stands, in one pack and across
/// two, and the later one is refused naming both lines; a name in
/// another case is another import.
#[test]
fn the_first_row_for_an_import_stands() {
    let p = image(Arch::X86_64, &FOO_CALLER, "fake.dll!Foo");
    let first = "proto fake.dll!Foo int Foo(int a)";
    let second = "proto FAKE.DLL!Foo int Foo(int a, int b)";
    let one = rows(&[first, second]);
    let a = Analysis::compute_with(&p, Arc::new(packs(&[&one])));
    assert_eq!(refused(&a), [(4, Refusal::Duplicate { first: (0, 3) })]);
    assert_eq!(calls(&p, &a, "Foo"), ["Foo(1)"]);
    assert_eq!(
        pack_imports_tsv(&a.pack_imports, &p, &a.packs),
        "# pack imports: 1 proto rows, 1 match an import of this program; 1 refused\nline\trefused\nplat.borer:4\tplat.borer:3 names the same import first\n# showing 1 of 1\n"
    );
    let a = Analysis::compute_with(&p, Arc::new(packs(&[&rows(&[first]), &rows(&[second])])));
    assert_eq!(refused(&a), [(3, Refusal::Duplicate { first: (0, 3) })]);
    assert_eq!(a.pack_imports.refused.kept[0].source, "more.borer");
    assert_eq!(calls(&p, &a, "Foo"), ["Foo(1)"]);
    let other = rows(&[first, "proto fake.dll!foo int foo(int a, int b)"]);
    let a = Analysis::compute_with(&p, Arc::new(packs(&[&other])));
    assert!(refused(&a).is_empty());
    assert_eq!(a.pack_imports.rows, 2);
}

/// Each malformed row is refused by its own cause, and the rest still
/// read.
#[test]
fn each_malformed_row_is_refused_by_its_cause() {
    let long = format!(
        "proto fake.dll!Foo int Foo({})",
        "int a, ".repeat(LINE_MAX / 7)
    );
    let named = format!("proto fake.dll!{} int f(void)", "n".repeat(257));
    let text = rows(&[
        "proto Foo int Foo(void)",
        "proto (a!Foo int Foo(void)",
        "proto fake.dll!b!c int f(void)",
        &named,
        "proto fake.dll!R int R(",
        "proto fake.dll!Q int __thiscall Q(void *p)",
        "proto fake.dll!F int __fastcall F(int a)",
        &long,
        "proto fake.dll!Foo int Foo(int a)",
        "proto fake.dll!G",
    ]);
    let p = image(Arch::X86_64, &FOO_CALLER, "fake.dll!Foo");
    let a = Analysis::compute_with(&p, Arc::new(packs(&[&text])));
    let why = refused(&a);
    assert_eq!(why.len(), 9, "{why:?}");
    assert_eq!(why[0], (3, Refusal::NoModule));
    assert_eq!(why[1], (4, Refusal::ModuleForm));
    assert_eq!(why[2], (5, Refusal::NameForm));
    assert_eq!(why[3], (6, Refusal::NameTooLong));
    assert!(
        matches!(&why[4], (7, Refusal::Prototype { why }) if why.contains("does not end its parameter list")),
        "{why:?}"
    );
    assert_eq!(why[5], (8, Refusal::Convention(CallConv::Thiscall)));
    assert_eq!(why[6], (9, Refusal::Convention(CallConv::Fastcall)));
    assert_eq!(why[7], (10, Refusal::LineTooLong));
    assert_eq!(why[8], (12, Refusal::NoPrototype));
    assert_eq!(calls(&p, &a, "Foo"), ["Foo(1)"]);
}

/// Packs whose every `proto` row is refused state nothing for the
/// program, and the report still counts and lists the refusals.
#[test]
fn packs_with_only_refused_rows_report_them() {
    let p = image(Arch::X86_64, &FOO_CALLER, "fake.dll!Foo");
    let text = rows(&["proto Foo int Foo(int a)"]);
    let a = Analysis::compute_with(&p, Arc::new(packs(&[&text])));
    assert_eq!(a.pack_imports.proto("fake.dll!Foo"), None);
    assert_eq!(
        pack_imports_tsv(&a.pack_imports, &p, &a.packs),
        "# pack imports: 0 proto rows, 0 match an import of this program; 1 refused\nline\trefused\nplat.borer:3\tno <module>!<name> before the prototype\n# showing 1 of 1\n"
    );
    let a = Analysis::compute_with(&p, Arc::new(packs(&[])));
    assert_eq!(pack_imports_tsv(&a.pack_imports, &p, &a.packs), "");
}

/// Rows past [`ROWS_MAX`] are refused unread, and the report lists the
/// first sixteen refused lines of however many.
#[test]
fn rows_past_the_cap_are_refused_and_counted() {
    let many: Vec<String> = (0..=ROWS_MAX)
        .map(|i| format!("proto fake.dll!f{i} int f(void)"))
        .collect();
    let many: Vec<&str> = many.iter().map(String::as_str).collect();
    let p = image(Arch::X86_64, &FOO_CALLER, "fake.dll!Foo");
    let a = Analysis::compute_with(&p, Arc::new(packs(&[&rows(&many)])));
    assert_eq!(refused(&a), [(ROWS_MAX + 3, Refusal::PastRowCap)]);
    assert!(pack_imports_tsv(&a.pack_imports, &p, &a.packs).ends_with("\n# showing 1 of 1\n"));
    let bad = vec!["proto Foo int Foo(void)"; 17];
    let a = Analysis::compute_with(&p, Arc::new(packs(&[&rows(&bad)])));
    assert_eq!(a.pack_imports.refused.kept.len(), 16);
    assert_eq!(a.pack_imports.refused.total, 17);
    assert!(pack_imports_tsv(&a.pack_imports, &p, &a.packs).ends_with("\n# showing 16 of 17\n"));
}

/// A prototype the project states at the slot wins over the pack's row,
/// and a row for another module's import of the name applies to nothing.
#[test]
fn the_project_wins_and_another_module_s_row_applies_to_nothing() {
    let p = image(Arch::X86_64, &FOO_CALLER, "fake.dll!Foo");
    let row = rows(&["proto fake.dll!Foo int Foo(int a)"]);
    let a = Analysis::compute_with(&p, Arc::new(packs(&[&row])));
    let mut o = Overlay::default();
    o.prototypes
        .insert(SLOT, Proto::parse("int Foo(void)").expect("reads"));
    let listed = calls_tsv(&p, &a, &o, "Foo").expect("calls reads");
    assert!(listed.contains(" Foo()\n"), "{listed}");
    let other = rows(&["proto other.dll!Foo int Foo(const BAR *b)"]);
    let (a, text) = text(&p, packs(&[&other]), &Overlay::default());
    assert_eq!(a.pack_imports.rows, 1);
    assert_eq!(
        pack_imports_tsv(&a.pack_imports, &p, &a.packs),
        "# pack imports: 1 proto rows, 0 match an import of this program; 0 refused\n"
    );
    assert!(!text.contains("BAR"), "{text}");
}

/// An ELF import names no module, so no row applies, and the report says
/// so.
#[test]
fn no_row_applies_to_an_elf_import() {
    let mut p = image(Arch::X86_64, &FOO_CALLER, "Foo");
    p.format = BinaryFormat::Elf;
    let row = rows(&["proto fake.dll!Foo int Foo(int a)"]);
    let a = Analysis::compute_with(&p, Arc::new(packs(&[&row])));
    assert_eq!(a.pack_imports.proto("Foo"), None);
    assert_eq!(
        pack_imports_tsv(&a.pack_imports, &p, &a.packs),
        "# pack imports: 1 proto rows, 0 match an import of this program; 0 refused\n# imports of this format name no module, so no [imports] row applies\n"
    );
}

/// Two fits over the same program and packs agree, and so do their
/// reports.
#[test]
fn fitting_twice_gives_the_same_bytes() {
    let p = image(Arch::X86_64, &FOO_CALLER, "fake.dll!Foo");
    let text = rows(&[
        "proto fake.dll!Foo int Foo(int a)",
        "proto fake.dll!Foo int Foo(void)",
        "proto Foo int Foo(void)",
    ]);
    let packs = packs(&[&text, &text]);
    let first = PackImports::fit(&p, &packs);
    let second = PackImports::fit(&p, &packs);
    assert_eq!(first, second);
    assert_eq!(
        pack_imports_tsv(&first, &p, &packs),
        pack_imports_tsv(&second, &p, &packs)
    );
}

/// Builds a PE-shaped image whose code at [`ENTRY`] is `caller`, padded
/// with `int3` to 0x401020, then each of `thunks` padded to the next 0x10,
/// importing `fake.dll!Foo` at [`SLOT`].
///
/// # Arguments
///
/// * `arch` - [`Arch::X86`] or [`Arch::X86_64`].
/// * `caller` - The calling function's bytes, under 0x20 of them.
/// * `thunks` - Each thunk's bytes, under 0x10 of them.
fn thunked(arch: Arch, caller: &[u8], thunks: &[&[u8]]) -> Program {
    let mut code = caller.to_vec();
    code.resize(0x20, 0xcc);
    for t in thunks {
        code.extend_from_slice(t);
        code.resize(code.len().next_multiple_of(0x10), 0xcc);
    }
    image(arch, &code, "fake.dll!Foo")
}

/// `jmp [0x402000]` on 32-bit x86, a thunk of the import at [`SLOT`].
const X86_THUNK: [u8; 6] = [0xff, 0x25, 0x00, 0x20, 0x40, 0x00];

/// A prototype the project states at an import's thunk is the import's,
/// at a call through the thunk and at a call through the slot alike, and
/// wins over the pack's row for it.
///
/// `push 2; push 1; call [slot]; push 4; push 3; call thunk; mov
/// eax,[esp+4]; ret` on 32-bit x86, the pack stating `int __cdecl Foo(int
/// a)` and the project `int __stdcall Foo(int a, int b)` at the thunk:
/// each call passes two words and pops them, so the function returns its
/// own first argument. Read by the pack's row, neither call would pop and
/// the function would return the 1 pushed first.
#[test]
fn a_prototype_at_the_thunk_is_the_import_s_at_both_call_shapes() {
    let caller = [
        0x6a, 0x02, // ASM: push 2
        0x6a, 0x01, // ASM: push 1
        0xff, 0x15, 0x00, 0x20, 0x40, 0x00, // ASM: call [0x402000]
        0x6a, 0x04, // ASM: push 4
        0x6a, 0x03, // ASM: push 3
        0xe8, 0x0d, 0x00, 0x00, 0x00, // ASM: call 0x401020
        0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
        0xc3, // ASM: ret
    ];
    let p = thunked(Arch::X86, &caller, &[&X86_THUNK[..]]);
    let row = rows(&["proto fake.dll!Foo int __cdecl Foo(int a)"]);
    let mut o = Overlay::default();
    o.prototypes.insert(
        0x40_1020,
        Proto::parse("int __stdcall Foo(int a, int b)").expect("reads"),
    );
    let (_, text) = text(&p, packs(&[&row]), &o);
    for line in [
        "extern int Foo(int a, int b);",
        "Foo(1, 2);",
        "Foo(3, 4);",
        "return a1;",
    ] {
        assert!(text.lines().any(|l| l == line), "{line}\n{text}");
    }
    assert!(!text.contains("extern int Foo(int a);"), "{text}");
}

/// Two thunks of one import stating different prototypes state nothing
/// for it, and the pack's row for it is not read either.
///
/// `sub rsp,0x28; mov ecx,1; call [slot]; call thunk1; call thunk2; add
/// rsp,0x28; ret` on x86-64, the thunks stating `int Foo(void)` and `int
/// Foo(int a, int b, int c)`, the pack `int Foo(void)`: the text is the
/// one nothing states, which passes the register set. Read by the first
/// thunk's prototype or the pack's row, every call would pass nothing.
#[test]
fn thunks_that_disagree_state_nothing_for_their_import() {
    let (stated, bare) = two_thunks(
        ["int Foo(void)", "int Foo(int a, int b, int c)"],
        &["proto fake.dll!Foo int Foo(void)"],
    );
    assert!(bare.contains("Foo(1"), "{bare}");
    assert!(!stated.contains("extern "), "{stated}");
    assert_eq!(stated, bare);
}

/// Returns the text of the caller in
/// [`thunks_that_disagree_state_nothing_for_their_import`] with `protos`
/// stated at its two thunks and the pack `rows`, and its text with nothing
/// stated.
///
/// # Arguments
///
/// * `protos` - The prototypes at the first thunk, 0x401020, and the
///   second, 0x401030.
/// * `stated` - The pack's rows.
fn two_thunks(protos: [&str; 2], stated: &[&str]) -> (String, String) {
    let caller = [
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
        0xb9, 0x01, 0x00, 0x00, 0x00, // ASM: mov ecx,1
        0xff, 0x15, 0xf1, 0x0f, 0x00, 0x00, // ASM: call [rip+0xff1]
        0xe8, 0x0c, 0x00, 0x00, 0x00, // ASM: call 0x401020
        0xe8, 0x17, 0x00, 0x00, 0x00, // ASM: call 0x401030
        0x48, 0x83, 0xc4, 0x28, // ASM: add rsp,0x28
        0xc3, // ASM: ret
    ];
    let first = [0xff, 0x25, 0xda, 0x0f, 0x00, 0x00]; // ASM: jmp [rip+0xfda]
    let second = [0xff, 0x25, 0xca, 0x0f, 0x00, 0x00]; // ASM: jmp [rip+0xfca]
    let p = thunked(Arch::X86_64, &caller, &[&first[..], &second[..]]);
    let mut o = Overlay::default();
    for (at, proto) in [0x40_1020, 0x40_1030].into_iter().zip(protos) {
        o.prototypes.insert(at, Proto::parse(proto).expect("reads"));
    }
    let (_, text_stated) = text(&p, packs(&[&rows(stated)]), &o);
    let (_, bare) = text(&p, packs(&[]), &Overlay::default());
    (text_stated, bare)
}

/// Two thunks whose prototypes differ only in parameter names state the
/// same call, and the unit names the parameter as the lower thunk does.
///
/// `push 1; call [slot]; push 2; call thunk1; push 3; call thunk2; add
/// esp,12; ret` on 32-bit x86, the thunks stating `int __cdecl Foo(int
/// a)` and `int __cdecl Foo(int b)`.
#[test]
fn thunks_that_differ_in_names_only_agree() {
    let caller = [
        0x6a, 0x01, // ASM: push 1
        0xff, 0x15, 0x00, 0x20, 0x40, 0x00, // ASM: call [0x402000]
        0x6a, 0x02, // ASM: push 2
        0xe8, 0x11, 0x00, 0x00, 0x00, // ASM: call 0x401020
        0x6a, 0x03, // ASM: push 3
        0xe8, 0x1a, 0x00, 0x00, 0x00, // ASM: call 0x401030
        0x83, 0xc4, 0x0c, // ASM: add esp,12
        0xc3, // ASM: ret
    ];
    let p = thunked(Arch::X86, &caller, &[&X86_THUNK[..], &X86_THUNK[..]]);
    let mut o = Overlay::default();
    for (at, proto) in [
        (0x40_1020, "int __cdecl Foo(int a)"),
        (0x40_1030, "int __cdecl Foo(int b)"),
    ] {
        o.prototypes.insert(at, Proto::parse(proto).expect("reads"));
    }
    let (_, text) = text(&p, packs(&[]), &o);
    for line in [
        "extern int Foo(int a);",
        "Foo(1);",
        "Foo(2);",
        "return Foo(3);",
    ] {
        assert!(text.lines().any(|l| l == line), "{line}\n{text}");
    }
}

/// A convention one thunk states and the other leaves out differs: the
/// two state nothing.
#[test]
fn a_stated_convention_against_an_omitted_one_differs() {
    let (stated, bare) = two_thunks(["int __stdcall Foo(int a)", "int Foo(int a)"], &[]);
    assert!(!stated.contains("extern "), "{stated}");
    assert_eq!(stated, bare);
}

/// An edit of the prototype at an import's thunk lets go of the text of a
/// caller that calls through the slot and never names the thunk.
///
/// The caller is `sub rsp,0x28; mov ecx,1; call [slot]; add rsp,0x28;
/// ret` on x86-64; an exported function at 0x401030 calls the thunk, so
/// the thunk is a function of the program.
#[test]
fn an_edit_at_the_thunk_reaches_a_caller_through_the_slot() {
    use borer_engine::analysis::edit::{Edit, Force, commit, plan};
    let caller = [
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
        0xb9, 0x01, 0x00, 0x00, 0x00, // ASM: mov ecx,1
        0xff, 0x15, 0xf1, 0x0f, 0x00, 0x00, // ASM: call [rip+0xff1]
        0x48, 0x83, 0xc4, 0x28, // ASM: add rsp,0x28
        0xc3, // ASM: ret
    ];
    let thunk = [0xff, 0x25, 0xda, 0x0f, 0x00, 0x00]; // ASM: jmp [rip+0xfda]
    let other = [
        0x48, 0x83, 0xec, 0x28, // ASM: sub rsp,0x28
        0xe8, 0xe7, 0xff, 0xff, 0xff, // ASM: call 0x401020
        0x48, 0x83, 0xc4, 0x28, // ASM: add rsp,0x28
        0xc3, // ASM: ret
    ];
    let mut p = thunked(Arch::X86_64, &caller, &[&thunk[..], &other[..]]);
    p.symbols.push(Symbol {
        name: "other".to_owned(),
        addr: 0x40_1030,
        kind: SymbolKind::Export,
    });
    let a = Analysis::compute(&p);
    let mut o = Overlay::default();
    let before = decompile(&p, &a, &o, ENTRY).expect("decompiles");
    assert!(!before.contains("extern "), "{before}");
    let edits = [Edit::Proto {
        entry: 0x40_1020,
        proto: Proto::parse("int Foo(int a)").expect("reads"),
    }];
    let made = plan(&p, &a, &o, &edits, Force::Refuse).expect("planned");
    commit(&p, &a, &mut o, &made).expect("committed");
    let after = decompile(&p, &a, &o, ENTRY).expect("decompiles");
    assert!(after.contains("\nextern int Foo(int a);\n"), "{after}");
}

/// On ARM32 a prototype stated at a thunk sets the call's arity only when
/// every parameter is one word.
///
/// One that is not reads as nothing stated: the call reads registers by
/// parameter position, which a 64-bit value would put off by a register
/// pair.
///
/// `push {lr}; movs r0,#5; movs r1,#0; movs r2,#0; movs r3,#7; bl thunk;
/// pop {pc}` in Thumb, the thunk loading `pc` from the slot.
#[test]
fn a_prototype_of_a_wide_value_states_nothing_on_arm32() {
    use borer_engine::isa::a32::{Mode, Modes};
    use borer_engine::program::Section;
    let halves = [
        0xb500, // ASM: push {lr}
        0x2005, // ASM: movs r0,#5
        0x2100, // ASM: movs r1,#0
        0x2200, // ASM: movs r2,#0
        0x2307, // ASM: movs r3,#7
        0xf000, 0xf809, // ASM: bl 0x10020
        0xbd00, // ASM: pop {pc}
        0xbf00, 0xbf00, 0xbf00, 0xbf00, 0xbf00, 0xbf00, 0xbf00, 0xbf00, // ASM: nop
        0xf242, 0x0c00, // ASM: movw r12,#0x2000
        0xf2c0, 0x0c01, // ASM: movt r12,#0x1
        0xf8dc, 0xf000u16, // ASM: ldr.w pc,[r12]
    ];
    let mut bytes: Vec<u8> = halves.iter().flat_map(|h| h.to_le_bytes()).collect();
    bytes.resize(0x2004, 0);
    let mut p = Program::raw(
        bytes,
        Arch::Arm,
        0x8000,
        Some(0x1_0000),
        vec![
            Section::mapped(".text", 0x1_0000, 0, 0x1000, false, true),
            Section::mapped(".idata", 0x1_2000, 0x2000, 4, false, false),
        ],
    );
    p.format = BinaryFormat::Pe;
    p.modes = Modes::from_marks(vec![(0x1_0000, Mode::Thumb)]);
    p.symbols = vec![Symbol {
        name: "fake.dll!Foo".to_owned(),
        addr: 0x1_2000,
        kind: SymbolKind::Import,
    }];
    let a = Analysis::compute(&p);
    let at_thunk = |proto: Option<&str>| {
        let mut o = Overlay::default();
        if let Some(text) = proto {
            o.prototypes
                .insert(0x1_0020, Proto::parse(text).expect("reads"));
        }
        decompile(&p, &a, &o, 0x1_0000).expect("decompiles")
    };
    let bare = at_thunk(None);
    let one = at_thunk(Some("int Foo(int a)"));
    assert!(one.contains("Foo(5)"), "{one}");
    assert!(!bare.contains("Foo(5)"), "{bare}");
    assert_eq!(at_thunk(Some("int Foo(int a, int64_t b)")), bare);
}

/// `push 2; push 1; call [slot]; add esp,8; mov eax,[esp+4]; ret` on
/// 32-bit x86: the caller pops the two words it pushed.
const CLEANED: [u8; 18] = [
    0x6a, 0x02, // ASM: push 2
    0x6a, 0x01, // ASM: push 1
    0xff, 0x15, 0x00, 0x20, 0x40, 0x00, // ASM: call [0x402000]
    0x83, 0xc4, 0x08, // ASM: add esp,8
    0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
    0xc3, // ASM: ret
];

/// Returns the text and the checked header of the entry of `code`, which
/// calls `fake.dll!Foo`, with `proto` stated for the import by a pack row
/// and, separately, by the project at the slot.
///
/// # Arguments
///
/// * `code` - The 32-bit x86 caller.
/// * `proto` - The prototype, as C.
fn stated_both_ways(code: &[u8], proto: &str) -> [(String, String); 2] {
    let p = image(Arch::X86, code, "fake.dll!Foo");
    let row = rows(&[&format!("proto fake.dll!Foo {proto}")]);
    let by_pack = Analysis::compute_with(&p, Arc::new(packs(&[&row])));
    let mut stating = Overlay::default();
    stating
        .prototypes
        .insert(SLOT, Proto::parse(proto).expect("reads"));
    let by_project = Analysis::compute(&p);
    [(by_pack, Overlay::default()), (by_project, stating)].map(|(a, o)| {
        (
            decompile(&p, &a, &o, ENTRY).expect("decompiles"),
            checked_header(&p, &a, &o, ENTRY).expect("checks"),
        )
    })
}

/// A stated `__stdcall` the code contradicts gives way to the code.
///
/// The caller cleans up the words after the call itself, so the function
/// returns its own first argument, as the code's stack says, and the call
/// says the declaration is contradicted, so its block claims no agreement
/// with the binary. Read as stated, the callee would pop the words the caller then
/// pops again, and the function would return its third argument.
#[test]
fn a_stated_pop_the_cleanup_contradicts_gives_way_to_the_code() {
    for (text, header) in stated_both_ways(&CLEANED, "int __stdcall Foo(int a, int b)") {
        assert!(text.contains("\nreturn a1;\n"), "{text}");
        assert!(header.contains("declaration contradicted"), "{header}");
    }
}

/// A callee-pops row whose parameters are all sized words and whose pop
/// the code contradicts is marked; one passing a structure by value, whose
/// size borer does not know, states no pop and is not.
///
/// `push 2; push 1; call [slot]; mov eax,[esp+4]; ret` on 32-bit x86: the
/// `ret` shows the callee popped 8 bytes. `int __stdcall Foo(int a)` says
/// 4; `int __stdcall Foo(S s)` with the 12-byte `S` says nothing.
#[test]
fn only_a_sized_pop_is_contradicted() {
    let p = image(Arch::X86, &TWO_PUSHES, "fake.dll!Foo");
    let o = twelve_byte_s();
    let header = |proto: &str| {
        let row = rows(&[&format!("proto fake.dll!Foo {proto}")]);
        let a = Analysis::compute_with(&p, Arc::new(packs(&[&row])));
        checked_header(&p, &a, &o, ENTRY).expect("checks")
    };
    let sized = header("int __stdcall Foo(int a)");
    assert!(sized.contains("declaration contradicted"), "{sized}");
    let unsized_ = header("int __stdcall Foo(S s)");
    assert!(!unsized_.contains("contradicted"), "{unsized_}");
}

/// A stated convention the code agrees with is not contradicted: a
/// `__cdecl` whose caller cleans up, and a `__stdcall` whose caller does
/// not, both return the function's first argument with no mark.
#[test]
fn a_stated_pop_the_code_agrees_with_stands() {
    for (code, proto) in [
        (&CLEANED[..], "int __cdecl Foo(int a, int b)"),
        (&TWO_PUSHES[..], "int __stdcall Foo(int a, int b)"),
    ] {
        for (text, header) in stated_both_ways(code, proto) {
            assert!(text.contains("\nreturn a1;\n"), "{text}");
            assert!(!header.contains("contradicted"), "{header}");
        }
    }
}

/// Returns the checked header of the entry of `code`, which calls
/// `fake.dll!Foo` at [`SLOT`] and `fake.dll!Bar` at the next slot, with
/// the pack rows `stated`.
///
/// # Arguments
///
/// * `code` - The 32-bit x86 caller.
/// * `stated` - The `proto` rows.
fn two_imports_header(code: &[u8], stated: &[&str]) -> String {
    let mut p = image(Arch::X86, code, "fake.dll!Foo");
    p.symbols.push(Symbol {
        name: "fake.dll!Bar".to_owned(),
        addr: SLOT + 4,
        kind: SymbolKind::Import,
    });
    let a = Analysis::compute_with(&p, Arc::new(packs(&[&rows(stated)])));
    checked_header(&p, &a, &Overlay::default(), ENTRY).expect("checks")
}

/// A truthful stated pop is not blamed for another stated call's wrong
/// one.
///
/// `push 1; call [Foo]; push 2; call [Bar]; ret`, where `Foo` is
/// stated `__stdcall` of one `int` and pops it, and `Bar` is stated
/// `__stdcall` of two but pops one word, as the `ret` shows. The stack at
/// the `ret` rests on both stated pops, so no call is marked.
#[test]
fn a_stated_pop_is_not_blamed_for_a_later_stated_call() {
    let code = [
        0x6a, 0x01, // ASM: push 1
        0xff, 0x15, 0x00, 0x20, 0x40, 0x00, // ASM: call [0x402000]
        0x6a, 0x02, // ASM: push 2
        0xff, 0x15, 0x04, 0x20, 0x40, 0x00, // ASM: call [0x402004]
        0xc3, // ASM: ret
    ];
    let header = two_imports_header(
        &code,
        &[
            "proto fake.dll!Foo int __stdcall Foo(int a)",
            "proto fake.dll!Bar int __stdcall Bar(int a, int b)",
        ],
    );
    assert!(!header.contains("contradicted"), "{header}");
}

/// A truthful stated pop is not blamed for an earlier call whose pop was
/// guessed.
///
/// `push 1; call [Bar]; ` 47 `nop`s `; push 2; call [Foo];
/// add esp,4; ret`, gcc's deferred cleanup of `Bar`'s word. `Bar` states
/// nothing and the `ret` lies past what the code after it is followed for,
/// so its pop is guessed as its pushed word; `Foo` is stated `__stdcall`
/// of one `int` and pops it. The stack at the `ret` rests on the guess, so
/// no call is marked.
#[test]
fn a_stated_pop_is_not_blamed_for_an_earlier_guessed_call() {
    let mut code = vec![
        0x6a, 0x01, // ASM: push 1
        0xff, 0x15, 0x04, 0x20, 0x40, 0x00, // ASM: call [0x402004]
    ];
    code.extend([0x90; 47]); // ASM: nop
    code.extend([
        0x6a, 0x02, // ASM: push 2
        0xff, 0x15, 0x00, 0x20, 0x40, 0x00, // ASM: call [0x402000]
        0x83, 0xc4, 0x04, // ASM: add esp,4
        0xc3, // ASM: ret
    ]);
    let header = two_imports_header(&code, &["proto fake.dll!Foo int __stdcall Foo(int a)"]);
    assert!(!header.contains("contradicted"), "{header}");
}
