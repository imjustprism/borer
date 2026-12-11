//! Import prototypes a pack states, on PE-shaped images whose code calls
//! an import through its address-table slot.

#![expect(
    clippy::missing_panics_doc,
    clippy::expect_used,
    reason = "assertions are the point of a test"
)]

use std::sync::Arc;

use borer_engine::analysis::decompile::decompile;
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

/// A struct a row passes by value counts one stack word, as it does for a
/// prototype `set_type` states and an SDK row: its size is not read.
///
/// So the 12-byte `S` makes the callee pop 4 of the 8 bytes pushed, and
/// the function reads its return address where its first argument is.
/// This pins today's behaviour; counting a struct by its size is a
/// separate fix.
#[test]
fn a_struct_passed_by_value_counts_one_word() {
    let p = image(Arch::X86, &TWO_PUSHES, "fake.dll!Foo");
    let mut o = Overlay::default();
    o.types.insert(
        "S".to_owned(),
        UserType::Struct(UserStruct {
            size: 12,
            fields: std::collections::BTreeMap::new(),
        }),
    );
    let row = rows(&["proto fake.dll!Foo int __stdcall Foo(S s)"]);
    let (_, text) = text(&p, packs(&[&row]), &o);
    assert_eq!(
        text,
        "// sub_401000 @ 0x401000: 5 instructions, 2 blocks\n// signature: uint32_t sub_401000()\nuint32_t retaddr;\n\nFoo(1);\nreturn retaddr;\n"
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
    ]);
    let p = image(Arch::X86_64, &FOO_CALLER, "fake.dll!Foo");
    let a = Analysis::compute_with(&p, Arc::new(packs(&[&text])));
    let why = refused(&a);
    assert_eq!(why.len(), 8, "{why:?}");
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
    assert_eq!(calls(&p, &a, "Foo"), ["Foo(1)"]);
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
