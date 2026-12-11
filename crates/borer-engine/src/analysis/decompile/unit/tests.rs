//! Tests of the translation-unit closure.

use super::{
    ALIASES_MAX, Caller, Declared, Index, Item, call_arities, code_of, declarable, declare_globals,
    implementation_named, library_items, own_prototype, param, parse_proto, plain_type,
    platform_declarations, undeclared_words, words,
};

/// A parameter whose last character outside a name is wider than a byte
/// is read without slicing inside that character.
///
/// # Panics
///
/// When the parameter panics or is read otherwise.
#[test]
fn a_parameter_ending_in_a_wide_character_is_read() {
    assert!(param("int \u{15c}").1.is_none());
    assert!(param("char \u{15c}x").1.is_some());
}

/// A global the code names undeclared is declared after the text's own
/// declarations; one only a literal spells is not, nor one declared.
///
/// A data symbol named by its address alone stays undeclared, since
/// the file would hoist the declaration above every body.
///
/// # Panics
///
/// When a declaration is written or left out otherwise.
#[test]
fn a_named_global_is_declared() {
    let text = "// f @ 0x10\nuint64_t var1;\nuint32_t g32_10; // @ 0x10\n\nvar1 = &g64_3000;\nputs(\"g64_4000\");\nreturn g32_10;\n";
    assert_eq!(
        declare_globals(text, &undeclared_words(text)),
        "// f @ 0x10\nuint64_t var1;\nuint64_t g64_3000; // @ 0x3000\nuint32_t g32_10; // @ 0x10\n\nvar1 = &g64_3000;\nputs(\"g64_4000\");\nreturn g32_10;\n"
    );
    let named = "// f @ 0x10\nuint64_t var1;\n\nvar1 = (uintptr_t)&handlers;\nreturn var1;\n";
    assert_eq!(declare_globals(named, &undeclared_words(named)), named);
}

/// A parameter, a local, a keyword or a name C's headers define is
/// never declared for the binary.
///
/// Nor is a name both a function and a data symbol bear.
///
/// # Panics
///
/// When a name is declarable otherwise.
#[test]
fn names_c_or_the_text_owns_are_not_declared() {
    let text = "// f @ 0x10\n// signature: uint32_t f(uint32_t count)\nuint32_t lock;\n\nreturn count + lock + NULL + other;\n";
    assert_eq!(undeclared_words(text), ["return", "NULL", "other"]);
    let ix = Index {
        functions: BTreeMap::from([("tick".to_owned(), 0x1000)]),
        data: BTreeMap::from([("tick".to_owned(), 0x4000), ("handlers".to_owned(), 0x4010)]),
        ..Index::default()
    };
    for name in [
        "tick",
        "NULL",
        "while",
        "memcpy",
        "INT32_MAX",
        "size_t",
        "EXIT_FAILURE",
        "inline",
        "bool",
        "true",
        "static_assert",
        "_Bool",
    ] {
        assert!(!declarable(name, &ix), "{name}");
    }
    assert!(declarable("handlers", &ix));
    assert!(declarable("other", &ix));
    let block = "// f @ 0x10\n// signature: void f(void)\n\nif (g()) {\n  uint32_t inner, *p;\n  inner = h(p);\n}\nreturn;\n";
    assert_eq!(undeclared_words(block), ["if", "g", "h", "return"]);
}

/// A text's undeclared words leave out each name a declaration line
/// states, and twenty thousand calls to as many declared functions
/// leave out every one of them, read in one pass.
///
/// # Panics
///
/// When a declared name is kept or an undeclared one lost.
#[test]
fn undeclared_words_leave_out_the_declared_names() {
    let small = "// f @ 0x10\nextern uint32_t g(uint32_t a1);\nuint8_t buf[4]; // @ 0x4000\n\nreturn g(h(buf[0]));\n";
    assert_eq!(undeclared_words(small), ["return", "h"]);
    let mut big = String::from("// f @ 0x10\n");
    for i in 0..20_000 {
        big.push_str(&format!("extern void sub_{i:x}(void);\n"));
    }
    big.push('\n');
    for i in 0..20_000 {
        big.push_str(&format!("sub_{i:x}();\n"));
    }
    big.push_str("other();\n");
    assert_eq!(undeclared_words(&big), ["other"]);
}
use crate::analysis::decompile::cir;
use crate::program::BinaryFormat;
use std::collections::BTreeMap;

/// A text's identifiers leave out comments, literals and members.
///
/// # Panics
///
/// When a word is missing or one of those is read as a word.
#[test]
fn words_skip_comments_literals_and_members() {
    let text = "// signature: uint64_t f(uint64_t a1)\n\
                uint64_t g; // @ 0x10 h_hidden\n\
                return h_is_odd(a1 - 1) + p->op_add + s.op_sub + puts(\"op_mul(\");\n";
    assert_eq!(
        words(text),
        [
            "uint64_t", "g", "return", "h_is_odd", "a1", "p", "s", "puts"
        ]
    );
    assert_eq!(code_of("x = \"//\"; // c"), "x = \"//\"; ");
}

/// A signature reads into a prototype that prints back as written,
/// and one that does not name the function is refused.
///
/// # Panics
///
/// When a prototype is misread.
#[test]
fn a_signature_reads_into_a_prototype() {
    let p = parse_proto("uint32_t op_add(uint64_t a1, const char *s)", "op_add").unwrap();
    assert_eq!(p.params.len(), 2);
    let mut out = String::new();
    cir::print_items(&[Item::Extern(p)], &mut out);
    assert_eq!(out, "extern uint32_t op_add(uint64_t a1, const char *s);\n");
    let p = parse_proto("char *f(void)", "f").unwrap();
    assert!(p.params.is_empty());
    let mut out = String::new();
    cir::print_items(&[Item::Extern(p)], &mut out);
    assert_eq!(out, "extern char *f(void);\n");
    assert!(parse_proto("uint64_t (*)(uint64_t)", "f").is_none());
    assert!(parse_proto("uint64_t xf(uint64_t)", "f").is_none());
    assert!(plain_type("const char *") && plain_type("uint64_t"));
    assert!(!plain_type("HANDLE") && !plain_type("FILE *"));
}

/// A signature naming two parameters alike keeps their types only.
///
/// # Panics
///
/// When a name survives.
#[test]
fn a_signature_with_a_repeated_name_loses_its_names() {
    let p = parse_proto("char *f(void *d, size_t n, void *d)", "f").unwrap();
    let mut out = String::new();
    cir::print_items(&[Item::Extern(p)], &mut out);
    assert_eq!(out, "extern char *f(void *, size_t, void *);\n");
}

/// A name the C implementation declares is recognized: a standard
/// function, a reserved name and one the type library knows.
///
/// # Panics
///
/// When one is missed or a program's own name is taken for one.
#[test]
fn the_implementation_s_names_are_recognized() {
    for name in ["_exit", "exit", "sqrt", "__scrt_fastfail", "strlen"] {
        assert!(implementation_named(name, BinaryFormat::Pe), "{name}");
    }
    for name in ["h_is_odd", "op_add", "sub_401000"] {
        assert!(!implementation_named(name, BinaryFormat::Elf), "{name}");
    }
}

/// The C library's `stderr` a text reads is declared with the type
/// the headers give it, and `FILE` before it, the signature's use of
/// `FILE` counted; a PE's library names no such object.
///
/// # Panics
///
/// When a declaration is missing or made for the wrong platform.
#[test]
fn the_library_s_data_and_types_are_declared() {
    let mut ix = Index::default();
    ix.data.insert("stderr".to_owned(), 0x4040);
    let text = "// signature: int f(FILE *s, time_t t)\n\
                \n\
                fputs(\"x\", *(uint64_t*)&stderr);\n";
    let mut out = String::new();
    let items = library_items(
        text,
        BinaryFormat::Elf,
        &BTreeMap::new(),
        &ix,
        "f",
        &mut BTreeMap::new(),
    );
    cir::print_items(&items, &mut out);
    assert_eq!(
        out,
        "#define FILE struct _IO_FILE\n#define time_t long\nextern FILE* stderr;\n"
    );
    assert!(
        library_items(
            text,
            BinaryFormat::Pe,
            &BTreeMap::new(),
            &ix,
            "f",
            &mut BTreeMap::new()
        )
        .is_empty()
    );
}

/// A constant the type library names in the text is defined by its
/// value on the binary's platform, and `nullptr` for a C before C23.
///
/// # Panics
///
/// When a constant is left undefined or given the other platform's
/// value.
#[test]
fn the_library_s_constants_are_defined() {
    let text = "// signature: int f(char *a1)\n\
                \n\
                if (a1 == nullptr) {\n  signal(SIGALRM, 0);\n}\n\
                return open(a1, O_RDWR);\n";
    let mut out = String::new();
    let items = library_items(
        text,
        BinaryFormat::Elf,
        &BTreeMap::new(),
        &Index::default(),
        "f",
        &mut BTreeMap::new(),
    );
    cir::print_items(&items, &mut out);
    assert_eq!(
        out,
        "#define nullptr ((void *)0)\n#define SIGALRM 14\n#define O_RDWR 2\n"
    );
}

/// A typedef the debug information states is defined where the text
/// spells a type with it.
///
/// So is each typedef its definition names; a word that names a
/// variable or a tag is no type, a standard header's type keeps the
/// header's definition, and an enumeration is an `int`.
///
/// # Panics
///
/// When a typedef is left undefined or a variable's name is defined.
#[test]
fn the_debug_typedefs_a_text_spells_are_defined() {
    let typedefs: BTreeMap<String, String> = [
        ("z_streamp", "z_stream *"),
        ("z_stream", "struct z_stream_s"),
        ("z_stream_s", "int"),
        ("uLong", "unsigned long"),
        ("buffer", "int"),
        ("size_t", "long unsigned int"),
        ("code_t", "enum code_e"),
    ]
    .into_iter()
    .map(|(n, t)| (n.to_owned(), t.to_owned()))
    .collect();
    let text = "// signature: code_t f(z_streamp strm, char *buffer, size_t n)\n\
                uLong var1;\n\
                \n\
                var1 = buffer[0];\n";
    let mut out = String::new();
    let items = library_items(
        text,
        BinaryFormat::Elf,
        &typedefs,
        &Index::default(),
        "f",
        &mut BTreeMap::new(),
    );
    cir::print_items(&items, &mut out);
    assert_eq!(
        out,
        "#define code_t int\n#define z_streamp z_stream *\n#define z_stream struct z_stream_s\n#define uLong unsigned long\n"
    );
}

/// A Linux text's read through `fs` declares the thread block's
/// address `fs` stands for; a PE's has no such convention.
///
/// # Panics
///
/// When the block is left undeclared or declared for a PE.
#[test]
fn the_thread_block_is_declared_on_linux() {
    let text = "// signature: uint64_t f(void)\n\
                \n\
                return *(uint64_t*)(fs + 0x28);\n";
    let mut out = String::new();
    let items = library_items(
        text,
        BinaryFormat::Elf,
        &BTreeMap::new(),
        &Index::default(),
        "f",
        &mut BTreeMap::new(),
    );
    cir::print_items(&items, &mut out);
    assert_eq!(out, "#define fs (*(uint64_t __seg_fs *)0)\n");
    assert!(
        library_items(
            text,
            BinaryFormat::Pe,
            &BTreeMap::new(),
            &Index::default(),
            "f",
            &mut BTreeMap::new()
        )
        .is_empty()
    );
}

/// A call's arguments are counted at its own depth.
///
/// # Panics
///
/// When a count is wrong.
#[test]
fn a_call_counts_its_arguments() {
    let text = "x = f(g(a, b), c) + f() + p->f(a);\n";
    assert_eq!(call_arities(text, "f"), [2, 0]);
}

/// A callee is declared by its own signature, and every way the text
/// contradicts it is told.
///
/// A variable list takes any further arguments, a type the text cannot
/// spell declares nothing, and a C library type name is defined first.
/// A POSIX function the text calls is declared as the type library
/// states it.
///
/// # Panics
///
/// When a declaration is written, left out or noted otherwise.
#[test]
fn callees_are_declared_by_their_own_signatures() {
    let text = "x = sub_1(a1, a2);\nsub_1(x, 0);\nreturn dcgettext(NULL, \"a\", 5);\n";
    let decl =
        |text: &str, sig: &str| own_prototype(&Caller::of(text), "sub_1", sig, BinaryFormat::Elf);
    let plain = |d: &str| Some((format!("{d}\n"), Vec::new()));
    let noted = |d: &str, n: &'static str| Some((format!("{d}\n"), vec![n]));
    assert_eq!(
        decl(text, "uint32_t sub_1(uint32_t a1, char *a2)"),
        plain("extern uint32_t sub_1(uint32_t a1, char *a2);")
    );
    assert_eq!(
        decl(text, "uint32_t sub_1(uint32_t a1)"),
        noted(
            "extern uint32_t sub_1(uint32_t a1);",
            "a call passes another argument count than its signature takes"
        )
    );
    assert_eq!(
        decl(text, "uint32_t sub_1(uint32_t a1, ...)"),
        plain("extern uint32_t sub_1(uint32_t a1, ...);")
    );
    assert_eq!(
        decl(text, "uint32_t sub_1(uint32_t a1, char *a2, int a3, ...)").map(|d| d.1),
        Some(vec![
            "a call passes another argument count than its signature takes"
        ])
    );
    assert_eq!(
        decl(text, "void sub_1(uint32_t a1, char *a2)"),
        noted(
            "extern void sub_1(uint32_t a1, char *a2);",
            "the text reads a result its signature does not return"
        )
    );
    assert_eq!(
        decl("sub_1(a1, 0);\n", "void sub_1(uint32_t a1, char *a2)"),
        plain("extern void sub_1(uint32_t a1, char *a2);")
    );
    let declared =
        "extern void sub_2(void);\nextern void *sub_3(uint64_t a1);\nsub_2();\nx = sub_3(a1);\n";
    let elf = BinaryFormat::Elf;
    let declared = Caller::of(declared);
    assert!(own_prototype(&declared, "sub_2", "void sub_2(void)", elf).is_some());
    assert!(own_prototype(&declared, "sub_3", "void *sub_3(uint64_t a1)", elf).is_some());
    assert_eq!(decl(text, "code_t sub_1(uint32_t a1, char *a2)"), None);
    let typed = "#define code_t int\nx = sub_1(a1, a2);\n";
    assert!(decl(typed, "code_t sub_1(uint32_t a1, char *a2)").is_some());
    assert!(decl(text, "uint32_t sub_1(struct node *a1, char *a2)").is_some());
    assert_eq!(
        decl(text, "uint32_t sub_1(FILE *a1, FILE *a2)"),
        plain("#define FILE struct _IO_FILE\nextern uint32_t sub_1(FILE *a1, FILE *a2);")
    );
    let pe = own_prototype(
        &Caller::of(text),
        "sub_1",
        "uint32_t sub_1(FILE *a1, char *a2)",
        BinaryFormat::Pe,
    );
    assert_eq!(pe, None);
    assert_eq!(
        decl(
            text,
            "uint64_t sub_1(uint64_t a1, uint64_t (*a2)(uint64_t))"
        ),
        plain("extern uint64_t sub_1(uint64_t a1, uint64_t (*a2)(uint64_t));")
    );
    let passed = "// signature: uint64_t f(uint64_t a1)\nreturn sub_1(a1, 0);\n";
    assert_eq!(
        decl(passed, "uint32_t sub_1(uint64_t a1, char *a2)").map(|d| d.1),
        Some(vec!["the text returns its result as another type"])
    );
    assert_eq!(
        decl(passed, "uint64_t sub_1(uint64_t a1, char *a2)").map(|d| d.1),
        Some(Vec::new())
    );
    assert_eq!(
        decl("x = sub_1(a1);\n", "void sub_1(uint32_t a1, char *a2)").map(|d| d.1),
        Some(vec![
            "a call passes another argument count than its signature takes",
            "the text reads a result its signature does not return",
        ])
    );
    assert_eq!(
        platform_declarations(text, BinaryFormat::Elf),
        ["extern char *dcgettext(const char *domainname, const char *msgid, int category);"]
    );
    assert!(platform_declarations(text, BinaryFormat::Pe).is_empty());
}

/// A warning claims only what the text shows.
///
/// A call returned with more after it is no result returned as
/// another type, and a call
/// whose value is cast away, dropped by a comma or used as an operand
/// is not counted as a read.
///
/// # Panics
///
/// When a warning is given.
#[test]
fn a_warning_claims_only_what_the_text_shows() {
    let decl = |text: &str, sig: &str| {
        own_prototype(&Caller::of(text), "sub_1", sig, BinaryFormat::Elf).map(|d| d.1)
    };
    assert_eq!(
        decl(
            "// signature: uint64_t f(uint64_t a1)\nreturn sub_1(a1, 0) + 1;\n",
            "uint32_t sub_1(uint64_t a1, char *a2)"
        ),
        Some(Vec::new())
    );
    for discarded in [
        "(void)sub_1(a1, 0);\n",
        "x = (sub_1(a1, 0), 1);\n",
        "y = z + sub_1(a1, 0);\n",
    ] {
        assert_eq!(
            decl(discarded, "void sub_1(uint32_t a1, char *a2)"),
            Some(Vec::new()),
            "{discarded}"
        );
    }
}

/// Returns the items [`library_items`] gives `text`, printed, and the
/// names of the stated declarations it keeps.
///
/// # Arguments
///
/// * `text` - The decompilation, of a function named `f`.
/// * `stated` - Each declaration's name and the type words its stated
///   prototype spells.
///
/// # Panics
///
/// When a name makes no prototype.
fn stated_items(text: &str, stated: &[(&str, Vec<String>)]) -> (String, Vec<String>) {
    let mut decls: BTreeMap<String, Declared> = stated
        .iter()
        .map(|(name, ws)| {
            let proto = parse_proto(&format!("int {name}(void *p)"), name).expect("reads");
            let words = ws.clone();
            let d = Declared {
                proto,
                body: None,
                words,
            };
            ((*name).to_owned(), d)
        })
        .collect();
    let items = library_items(
        text,
        BinaryFormat::Pe,
        &BTreeMap::new(),
        &Index::default(),
        "f",
        &mut decls,
    );
    let mut out = String::new();
    cir::print_items(&items, &mut out);
    (out, decls.into_keys().collect())
}

/// Returns `ws` as owned words.
///
/// # Arguments
///
/// * `ws` - The words.
fn owned(ws: &[&str]) -> Vec<String> {
    ws.iter().map(|w| (*w).to_owned()).collect()
}

/// `int Foo(Foo *p)` is not declared: `#define Foo struct Foo` would
/// rewrite the call to `Foo` too.
///
/// # Panics
///
/// When the alias or the declaration is kept.
#[test]
fn a_type_named_as_its_import_is_not_aliased() {
    let text = "// signature: void f(void)\n\nFoo(1);\n";
    let (out, kept) = stated_items(text, &[("Foo", owned(&["Foo"]))]);
    assert_eq!(out, "");
    assert!(kept.is_empty(), "{kept:?}");
}

/// A type word that is a keyword of a later C standard, `inline *`, is
/// not aliased and its declaration is dropped.
///
/// # Panics
///
/// When the alias or the declaration is kept.
#[test]
fn a_later_keyword_is_not_aliased() {
    let text = "// signature: void f(void)\n\nFoo(1);\n";
    let (out, kept) = stated_items(text, &[("Foo", owned(&["inline"]))]);
    assert_eq!(out, "");
    assert!(kept.is_empty(), "{kept:?}");
}

/// A type word that is the function's own name, `f *`, is not aliased.
///
/// `#define f struct f` would rewrite the unit's own definition. Its
/// declaration is dropped; one needing another word is kept. The text has
/// no signature line, which would otherwise declare `f` itself.
///
/// # Panics
///
/// When the refused alias or declaration is kept, or the other is lost.
#[test]
fn the_function_s_own_name_is_not_aliased() {
    let text = "Foo(1);\nBar(2);\n";
    let (out, kept) = stated_items(text, &[("Foo", owned(&["f"])), ("Bar", owned(&["QUX"]))]);
    assert_eq!(out, "#define QUX struct QUX\n");
    assert_eq!(kept, ["Bar"]);
}

/// `register *` names C89's storage class, which a prototype's parameter
/// may carry but no type is: not aliased, the declaration dropped.
///
/// # Panics
///
/// When the alias or the declaration is kept.
#[test]
fn register_is_not_aliased() {
    let text = "// signature: void f(void)\n\nFoo(1);\n";
    let (out, kept) = stated_items(text, &[("Foo", owned(&["register"]))]);
    assert_eq!(out, "");
    assert!(kept.is_empty(), "{kept:?}");
}

/// A type word the text calls as a function, the C library's `memcpy` or
/// the import `Sleep`, is not aliased; a declaration that needs no such
/// word is kept with its alias.
///
/// # Panics
///
/// When a refused alias or declaration is kept, or the other is lost.
#[test]
fn a_word_the_text_calls_is_not_aliased() {
    let text =
        "// signature: void f(void)\n\nmemcpy(a, b, 4);\nSleep(1);\nFoo(1);\nBar(2);\nBaz(3);\n";
    let (out, kept) = stated_items(
        text,
        &[
            ("Foo", owned(&["memcpy"])),
            ("Bar", owned(&["Sleep"])),
            ("Baz", owned(&["QUX"])),
        ],
    );
    assert_eq!(out, "#define QUX struct QUX\n");
    assert_eq!(kept, ["Baz"]);
}

/// [`ALIASES_MAX`] counts the aliases the unit writes, not every type word
/// it reads, and a declaration whose alias the cap cuts is dropped.
///
/// The text spells three types no alias defines; `Foo` needs exactly the
/// cap's aliases, and `Bar` one more, which sorts after them.
///
/// # Panics
///
/// When the cap counts words it writes nothing for, or a cut
/// declaration is kept.
#[test]
fn the_alias_cap_counts_written_aliases() {
    let text = "// signature: void f(int a1, char *a2)\nuint32_t x;\n\nFoo(1);\nBar(2);\n";
    let many: Vec<String> = (0..ALIASES_MAX).map(|i| format!("T{i:02}")).collect();
    let (out, kept) = stated_items(text, &[("Foo", many.clone()), ("Bar", owned(&["Z"]))]);
    let expected: String = many
        .iter()
        .map(|w| format!("#define {w} struct {w}\n"))
        .collect();
    assert_eq!(out, expected);
    assert_eq!(kept, ["Foo"]);
}
