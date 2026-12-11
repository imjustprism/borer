//! The decompilation index's key, read through the library.

#![expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]

use borer::index::index_key;
use borer_engine::analysis::decompile::checked_header;
use borer_engine::pack::Packs;
use borer_engine::program::{Arch, Program, Section};

/// The same bytes mapped at another address key an index of their own.
///
/// A raw load states where its bytes sit (`base`, `regions`), so one file
/// is two programs at two bases: every entry, call target and address in
/// the text differs. The index was keyed by the bytes alone, so a `grep`
/// after loading the file at the second base read the first base's
/// functions and addresses.
#[test]
fn the_same_bytes_mapped_elsewhere_key_an_index_of_their_own() {
    // ASM: mov eax,42; ret
    let code = vec![0xb8, 0x2a, 0x00, 0x00, 0x00, 0xc3];
    let at = |base: u64| {
        let text = Section::mapped(".text", base, 0, 6, false, true);
        Program::raw(code.clone(), Arch::X86_64, 0, Some(base), vec![text])
    };
    let packs = Packs::default();
    assert_ne!(
        index_key(&at(0x1000), &packs),
        index_key(&at(0x2000), &packs)
    );
    assert_eq!(
        index_key(&at(0x1000), &packs),
        index_key(&at(0x1000), &packs),
        "the key of one load is stable"
    );
}

/// The index stores the warning a `decompile` answer shows, on the same line.
///
/// # Panics
///
/// When the warning is missing, or its line is not the answer's line.
#[test]
fn the_index_stores_the_warning_the_decompile_answer_shows() {
    use borer::index::{Matcher, build, grep};
    use borer_engine::analysis::decompile::{self, decompile_named, with_header};
    use borer_engine::analysis::{Analysis, Overlay, render};
    use borer_engine::program::SymbolKind;
    let mut code = vec![
        0xe8, 0x0b, 0x00, 0x00, 0x00, // ASM: call 0x1010
        0xc3, // ASM: ret
    ];
    code.resize(0x10, 0xcc);
    code.extend([
        0xb8, 0x01, 0x00, 0x00, 0x00, // ASM: mov eax, 1
        0xc3, // ASM: ret
    ]);
    code.resize(0x20, 0xcc);
    let text = Section::mapped(".text", 0x1000, 0, 0x20, false, true);
    let mut program = Program::raw(code, Arch::X86_64, 0, Some(0x1000), vec![text]);
    program.symbols = vec![borer_engine::program::Symbol {
        name: "_callee".to_owned(),
        addr: 0x1010,
        kind: SymbolKind::Local,
    }];
    let analysis = Analysis::compute(&program);
    let overlay = Overlay::default();
    let index = build(&program, &analysis, &overlay);
    let filled = analysis.derived.builds();
    let stored = index
        .functions
        .iter()
        .find(|f| f.entry == 0x1000)
        .expect("the caller is indexed");
    let body = decompile_named(&program, &analysis, &overlay, 0x1000).expect("a body");
    assert!(
        analysis.derived.builds() > filled,
        "the index decompiled the body again for its header"
    );
    let mut header: Vec<String> = checked_header(&program, &analysis, &overlay, 0x1000)
        .into_iter()
        .chain(
            analysis
                .incomplete
                .then(|| format!("//{}", render::INCOMPLETE_NOTE.trim_start_matches('#'))),
        )
        .collect();
    header.extend(decompile::warnings(
        &program, &analysis, &overlay, 0x1000, &body, None,
    ));
    header.extend(
        render::next_steps(&program, &analysis, &overlay, 0x1000)
            .iter()
            .map(|step| format!("// next: {step}")),
    );
    let joined = (!header.is_empty()).then(|| header.join("\n"));
    let shown = with_header(&body, joined.as_deref());
    assert_eq!(stored.text, shown);
    let hits = grep(&index, &Matcher::parse("// warn:").expect("a literal"), "");
    assert_eq!(hits.len(), 1, "{hits:?}\n{shown}");
    let at = shown
        .lines()
        .position(|line| line.contains("// warn:"))
        .expect("the warning is in the text");
    assert_eq!(hits[0].line_no, at + 1);
    assert!(hits[0].line.contains("callee _callee"), "{}", hits[0].line);
}

/// Functions in an image of [`LEAVES`] exported leaves, each adding its
/// own number to its first argument.
const LEAVES: u8 = 48;

/// An image of [`LEAVES`] functions 16 bytes apart from 0x1000, none
/// calling another, each exported by name.
fn leaves() -> Program {
    let mut code = Vec::new();
    for i in 0..LEAVES {
        code.extend([
            0x89, 0xc8, // ASM: mov eax, ecx
            0x83, 0xc0, i,    // ASM: add eax, i
            0xc3, // ASM: ret
        ]);
        code.resize(code.len().next_multiple_of(0x10), 0xcc);
    }
    let text = Section::mapped(".text", 0x1000, 0, u64::from(LEAVES) * 0x10, false, true);
    let mut program = Program::raw(code, Arch::X86_64, 0, Some(0x1000), vec![text]);
    program.symbols = (0..LEAVES)
        .map(|i| borer_engine::program::Symbol {
            name: format!("leaf{i}"),
            addr: 0x1000 + u64::from(i) * 0x10,
            kind: borer_engine::program::SymbolKind::Export,
        })
        .collect();
    program
}

/// An index build over leaves rebuilds nothing under a small memo.
///
/// It checks each function once, in its sweep: on functions that call no
/// other, a memo of a few kilobytes builds what the default budget builds,
/// and the same index. Callers that share a callee may still rebuild what
/// they read of it.
///
/// The build once kept each check in the memo and read it back for the
/// header after the sweep, in address order; a check the memo had let go
/// was made again, decompile and replay, on a thread of its own. A test
/// that only counted the checks held passed on images too small to fill
/// the memo, while on a large one nearly every function was checked twice.
///
/// # Panics
///
/// When the build under the small memo builds more, or indexes otherwise.
#[test]
fn an_index_build_over_leaves_rebuilds_nothing_under_a_small_memo() {
    use borer::index::build;
    use borer_engine::analysis::{Analysis, Overlay};
    let (program, overlay) = (leaves(), Overlay::default());
    let built = |budget: Option<usize>| {
        let analysis = Analysis::compute(&program);
        if let Some(bytes) = budget {
            analysis.derived.set_budget(bytes);
        }
        let before = analysis.derived.builds();
        let index = build(&program, &analysis, &overlay);
        (index, analysis.derived.builds() - before)
    };
    let (whole, builds) = built(None);
    assert_eq!(whole.functions.len(), usize::from(LEAVES));
    let (small, small_builds) = built(Some(4 << 10));
    assert_eq!(small_builds, builds, "built again under the small memo");
    assert_eq!(small, whole);
}

/// An index build keeps no check of its own in the memo.
///
/// Each stored check line is the memoized check under the index's names
/// ([`checked_header`] under the empty overlay), which the answer prints
/// for a function the check does not flag.
///
/// # Panics
///
/// When the build left a check in the memo, or a stored text lacks that
/// check line.
#[test]
fn an_index_build_keeps_no_check_and_stores_the_answer_check() {
    use borer::index::build;
    use borer_engine::analysis::{Analysis, Overlay};
    let program = leaves();
    let (analysis, overlay) = (Analysis::compute(&program), Overlay::default());
    let index = build(&program, &analysis, &overlay);
    assert_eq!(analysis.derived.held("text_check"), 0, "a check kept");
    assert_eq!(analysis.derived.held("plain_text"), 0, "decompiled again");
    for f in &index.functions {
        let header = checked_header(&program, &analysis, &overlay, f.entry).expect("a check line");
        assert_eq!(f.text.lines().nth(1), Some(header.as_str()), "{}", f.text);
    }
}

/// A build cut before it decompiles indexes no function, and the analysis
/// then builds the index a fresh one does.
///
/// # Panics
///
/// When the cut build indexed a function, or the next build differs from
/// a fresh one.
#[test]
fn a_cut_index_build_indexes_no_function() {
    use borer::index::build;
    use borer_engine::analysis::{Analysis, Overlay};
    use borer_engine::cancel::Cancel;
    // ASM: mov eax,42; ret
    let code = vec![0xb8, 0x2a, 0x00, 0x00, 0x00, 0xc3];
    let text = Section::mapped(".text", 0x1000, 0, 6, false, true);
    let program = Program::raw(code, Arch::X86_64, 0, Some(0x1000), vec![text]);
    let (analysis, overlay) = (Analysis::compute(&program), Overlay::default());
    let flag = Cancel::new();
    flag.raise();
    let cut = flag.within(|| build(&program, &analysis, &overlay));
    assert_eq!(cut.functions.len(), 0, "a cut build indexed a function");
    let whole = build(&program, &analysis, &overlay);
    assert_eq!(whole.functions.len(), 1);
    assert_eq!(
        whole,
        build(&program, &Analysis::compute(&program), &overlay)
    );
}
