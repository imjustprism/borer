//! The memo of derived results ([`borer_engine::analysis::Derived`]): what
//! one caller's build hands another, and what keys a result.

#![expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]

use crate::common::fixture;

use borer_engine::analysis::classes::fields_tsv;
use borer_engine::analysis::decompile::{choice_points, decompile, decompile_named, enum_tables};
use borer_engine::analysis::render::function_summary;
use borer_engine::analysis::{Analysis, Derived, Overlay};
use borer_engine::cancel::Cancel;

/// A request whose deadline passes between two decompiles keeps the one it
/// finished, answers the other as stopped, and keeps nothing it read after.
///
/// The flag is raised by the test, not by a clock: whatever the request
/// reads once it is up that nothing built before says it stopped, and the
/// same analysis then answers every read exactly as a fresh one does. The
/// first function calls nothing, so its decompile publishes nothing of the
/// second's.
#[test]
fn a_read_past_the_deadline_says_it_stopped_and_keeps_nothing() {
    let p = fixture();
    let a = Analysis::compute(&p);
    let o = Overlay::default();
    let leaf = a.functions.iter().find(|f| f.callees.is_empty());
    let first = leaf
        .expect("the fixture has a function calling nothing")
        .entry;
    let other = a.functions.iter().map(|f| f.entry).find(|&e| e != first);
    let second = other.expect("the fixture has two functions");
    let flag = Cancel::new();
    let (kept, stopped) = flag.within(|| {
        let kept = decompile(&p, &a, &o, first);
        flag.raise();
        function_summary(&p, &a, &o, second);
        fields_tsv(&p, &a, &o, second);
        enum_tables(&p, &a, &o);
        (kept, decompile(&p, &a, &o, second))
    });
    let stopped = stopped.unwrap_or_default();
    assert!(stopped.starts_with("// stopped: time limit"), "{stopped}");
    let fresh = Analysis::compute(&p);
    assert_eq!(kept, decompile(&p, &fresh, &o, first));
    let whole = decompile(&p, &fresh, &o, second);
    assert!(whole.as_ref().is_some_and(|t| !t.contains("stopped")));
    assert_eq!(decompile(&p, &a, &o, second), whole);
    assert_eq!(
        function_summary(&p, &a, &o, second),
        function_summary(&p, &fresh, &o, second)
    );
    assert_eq!(
        fields_tsv(&p, &a, &o, second),
        fields_tsv(&p, &fresh, &o, second)
    );
    assert_eq!(enum_tables(&p, &a, &o), enum_tables(&p, &fresh, &o));
}

/// A function decompiled before the deadline reads after it byte for byte
/// as before, and the read builds nothing.
#[test]
fn a_read_past_the_deadline_hands_out_what_was_built_before() {
    let p = fixture();
    let a = Analysis::compute(&p);
    let o = Overlay::default();
    let entry = a
        .functions
        .first()
        .expect("the fixture has a function")
        .entry;
    let before = decompile(&p, &a, &o, entry);
    assert!(before.as_ref().is_some_and(|t| !t.contains("stopped")));
    let (builds, held) = (a.derived.builds(), a.derived.held("layout_text"));
    assert!(held > 0, "the decompile was kept");
    let flag = Cancel::new();
    let after = flag.within(|| {
        flag.raise();
        decompile(&p, &a, &o, entry)
    });
    assert_eq!(after, before);
    assert_eq!(a.derived.builds(), builds);
    assert_eq!(a.derived.held("layout_text"), held);
}

/// A result one request's deadline cut short reaches no other request.
///
/// The cancel flag is the caller's own: a build that ends after its flag
/// was raised may hold an emulation stopped at the time limit. A second
/// request asking for the same result meanwhile waits for that build, and
/// must then build the result itself rather than take the cut one, or
/// memoize what it builds from it for every request after.
#[test]
fn a_result_one_request_cut_short_reaches_no_other() {
    let derived = Derived::default();
    let flag = Cancel::new();
    let building = std::sync::Barrier::new(2);
    std::thread::scope(|scope| {
        let cut = scope.spawn(|| {
            flag.within(|| {
                derived.get_or_build("inner", (), || {
                    building.wait();
                    while !Cancel::raised() {
                        std::thread::yield_now();
                    }
                    "cut"
                })
            })
        });
        building.wait();
        let whole = scope.spawn(|| {
            derived.get_or_build("outer", (), || {
                *derived.get_or_build("inner", (), || "whole")
            })
        });
        std::thread::sleep(std::time::Duration::from_millis(200));
        flag.raise();
        assert_eq!(*cut.join().expect("the cut request ends"), "cut");
        assert_eq!(
            *whole.join().expect("the other request ends"),
            "whole",
            "the request whose deadline did not pass took a result cut short"
        );
    });
    assert_eq!(
        *derived.get_or_build("outer", (), || "rebuilt"),
        "whole",
        "a result built from a cut one was kept"
    );
}

/// A function decompiled under a raised flag answers the one stopped line,
/// plain and named, and nothing finished from it.
#[test]
fn a_cut_decompile_answers_only_the_stopped_line() {
    let p = fixture();
    let a = Analysis::compute(&p);
    let o = Overlay::default();
    let flag = Cancel::new();
    flag.raise();
    flag.within(|| {
        for e in a.functions.iter().map(|f| f.entry) {
            let stopped = format!(
                "// stopped: time limit: the request's deadline passed before the function at {e:#x} finished decompiling
"
            );
            assert_eq!(decompile(&p, &a, &o, e).as_ref(), Some(&stopped));
            assert_eq!(decompile_named(&p, &a, &o, e).as_ref(), Some(&stopped));
        }
    });
}

/// A function whose decompilation is built already, uncut, still answers
/// the stopped line under a raised flag, plain and named: the finishing
/// passes over the built body are cut too.
#[test]
fn a_cut_decompile_whose_item_is_built_answers_the_stopped_line() {
    let p = fixture();
    let o = Overlay::default();
    let fresh = Analysis::compute(&p);
    let entries = fresh.functions.iter().map(|f| f.entry);
    let longest = entries.max_by_key(|&e| decompile(&p, &fresh, &o, e).map_or(0, |t| t.len()));
    let e = longest.expect("the fixture has a function");
    assert!(
        decompile(&p, &fresh, &o, e).is_some_and(|t| t.lines().count() > 3),
        "the function has a body"
    );
    let a = Analysis::compute(&p);
    assert_eq!(
        choice_points(&p, &a, &o, e),
        choice_points(&p, &fresh, &o, e)
    );
    let flag = Cancel::new();
    flag.raise();
    let stopped = format!(
        "// stopped: time limit: the request's deadline passed before the function at {e:#x} finished decompiling
"
    );
    flag.within(|| {
        assert_eq!(decompile(&p, &a, &o, e), Some(stopped.clone()));
        assert_eq!(decompile_named(&p, &a, &o, e), Some(stopped));
    });
}

/// A request cut at any point answers each function whole or as stopped,
/// and leaves the analysis answering every function as a fresh one does.
///
/// Another thread raises the flag after a spin of each length, so the cut
/// lands at a different point of the sweep each time.
#[test]
fn a_cut_at_any_point_changes_no_later_answer() {
    let p = fixture();
    let o = Overlay::default();
    let fresh = Analysis::compute(&p);
    let entries: Vec<u64> = fresh.functions.iter().map(|f| f.entry).collect();
    let whole: Vec<_> = entries
        .iter()
        .map(|&e| decompile(&p, &fresh, &o, e))
        .collect();
    for spins in [0_u32, 1_000, 10_000, 100_000, 1_000_000, 10_000_000] {
        let a = Analysis::compute(&p);
        let flag = Cancel::new();
        let cut = std::thread::scope(|scope| {
            scope.spawn(|| {
                for _ in 0..spins {
                    std::hint::spin_loop();
                }
                flag.raise();
            });
            flag.within(|| {
                entries
                    .iter()
                    .map(|&e| decompile(&p, &a, &o, e))
                    .collect::<Vec<_>>()
            })
        });
        for (text, want) in cut.iter().zip(&whole) {
            let stopped = text
                .as_ref()
                .is_some_and(|t| t.starts_with("// stopped: time limit"));
            assert!(stopped || text == want, "cut after {spins} spins: {text:?}");
        }
        let after: Vec<_> = entries.iter().map(|&e| decompile(&p, &a, &o, e)).collect();
        assert_eq!(after, whole, "cut after {spins} spins");
    }
}

/// Overlays that hold different facts fingerprint apart, so a text read
/// under one is never handed to a caller holding the other.
///
/// The fingerprint keys every memoized result read under the names. A name
/// and a comment of the same text at the same address folded to the same
/// bytes, so the text with the name was handed to the overlay with the
/// comment.
#[test]
fn overlays_holding_different_facts_fingerprint_apart() {
    let p = fixture();
    let entry = Analysis::compute(&p).functions[0].entry;
    let mut named = Overlay::default();
    named.names.insert(entry, "parse_header".to_owned());
    let mut commented = Overlay::default();
    commented.comments.insert(entry, "parse_header".to_owned());
    assert_ne!(named.fingerprint(), commented.fingerprint());
    let shared = Analysis::compute(&p);
    let fresh = Analysis::compute(&p);
    decompile_named(&p, &shared, &named, entry);
    assert_eq!(
        decompile_named(&p, &shared, &commented, entry),
        decompile_named(&p, &fresh, &commented, entry),
        "the text read under the name was handed to the overlay with the comment"
    );
}

/// A build that panics leaves no cell behind that stops the next request
/// from building the result and keeping it.
///
/// # Panics
///
/// When the panic is not caught, or the result after it is not kept.
#[test]
fn a_build_that_panics_lets_the_next_one_keep_its_result() {
    let a = Analysis::default();
    let failed = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        a.derived
            .get_or_build("after_panic", (), || -> u32 { panic!("the build fails") })
    }));
    assert!(failed.is_err(), "the panic reaches the caller");
    let first = a.derived.get_or_build("after_panic", (), || 7_u32);
    let again = a.derived.get_or_build("after_panic", (), || 8_u32);
    assert_eq!(
        (*first, *again),
        (7, 7),
        "the result after the panic is kept"
    );
}
