//! Tests of the pool the sweeps over functions run on ([`striped_on`]), at
//! thread counts the tests choose: the order of its results, and what a
//! panic on one item costs.
//!
//! Also what [`Derived`] keeps for a cut request.

use std::panic::{AssertUnwindSafe, catch_unwind};

use super::{Derived, striped_on};

/// Maps 300 items on `threads` threads, each item to itself, with `bad`
/// panicking.
///
/// # Arguments
///
/// * `threads` - How many threads.
/// * `bad` - The item that panics; one past the items panics nowhere.
///
/// # Panics
///
/// On the item `bad`.
fn mapped(threads: usize, bad: usize) -> Vec<usize> {
    let items: Vec<usize> = (0..300).collect();
    striped_on(
        threads,
        &items,
        || (),
        |(), &x| {
            assert_ne!(x, bad, "item {bad} does not map");
            x
        },
    )
}

/// Results come back in the items' order at every thread count, each
/// worker over a state of its own.
///
/// # Panics
///
/// When a result is out of place or missing.
#[test]
fn results_keep_the_items_order_at_any_thread_count() {
    let items: Vec<usize> = (0..300).collect();
    let want: Vec<usize> = items.iter().map(|x| x * 2 + 7).collect();
    for threads in [0, 1, 2, 7, 8, 299, 300, 1000] {
        let got = striped_on(threads, &items, || 7, |seven, x| x * 2 + seven);
        assert_eq!(got, want, "{threads} threads");
    }
    assert_eq!(striped_on(8, &[], || (), |(), x: &usize| *x), [0usize; 0]);
}

/// A panic on one item fails the whole call with the item's own message,
/// on one thread and on eight alike.
///
/// A worker that panicked was once left out of the results: every eighth
/// item came back as nothing found, where the same map on one thread
/// raised.
///
/// # Panics
///
/// When a call returns, or fails with another message.
#[test]
fn a_panic_on_one_item_fails_the_call_at_any_thread_count() {
    for threads in [1, 8] {
        let failed = catch_unwind(|| mapped(threads, 123)).expect_err("the panic reaches us");
        let message = failed.downcast::<String>().expect("the item's message");
        assert!(message.contains("item 123 does not map"), "{message}");
    }
}

/// A result built across the cores is not kept when one item panics: the
/// next request builds it whole.
///
/// # Panics
///
/// When the panic stays inside the build, or a later build finds a result
/// already there.
#[test]
fn a_build_whose_worker_panics_keeps_nothing() {
    let derived = Derived::default();
    let count = |bad: usize| derived.get_or_build("mapped", (), || mapped(8, bad).len());
    let failed = catch_unwind(AssertUnwindSafe(|| count(123)));
    assert!(failed.is_err(), "the panic reaches the request");
    assert_eq!(*count(300), 300, "the build that panicked left a result");
}

/// A request whose flag is raised reads a result built whole before, and
/// builds nothing: a cut sweep once built every program-wide result again
/// for each function it had left.
///
/// # Panics
///
/// When the cut read builds, or answers other than the built result.
#[test]
fn a_cut_request_reads_a_built_result_without_building() {
    use std::sync::atomic::{AtomicUsize, Ordering};
    let derived = Derived::default();
    let made = AtomicUsize::new(0);
    let seven = || {
        made.fetch_add(1, Ordering::SeqCst);
        7
    };
    assert_eq!(*derived.get_or_build("k", (), seven), 7);
    let builds = derived.builds();
    let cut = crate::cancel::Cancel::new();
    cut.raise();
    let again = cut.within(|| derived.get_or_build("k", (), seven));
    assert_eq!(*again, 7);
    assert_eq!(made.load(Ordering::SeqCst), 1, "the cut read built again");
    assert_eq!(derived.builds(), builds);
}

/// A request whose flag is raised and finds nothing built builds afresh,
/// keeps nothing, and leaves no cell behind.
///
/// # Panics
///
/// When the cut build is kept or leaves a cell.
#[test]
fn a_cut_request_with_nothing_built_keeps_nothing() {
    let derived = Derived::default();
    let cut = crate::cancel::Cancel::new();
    cut.raise();
    assert_eq!(*cut.within(|| derived.get_or_build("k", (), || 7)), 7);
    assert_eq!(derived.held("k"), 0);
    assert_eq!(derived.builds(), 0);
    assert_eq!(
        *derived.get_or_build("k", (), || 8),
        8,
        "the cut build was kept"
    );
}

/// A build cut short lets go of its own cell and of no other, so the next
/// request builds and keeps the result.
///
/// Every cut build once swept the cells of every kind to let go of its one.
///
/// # Panics
///
/// When the cut cell stays, another cell goes, or the next build is not
/// kept.
#[test]
fn a_cut_build_lets_go_of_its_own_cell_only() {
    use crate::cancel::Cancel;
    let derived = Derived::default();
    for item in 0..50_u64 {
        derived.get_or_build_item("b", 0, item, || item, |_| 0);
    }
    assert_eq!(*derived.get_or_build("c", 1_u64, || "whole"), "whole");
    let cut = Cancel::new();
    let partial = cut.within(|| {
        derived.get_or_build("c", 2_u64, || {
            cut.raise();
            if Cancel::raised() { "partial" } else { "whole" }
        })
    });
    assert_eq!(*partial, "partial");
    assert_eq!((derived.held("c"), derived.held("b")), (1, 50));
    let builds = derived.builds();
    assert_eq!(*derived.get_or_build("c", 2_u64, || "whole"), "whole");
    assert_eq!(derived.held("c"), 2, "the next build was not kept");
    assert_eq!(derived.builds(), builds + 1);
    assert_eq!(*derived.get_or_build("c", 2_u64, || "built again"), "whole");
}
