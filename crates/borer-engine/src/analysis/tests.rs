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

/// A request whose flag is raised keeps what it builds before it sees the
/// flag raised; once it saw it, it builds afresh, keeps nothing, and leaves
/// no cell behind.
///
/// # Panics
///
/// When a build that never saw the cut is not kept, or one after the
/// request saw it is kept or leaves a cell.
#[test]
fn a_cut_request_keeps_only_what_it_built_before_it_saw_the_cut() {
    use crate::cancel::Cancel;
    let derived = Derived::default();
    let cut = Cancel::new();
    cut.raise();
    assert_eq!(*cut.within(|| derived.get_or_build("j", (), || 7)), 7);
    assert_eq!((derived.held("j"), derived.builds()), (1, 1));
    assert_eq!(
        *derived.get_or_build("j", (), || 8),
        7,
        "a build that never saw the cut was not kept"
    );
    let after = cut.within(|| {
        assert!(Cancel::raised());
        derived.get_or_build("k", (), || 7)
    });
    assert_eq!(*after, 7);
    assert_eq!((derived.held("k"), derived.builds()), (0, 1));
    assert_eq!(
        *derived.get_or_build("k", (), || 8),
        8,
        "a build after the request saw the cut was kept"
    );
}

/// Looks up `"wide"` 100 times on this thread, the first lookup raising
/// `flag` inside its build, then once more uncut.
///
/// # Arguments
///
/// * `derived` - The store.
/// * `flag` - The request's flag, not yet raised.
/// * `first_raises` - Whether the first build raises the flag.
/// * `poll_first` - Whether the caller polls the flag before its lookups.
///
/// # Returns
///
/// The builds `make` ran, the cells of `"wide"` held after the lookups, and
/// those the uncut lookup after them ran.
///
/// # Panics
///
/// When a lookup answers other than 42, or the caller polls an unraised
/// flag.
fn wide_lookups(
    derived: &Derived,
    flag: &crate::cancel::Cancel,
    first_raises: bool,
    poll_first: bool,
) -> (usize, usize, usize) {
    use std::sync::atomic::{AtomicUsize, Ordering};
    let made = AtomicUsize::new(0);
    let make = || {
        if made.fetch_add(1, Ordering::SeqCst) == 0 && first_raises {
            flag.raise();
        }
        42
    };
    flag.within(|| {
        if poll_first {
            assert!(crate::cancel::Cancel::raised());
        }
        for _ in 0..100 {
            assert_eq!(*derived.get_or_build("wide", (), make), 42);
        }
    });
    let (cut, held) = (made.load(Ordering::SeqCst), derived.held("wide"));
    assert_eq!(*derived.get_or_build("wide", (), make), 42);
    (cut, held, made.load(Ordering::SeqCst) - cut)
}

/// A build that raises its own flag without polling it, then 99 lookups
/// under that flag.
///
/// # Panics
///
/// When the counts differ from one build, kept.
#[test]
fn a_build_that_straddles_the_cut_is_built_once() {
    let derived = Derived::default();
    let flag = crate::cancel::Cancel::new();
    let counts = wide_lookups(&derived, &flag, true, false);
    assert_eq!((counts, derived.builds()), ((1, 1, 0), 1));
    let fresh = crate::cancel::Cancel::new();
    fresh.raise();
    let again = fresh.within(|| derived.get_or_build("wide", (), || 0));
    assert_eq!((*again, derived.builds()), (42, 1));
}

/// 100 lookups under a flag raised before the first.
///
/// # Panics
///
/// When the counts differ from one build, kept.
#[test]
fn lookups_under_a_raised_flag_build_once() {
    let derived = Derived::default();
    let flag = crate::cancel::Cancel::new();
    flag.raise();
    let counts = wide_lookups(&derived, &flag, false, false);
    assert_eq!((counts, derived.builds()), ((1, 1, 0), 1));
}

/// Eight threads look up `"wide"` 50 times each under one raised flag.
///
/// # Panics
///
/// When the threads build it more than once in all.
#[test]
fn eight_threads_under_a_raised_flag_build_once() {
    use std::sync::atomic::{AtomicUsize, Ordering};
    let derived = Derived::default();
    let flag = crate::cancel::Cancel::new();
    flag.raise();
    let made = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for _ in 0..8 {
            scope.spawn(|| {
                flag.within(|| {
                    for _ in 0..50 {
                        let make = || made.fetch_add(1, Ordering::SeqCst) + 42;
                        assert!(*derived.get_or_build("wide", (), make) >= 42);
                    }
                });
            });
        }
    });
    let counts = (made.load(Ordering::SeqCst), derived.held("wide"));
    assert_eq!((counts, derived.builds()), ((1, 1), 1));
}

/// A caller that saw the flag raised, then 100 lookups: none is kept.
///
/// # Panics
///
/// When a lookup after the caller saw the cut is kept.
#[test]
fn lookups_after_the_caller_saw_the_cut_keep_nothing() {
    let derived = Derived::default();
    let flag = crate::cancel::Cancel::new();
    flag.raise();
    let counts = wide_lookups(&derived, &flag, false, true);
    assert_eq!((counts, derived.builds()), ((100, 0, 1), 1));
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

/// Returns `"partial"` when the flag in force was raised, as a build cut
/// short would, else `"whole"`.
fn partial() -> &'static str {
    if crate::cancel::Cancel::raised() {
        "partial"
    } else {
        "whole"
    }
}

/// Runs `build` under a raised flag, then checks that it kept nothing of
/// kind `"p"` and that an uncut lookup builds it whole.
///
/// # Arguments
///
/// * `build` - Fetches `"p"`, learning of the cut some way.
///
/// # Panics
///
/// When a build that learned of the cut was kept.
fn keeps_nothing_cut(build: impl FnOnce(&Derived)) {
    let derived = Derived::default();
    let flag = crate::cancel::Cancel::new();
    flag.raise();
    flag.within(|| build(&derived));
    assert_eq!(derived.held("p"), 0, "a build that saw the cut was kept");
    assert_eq!(*derived.get_or_build("p", (), || "whole"), "whole");
}

/// A build that polls the flag in force and finds it raised is not kept.
///
/// # Panics
///
/// When it is.
#[test]
fn a_build_that_polls_the_cut_is_not_kept() {
    keeps_nothing_cut(|d| assert_eq!(*d.get_or_build("p", (), partial), "partial"));
}

/// A build refused by [`crate::cancel::Cancel::whole`] is not kept.
///
/// # Panics
///
/// When it is.
#[test]
fn a_build_refused_whole_is_not_kept() {
    keeps_nothing_cut(|d| {
        let make = || crate::cancel::Cancel::whole("whole").unwrap_or("partial");
        assert_eq!(*d.get_or_build("p", (), make), "partial");
    });
}

/// A sweep that takes no further item once cut is not kept.
///
/// # Panics
///
/// When it is.
#[test]
fn a_build_whose_sweep_stopped_is_not_kept() {
    keeps_nothing_cut(|d| {
        let next = std::sync::atomic::AtomicUsize::new(0);
        let make = || crate::cancel::Cancel::next_item(&next).map_or("partial", |_| "whole");
        assert_eq!(*d.get_or_build("p", (), make), "partial");
    });
}

/// A build that polls a flag it took, as an emulator does, is not kept.
///
/// # Panics
///
/// When it is.
#[test]
fn a_build_polling_a_flag_it_took_is_not_kept() {
    keeps_nothing_cut(|d| {
        let make = || {
            let flag = crate::cancel::Cancel::current();
            if flag.is_some_and(|f| f.is_raised()) {
                "partial"
            } else {
                "whole"
            }
        };
        assert_eq!(*d.get_or_build("p", (), make), "partial");
    });
}

/// A build that took a nested result whose build saw the cut is not kept.
///
/// # Panics
///
/// When either is.
#[test]
fn a_build_over_a_nested_cut_build_is_not_kept() {
    keeps_nothing_cut(|d| {
        assert_eq!(
            *d.get_or_build("p", (), || *d.get_or_build("q", (), partial)),
            "partial"
        );
        assert_eq!(d.held("q"), 0);
    });
}

/// A build that waited on a nested build left with nothing, then built it
/// itself and saw the cut, is not kept.
///
/// # Panics
///
/// When it is.
#[test]
fn a_build_that_waited_on_a_cut_build_is_not_kept() {
    let derived = Derived::default();
    let flag = crate::cancel::Cancel::new();
    let building = std::sync::Barrier::new(2);
    let spin = || {
        while !crate::cancel::Cancel::raised() {
            std::thread::yield_now();
        }
        "partial"
    };
    std::thread::scope(|scope| {
        scope.spawn(|| {
            flag.within(|| {
                derived.get_or_build("q", (), || {
                    building.wait();
                    spin()
                })
            })
        });
        building.wait();
        let outer = scope.spawn(|| {
            flag.within(|| *derived.get_or_build("p", (), || *derived.get_or_build("q", (), spin)))
        });
        std::thread::sleep(std::time::Duration::from_millis(200));
        flag.raise();
        assert_eq!(outer.join().expect("the outer build ends"), "partial");
    });
    assert_eq!(derived.held("p"), 0, "a build over a cut one was kept");
    assert_eq!(*derived.get_or_build("p", (), || "whole"), "whole");
}

/// A build whose worker thread polled the cut is not kept.
///
/// # Panics
///
/// When it is.
#[test]
fn a_build_whose_worker_saw_the_cut_is_not_kept() {
    keeps_nothing_cut(|d| {
        let items: Vec<usize> = (0..300).collect();
        let make = || {
            let seen = striped_on(
                8,
                &items,
                || (),
                |(), &x| x == 150 && crate::cancel::Cancel::raised(),
            );
            if seen.contains(&true) {
                "partial"
            } else {
                "whole"
            }
        };
        assert_eq!(*d.get_or_build("p", (), make), "partial");
    });
}

/// A build that took an index unnoted whose build saw the cut is not kept.
///
/// # Panics
///
/// When it is.
#[test]
fn a_build_over_an_unnoted_cut_build_is_not_kept() {
    keeps_nothing_cut(|d| {
        let make = || *super::reads::unnoted(|| d.get_or_build("q", (), partial));
        assert_eq!(*d.get_or_build("p", (), make), "partial");
    });
}

/// A build of what the caller made after it saw the cut is not kept.
///
/// # Panics
///
/// When it is.
#[test]
fn a_build_of_what_the_caller_made_after_the_cut_is_not_kept() {
    keeps_nothing_cut(|d| {
        let made = partial();
        assert_eq!(*d.get_or_build("p", (), move || made), "partial");
    });
}

/// A request under a fresh flag keeps what it builds, though the thread
/// saw another request's flag raised before or around it.
///
/// # Panics
///
/// When the fresh request's build is not kept.
#[test]
fn a_fresh_flag_starts_unseen() {
    use crate::cancel::Cancel;
    let derived = Derived::default();
    let old = Cancel::new();
    old.raise();
    old.within(|| assert!(Cancel::raised()));
    Cancel::new().within(|| derived.get_or_build("p", (), || "whole"));
    assert_eq!(
        derived.held("p"),
        1,
        "a later request took an earlier one's cut"
    );
    old.within(|| {
        assert!(Cancel::raised());
        Cancel::new().within(|| derived.get_or_build("q", (), || "whole"));
    });
    assert_eq!(
        derived.held("q"),
        1,
        "a nested fresh request took the outer one's cut"
    );
}

/// Work nested under the same flag keeps what the thread saw of it.
///
/// # Panics
///
/// When a build after the cut was seen is kept.
#[test]
fn the_same_flag_nested_keeps_what_was_seen() {
    keeps_nothing_cut(|d| {
        assert!(crate::cancel::Cancel::raised());
        let flag = crate::cancel::Cancel::current();
        let again = flag.map(|f| f.within(|| *d.get_or_build("p", (), || "partial")));
        assert_eq!(again, Some("partial"));
    });
}

/// A build whose worker polled the cut and then panicked is not kept.
///
/// # Panics
///
/// When it is.
#[test]
fn a_build_whose_worker_panicked_after_the_cut_is_not_kept() {
    keeps_nothing_cut(|d| {
        let make = || {
            let after = || assert!(!crate::cancel::Cancel::raised(), "the worker ends");
            super::reads::Handle::scope(|here| {
                std::thread::scope(|s| {
                    let side = s.spawn(|| here.clone().enter(after));
                    assert!(side.join().is_err(), "the worker panicked");
                });
            });
            "whole"
        };
        assert_eq!(*d.get_or_build("p", (), make), "whole");
    });
}

/// A build that caught the panic of a sweep whose worker polled the cut is
/// not kept, though the sweep unwound before it returned.
///
/// # Panics
///
/// When it is.
#[test]
fn a_build_that_caught_a_cut_sweep_s_panic_is_not_kept() {
    keeps_nothing_cut(|d| {
        let items: Vec<u64> = (0..8).collect();
        let make = || {
            let polls = |(): &(), &x: &u64| assert!(x != 0 || !crate::cancel::Cancel::raised());
            let sweep = || striped_on(4, &items, || (), polls);
            catch_unwind(AssertUnwindSafe(sweep)).map_or("caught", |_| "whole")
        };
        assert_eq!(*d.get_or_build("p", (), make), "caught");
    });
}

/// Builds on the threads of a caller that saw the cut are not kept, though
/// they poll nothing themselves.
///
/// # Panics
///
/// When one is.
#[test]
fn workers_of_a_caller_that_saw_the_cut_keep_nothing() {
    let derived = Derived::default();
    let flag = crate::cancel::Cancel::new();
    flag.raise();
    let items: Vec<u64> = (0..64).collect();
    flag.within(|| {
        assert!(crate::cancel::Cancel::raised());
        striped_on(
            8,
            &items,
            || (),
            |(), &x| *derived.get_or_build("w", x, || "whole"),
        );
    });
    assert_eq!(derived.held("w"), 0, "a worker kept a build after the cut");
    assert_eq!(*derived.get_or_build("w", 0_u64, || "whole"), "whole");
    assert_eq!(derived.held("w"), 1);
}
