//! The stack a decompile runs on: [`DECOMPILE_STACK`] bytes, on a thread
//! made for it or on a sweep's worker that has them already.

/// Stack bytes a decompile runs on: deep structure is not a fault, so the
/// thread is sized for [`super::MAX_DEPTH`] frames of a fat function.
const DECOMPILE_STACK: usize = 64 << 20;

thread_local! {
    /// Whether this thread was made with [`DECOMPILE_STACK`] bytes of stack
    /// (a sweep's [`worker`]) and runs no decompile now: one started on it
    /// then runs in place ([`roomy`]).
    static ROOMY: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Runs `f` in place: a wasm build has one thread, and its stack is the
/// host's.
///
/// # Arguments
///
/// * `f` - The decompile.
///
/// # Returns
///
/// What `f` returned.
#[cfg(target_arch = "wasm32")]
pub(super) fn roomy<T: Send>(f: impl FnOnce() -> Option<T> + Send) -> Option<T> {
    f()
}

/// Runs a decompile with [`DECOMPILE_STACK`] bytes of stack: in place on a
/// thread that has that room and runs no decompile, else on a thread of its
/// own, which notes its reads into the caller's build.
///
/// PERF: a thread of its own for each function of a sweep cost a tenth of
/// a millisecond to make and join, so a sweep's workers lend theirs.
///
/// # Arguments
///
/// * `f` - The decompile.
///
/// # Returns
///
/// What `f` returned; `None` when it panicked, as a thread of its own
/// would have ended, or when no thread could be made.
#[cfg(not(target_arch = "wasm32"))]
pub(super) fn roomy<T: Send>(f: impl FnOnce() -> Option<T> + Send) -> Option<T> {
    if ROOMY.replace(false) {
        let out = std::panic::catch_unwind(std::panic::AssertUnwindSafe(f));
        ROOMY.set(true);
        return out.ok().flatten();
    }
    crate::analysis::reads::Handle::scope(|here| {
        std::thread::scope(|scope| {
            std::thread::Builder::new()
                .stack_size(DECOMPILE_STACK)
                .spawn_scoped(scope, || here.clone().enter(f))
                .ok()?
                .join()
                .ok()
                .flatten()
        })
    })
}

/// Spawns a worker of a sweep on `scope` with [`DECOMPILE_STACK`] bytes of
/// stack, so the decompiles it runs stay on it ([`roomy`]).
///
/// # Arguments
///
/// * `scope` - The sweep's scope.
/// * `work` - What the worker does.
///
/// # Returns
///
/// The worker, or `None` when no thread could be made.
pub(super) fn worker<'scope, T: Send + 'scope>(
    scope: &'scope std::thread::Scope<'scope, '_>,
    work: impl FnOnce() -> T + Send + 'scope,
) -> Option<std::thread::ScopedJoinHandle<'scope, T>> {
    std::thread::Builder::new()
        .stack_size(DECOMPILE_STACK)
        .spawn_scoped(scope, move || {
            ROOMY.set(true);
            work()
        })
        .ok()
}

#[cfg(test)]
mod tests {
    use crate::analysis::{Analysis, Overlay};
    use crate::program::{Arch, Program};
    use std::sync::atomic::{AtomicUsize, Ordering};

    /// Renders an entry as itself: every fifth has no text, and 7 panics.
    ///
    /// # Arguments
    ///
    /// * `entry` - The function's entry.
    ///
    /// # Panics
    ///
    /// For entry 7.
    fn render(_: &Program, _: &Analysis, _: &Overlay, entry: u64) -> Option<u64> {
        assert_ne!(entry, 7, "function 7 does not render");
        (!entry.is_multiple_of(5)).then_some(entry)
    }

    /// A render that panics costs a sweep that one function's text and no
    /// other's, with one worker (a batch of one) and with many alike.
    ///
    /// The calling thread renders only what no worker took, when none
    /// spawns.
    ///
    /// The worker it panicked on was once left out, with every text that
    /// worker had rendered, while a batch of one raised.
    ///
    /// # Panics
    ///
    /// When a batch raises, or lacks a text other than the one function's.
    #[test]
    fn a_render_that_panics_costs_a_sweep_that_function_alone() {
        let p = Program::raw(Vec::new(), Arch::X86_64, 0, None, Vec::new());
        let (a, o) = (Analysis::default(), Overlay::default());
        for entries in [6..7, 7..8, 6..8, 0..8, 0..64] {
            let batch: Vec<u64> = entries.collect();
            let want: Vec<Option<u64>> = batch
                .iter()
                .map(|&e| (e != 7 && !e.is_multiple_of(5)).then_some(e))
                .collect();
            let got = super::super::render_all(&p, &a, &o, &batch, render);
            assert_eq!(got, want, "a batch of {}", batch.len());
        }
    }

    /// Renders an entry as whether it ran on a thread with a decompile's
    /// stack to lend ([`super::ROOMY`]).
    fn on_a_worker(_: &Program, _: &Analysis, _: &Overlay, _: u64) -> Option<bool> {
        Some(super::ROOMY.get())
    }

    /// A sweep capped to one thread still renders on a worker, so its
    /// decompiles run in place instead of each on a thread of its own.
    ///
    /// It once rendered on the calling thread, where every decompile and
    /// every warning line started a thread with a decompile's stack.
    ///
    /// # Panics
    ///
    /// When a function was rendered off a worker.
    #[test]
    fn a_one_thread_sweep_renders_on_a_worker() {
        let p = Program::raw(Vec::new(), Arch::X86_64, 0, None, Vec::new());
        let (a, o) = (Analysis::default(), Overlay::default());
        let batch: Vec<u64> = (0..8).collect();
        let one = crate::progress::Workers(std::num::NonZeroUsize::MIN);
        let got = one.within(|| super::super::render_all(&p, &a, &o, &batch, on_a_worker));
        assert_eq!(got, vec![Some(true); batch.len()]);
    }

    /// Renders [`counted`] ran.
    static RENDERED_FROM_START: AtomicUsize = AtomicUsize::new(0);

    /// Renders [`cut_midway`] ran.
    static RENDERED_MIDWAY: AtomicUsize = AtomicUsize::new(0);

    /// The entry whose render raises the flag in force.
    const CUT_AT: u64 = 100;

    /// Renders an entry as itself, counted.
    ///
    /// # Arguments
    ///
    /// * `entry` - The function's entry.
    fn counted(_: &Program, _: &Analysis, _: &Overlay, entry: u64) -> Option<u64> {
        RENDERED_FROM_START.fetch_add(1, Ordering::SeqCst);
        Some(entry)
    }

    /// Renders an entry as itself, counted; [`CUT_AT`] raises the flag in
    /// force, and every later entry waits for it to be raised, so no render
    /// past it finishes before the cut.
    ///
    /// # Arguments
    ///
    /// * `entry` - The function's entry.
    fn cut_midway(_: &Program, _: &Analysis, _: &Overlay, entry: u64) -> Option<u64> {
        RENDERED_MIDWAY.fetch_add(1, Ordering::SeqCst);
        if entry == CUT_AT
            && let Some(flag) = crate::cancel::Cancel::current()
        {
            flag.raise();
        }
        while entry > CUT_AT && !crate::cancel::Cancel::raised() {
            std::thread::yield_now();
        }
        Some(entry)
    }

    /// A sweep whose request is cut before it starts renders nothing.
    ///
    /// # Panics
    ///
    /// When a function is rendered or comes back with a text.
    #[test]
    fn a_sweep_cut_before_it_starts_renders_nothing() {
        let p = Program::raw(Vec::new(), Arch::X86_64, 0, None, Vec::new());
        let (a, o) = (Analysis::default(), Overlay::default());
        let batch: Vec<u64> = (0..512).collect();
        let cut = crate::cancel::Cancel::new();
        cut.raise();
        let got = cut.within(|| super::super::render_all(&p, &a, &o, &batch, counted));
        assert_eq!(RENDERED_FROM_START.load(Ordering::SeqCst), 0);
        assert!(got.iter().all(Option::is_none));
        assert_eq!(got.len(), batch.len());
    }

    /// A sweep whose request is cut midway renders at most one more
    /// function per worker, and keeps the texts rendered before the cut.
    ///
    /// # Panics
    ///
    /// When the sweep renders on past the cut, or loses a text before it.
    #[test]
    fn a_sweep_cut_midway_stops_at_the_next_function() {
        let p = Program::raw(Vec::new(), Arch::X86_64, 0, None, Vec::new());
        let (a, o) = (Analysis::default(), Overlay::default());
        let batch: Vec<u64> = (0..512).collect();
        let cut = crate::cancel::Cancel::new();
        let got = cut.within(|| super::super::render_all(&p, &a, &o, &batch, cut_midway));
        let workers = crate::progress::cores().max(1);
        let rendered = RENDERED_MIDWAY.load(Ordering::SeqCst);
        assert!(rendered <= 100 + workers, "{rendered} rendered");
        assert!(got.iter().take(100).all(Option::is_some));
    }
}
