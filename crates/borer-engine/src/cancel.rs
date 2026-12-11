//! A caller's request that the work running for it stop.
//!
//! The engine answers the same bytes for the same question, and nothing in
//! it reads the clock. A server still has to answer within a time its
//! client waits, so it hands the engine a [`Cancel`] it raises when that
//! time has passed. While the flag is in force ([`Cancel::within`]) every
//! emulator checks it every [`crate::emulate::CANCEL_EVERY`] steps and,
//! raised, stops at that step boundary with [`crate::emulate::Limit::Time`];
//! the decompile pipeline checks it at its passes and fixpoint rounds and,
//! raised, answers one line saying it stopped; the sweeps over callers and
//! decoders take no further item; the scans of the strings and symbol
//! tables take no further row; and a script stops at its next operation. The flag is the one input that is
//! not the question, so a result whose build, or the work before it in the
//! request, saw the flag raised is not memoized ([`crate::analysis::Derived`])
//! nor stored ([`Cancel::whole`]): the next request builds it whole, and a
//! flag never raised changes no answer. A thread remembers that it saw the
//! flag raised ([`Cancel::seen`]) for as long as that flag is in force.
//!
//! The flag in force is per thread, the way the read-set frames are
//! ([`crate::analysis::reads`]), and every thread the engine spawns takes
//! both along ([`crate::analysis::reads::Handle`]).

use std::cell::{Cell, RefCell};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

thread_local! {
    /// The flag in force on this thread, innermost [`Cancel::within`] last.
    static IN_FORCE: RefCell<Option<Cancel>> = const { RefCell::new(None) };
    /// Whether a poll on this thread found the flag in force raised.
    static SEEN: Cell<bool> = const { Cell::new(false) };
}

/// A flag a caller raises to stop the work running under it.
#[derive(Debug, Clone, Default)]
pub struct Cancel(Arc<AtomicBool>);

impl Cancel {
    /// Makes a flag not yet raised.
    ///
    /// # Returns
    ///
    /// The flag; clones share it.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Raises the flag.
    pub fn raise(&self) {
        self.0.store(true, Ordering::Relaxed);
    }

    /// Whether the flag was raised.
    ///
    /// It is the one read of the flag: a `true` read on a thread with a
    /// flag in force is remembered there ([`Cancel::seen`]).
    ///
    /// # Returns
    ///
    /// `true` once [`Cancel::raise`] ran on it or a clone.
    #[must_use]
    pub fn is_raised(&self) -> bool {
        let raised = self.0.load(Ordering::Relaxed);
        if raised && IN_FORCE.with(|c| c.borrow().is_some()) {
            SEEN.set(true);
        }
        raised
    }

    /// Runs `f` with this flag in force on this thread.
    ///
    /// Nested in the same flag, `f` keeps what this thread saw of it and
    /// what `f` sees stays seen after. Under another flag, or none, `f`
    /// starts as if nothing was seen: work under a fresh flag takes nothing
    /// from the outer request but its arguments. What `f` saw stays seen
    /// after when a flag was in force before, since the outer work takes
    /// what `f` returns; outside every `within` nothing stays seen, so a
    /// thread reused for other work starts unseen.
    ///
    /// # Arguments
    ///
    /// * `f` - The work the flag may stop.
    ///
    /// # Returns
    ///
    /// What `f` returns; the flag in force before is in force again after.
    pub fn within<R>(&self, f: impl FnOnce() -> R) -> R {
        /// Puts back what the thread had seen before, when dropped, with
        /// what it saw since when a flag was in force before.
        struct Restore {
            /// What the thread had seen before.
            outer: bool,
            /// Whether a flag was in force before.
            nested: bool,
        }
        impl Drop for Restore {
            /// Puts back what the thread had seen before, and what it saw
            /// since when nested.
            fn drop(&mut self) {
                SEEN.set(self.outer || (self.nested && SEEN.get()));
            }
        }
        let outer = IN_FORCE.with(|c| c.borrow().as_ref().map(|o| Arc::ptr_eq(&o.0, &self.0)));
        let _restore = (outer != Some(true)).then(|| Restore {
            outer: SEEN.replace(false),
            nested: outer.is_some(),
        });
        in_force(&IN_FORCE, Some(self.clone()), f)
    }

    /// Whether a poll on this thread found the flag in force raised, since
    /// that flag was put in force.
    ///
    /// # Returns
    ///
    /// `true` once such a poll, or a thread that entered a
    /// [`crate::analysis::reads::Handle`] of this one, found it raised;
    /// `false` outside every [`Cancel::within`].
    #[must_use]
    pub(crate) fn seen() -> bool {
        SEEN.get()
    }

    /// Marks this thread as having seen the flag in force raised, for work
    /// that learned of it on another thread.
    pub(crate) fn mark_seen() {
        SEEN.set(true);
    }

    /// The flag in force on this thread, for a caller handing its work to
    /// threads of a pool it does not spawn, each of which runs its share
    /// [`Cancel::within`] it.
    ///
    /// Such a thread carries no mark of the flag seen back to the caller
    /// ([`Cancel::seen`]); only a thread entered through
    /// [`crate::analysis::reads::Handle`] does, so work inside a memoized
    /// build fans out that way and no other.
    ///
    /// # Returns
    ///
    /// The flag, or `None` outside every [`Cancel::within`].
    #[must_use]
    pub fn current() -> Option<Self> {
        IN_FORCE.with(|c| c.borrow().clone())
    }

    /// Whether the flag in force on this thread was raised.
    ///
    /// # Returns
    ///
    /// `false` outside every [`Cancel::within`].
    #[must_use]
    pub fn raised() -> bool {
        IN_FORCE.with(|c| c.borrow().as_ref().is_some_and(Self::is_raised))
    }

    /// Hands back a result only when the flag in force was not raised
    /// while it was made, for a caller about to keep it past the request.
    ///
    /// # Arguments
    ///
    /// * `value` - The result, just made.
    ///
    /// # Returns
    ///
    /// The result, whole.
    ///
    /// # Errors
    ///
    /// When the flag in force was raised: the result may be partial, and
    /// the message says it was not kept.
    pub fn whole<T>(value: T) -> Result<T, String> {
        if Self::raised() {
            return Err(
                "the request's deadline passed before the result was whole, so it was not kept"
                    .to_owned(),
            );
        }
        Ok(value)
    }

    /// Takes the next position of a sweep's shared counter, unless the flag
    /// in force on this thread was raised: a cut sweep takes no further
    /// item.
    ///
    /// # Arguments
    ///
    /// * `counter` - The positions the sweep's workers take, in turn.
    ///
    /// # Returns
    ///
    /// The position, or `None` once the flag is raised.
    pub(crate) fn next_item(counter: &AtomicUsize) -> Option<usize> {
        (!Self::raised()).then(|| counter.fetch_add(1, Ordering::Relaxed))
    }

    /// Runs `f` under a flag taken from another thread, or under none.
    ///
    /// # Arguments
    ///
    /// * `flag` - The flag [`Cancel::current`] read there.
    /// * `f` - The work.
    ///
    /// # Returns
    ///
    /// What `f` returns.
    pub(crate) fn carried<R>(flag: Option<&Self>, f: impl FnOnce() -> R) -> R {
        match flag {
            Some(flag) => flag.within(f),
            None => f(),
        }
    }
}

/// Runs `f` with `value` in force in the per-thread slot `slot`, the value
/// there before put back after, on return and on a panic alike.
///
/// It is the scope of a [`Cancel`], a [`crate::progress::Progress`] or a
/// [`crate::progress::Workers`].
///
/// # Arguments
///
/// * `slot` - The thread-local holding the value in force.
/// * `value` - The value in force while `f` runs; `None` for none.
/// * `f` - The work.
///
/// # Returns
///
/// What `f` returns.
pub(crate) fn in_force<T: 'static, R>(
    slot: &'static std::thread::LocalKey<RefCell<Option<T>>>,
    value: Option<T>,
    f: impl FnOnce() -> R,
) -> R {
    /// The slot and the value it held before, put back when dropped.
    struct Restore<T: 'static>(
        &'static std::thread::LocalKey<RefCell<Option<T>>>,
        Option<T>,
    );
    impl<T: 'static> Drop for Restore<T> {
        /// Puts the value before back in the slot.
        fn drop(&mut self) {
            let before = self.1.take();
            self.0.with(|c| *c.borrow_mut() = before);
        }
    }
    let _restore = Restore(slot, slot.with(|c| c.replace(value)));
    f()
}

#[cfg(test)]
mod tests {
    use super::Cancel;

    /// A flag is in force only inside `within`, and nested ones restore
    /// the outer one.
    ///
    /// # Panics
    ///
    /// When a flag leaks out of its scope or a raise is not seen.
    #[test]
    fn a_flag_is_in_force_only_within() {
        assert!(Cancel::current().is_none());
        let outer = Cancel::new();
        let inner = Cancel::new();
        inner.raise();
        outer.within(|| {
            assert!(!Cancel::raised());
            inner.within(|| assert!(Cancel::raised()));
            assert!(!Cancel::raised());
        });
        assert!(Cancel::current().is_none());
    }

    /// A mark set in a nested scope reaches every enclosing scope, and none
    /// outlives the outermost.
    ///
    /// # Panics
    ///
    /// When an enclosing scope loses the mark or the thread keeps it after.
    #[test]
    fn a_nested_mark_reaches_the_outer_scopes_only() {
        let (a, b) = (Cancel::new(), Cancel::new());
        a.raise();
        let seen = a.within(|| {
            let in_b = b.within(|| {
                a.within(|| assert!(Cancel::raised()));
                Cancel::seen()
            });
            (in_b, Cancel::seen())
        });
        assert_eq!(seen, (true, true));
        assert!(!Cancel::seen(), "a mark outlived the outermost scope");
        a.within(|| assert!(!Cancel::seen(), "a scope started marked"));
    }
}
