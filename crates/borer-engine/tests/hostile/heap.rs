//! The heap counter the bars on a load's heap read ([`measured`]), and
//! the lock ([`serial`]) every test in this binary holds so that no other
//! test's allocations land in a measured window.

use std::alloc::{GlobalAlloc, Layout, System};
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};

use borer_engine::program::read_regular;

/// The live heap bytes [`Counting`] keeps for the whole process.
static HEAP: Counter = Counter::new();
/// One test at a time, since the counters are process-wide: every test in
/// this binary holds it, or what it allocates on its own thread is charged
/// to a load measured on another.
static SERIAL: std::sync::Mutex<()> = std::sync::Mutex::new(());

/// The system allocator, counting into [`HEAP`].
struct Counting;

/// Live heap bytes and their high-water mark.
struct Counter {
    /// Live bytes.
    live: AtomicUsize,
    /// Highest `live` since the peak was last reset.
    peak: AtomicUsize,
}

impl Counter {
    /// Returns a counter at zero.
    const fn new() -> Counter {
        Counter {
            live: AtomicUsize::new(0),
            peak: AtomicUsize::new(0),
        }
    }

    /// Adds `n` live bytes and raises the peak.
    fn bump(&self, n: usize) {
        let now = self.live.fetch_add(n, Ordering::Relaxed) + n;
        self.peak.fetch_max(now, Ordering::Relaxed);
    }

    /// Lets `n` live bytes go.
    fn free(&self, n: usize) {
        self.live.fetch_sub(n, Ordering::Relaxed);
    }

    /// Charges a `realloc` of a block from `old` to `new` bytes.
    ///
    /// One that moved held both blocks at once, so it is charged the new
    /// block before the old one is let go; one in place only the difference.
    fn charge_realloc(&self, moved: bool, old: usize, new: usize) {
        self.bump(if moved { new } else { new.saturating_sub(old) });
        self.free(if moved { old } else { old.saturating_sub(new) });
    }
}

#[expect(
    unsafe_code,
    reason = "a global allocator is the one way to measure what a load allocates"
)]
// SAFETY: every method forwards to `System` unchanged and only counts bytes.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        // SAFETY: the caller's `alloc` contract is passed on unchanged.
        let p = unsafe { System.alloc(layout) };
        if !p.is_null() {
            HEAP.bump(layout.size());
        }
        p
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        // SAFETY: the caller's `alloc_zeroed` contract is passed on unchanged.
        let p = unsafe { System.alloc_zeroed(layout) };
        if !p.is_null() {
            HEAP.bump(layout.size());
        }
        p
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: `ptr` came from `System` through this allocator with `layout`.
        unsafe { System.dealloc(ptr, layout) };
        HEAP.free(layout.size());
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        // SAFETY: `ptr` came from `System` through this allocator with `layout`.
        let p = unsafe { System.realloc(ptr, layout, new_size) };
        if !p.is_null() {
            HEAP.charge_realloc(p != ptr, layout.size(), new_size);
        }
        p
    }
}

#[global_allocator]
static GLOBAL: Counting = Counting;

/// Runs `f` and reports the most heap it held beyond what was live before.
///
/// # Arguments
///
/// * `f` - The work to measure.
///
/// # Returns
///
/// The result and the extra bytes at the peak.
pub(crate) fn measured<T>(f: impl FnOnce() -> T) -> (T, usize) {
    let before = HEAP.live.load(Ordering::Relaxed);
    HEAP.peak.store(before, Ordering::Relaxed);
    let out = f();
    (
        out,
        HEAP.peak.load(Ordering::Relaxed).saturating_sub(before),
    )
}

/// Runs `f` and reports the heap it left held.
///
/// # Arguments
///
/// * `f` - The work to measure.
///
/// # Returns
///
/// The result and the live bytes after `f` beyond those before.
pub(crate) fn kept<T>(f: impl FnOnce() -> T) -> (T, usize) {
    let before = HEAP.live.load(Ordering::Relaxed);
    let out = f();
    (
        out,
        HEAP.live.load(Ordering::Relaxed).saturating_sub(before),
    )
}

/// Takes the serial lock, poisoned or not.
pub(crate) fn serial() -> std::sync::MutexGuard<'static, ()> {
    SERIAL
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
}

/// Every test in this binary, its submodules' too, holds [`serial`].
///
/// A test that did not take it allocated on its own thread while another
/// measured a load, and under a full gate's load the 2048-byte file of
/// `a_section_whose_sizes_cannot_be_true_is_not_mapped` seemed to hold
/// 412296 bytes beyond itself. The submodules are the `#[path]` lines of
/// `hostile.rs`.
#[test]
fn every_test_here_holds_the_serial_lock() {
    let _serial = serial();
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests");
    let read = |file: &str| {
        let bytes = read_regular(&dir.join(file), u64::MAX).expect("a test source reads");
        String::from_utf8(bytes).expect("a test source is UTF-8")
    };
    let root = read("hostile.rs");
    let modules = root
        .lines()
        .filter_map(|line| line.strip_prefix("#[path = \"")?.strip_suffix("\"]"));
    let mut open = Vec::new();
    for file in std::iter::once("hostile.rs").chain(modules) {
        let text = read(file);
        let lines: Vec<&str> = text.lines().collect();
        for (at, _) in lines
            .iter()
            .enumerate()
            .filter(|(_, l)| l.trim() == "#[test]")
        {
            let mut body = lines[at..].iter().take_while(|l| **l != "}");
            if !body.clone().any(|l| l.contains("serial()")) {
                let name = body.find(|l| l.starts_with("fn ")).unwrap_or(&"?");
                open.push(format!("{file}: {name}"));
            }
        }
    }
    assert!(open.is_empty(), "tests without the serial lock: {open:#?}");
}

/// A `realloc` from 1 `MiB` to 2 `MiB` peaks at both blocks when it moves
/// and at the new one when it grows in place, and leaves the new block live.
///
/// The counter charged every `realloc` as the new size minus the old, so a
/// move that held both blocks read as 2 `MiB`. The test counts into a
/// counter of its own: on the process-wide one, the harness freeing 48 bytes
/// meanwhile read as a peak of 3,145,680.
#[test]
fn a_moving_realloc_is_charged_both_blocks_and_one_in_place_the_new() {
    let _serial = serial();
    let mib = 1 << 20;
    for (moved, peak) in [(true, 3 * mib), (false, 2 * mib)] {
        let counter = Counter::new();
        counter.bump(mib);
        counter.charge_realloc(moved, mib, 2 * mib);
        let read = |n: &AtomicUsize| n.load(Ordering::Relaxed);
        assert_eq!(read(&counter.peak), peak, "moved {moved}");
        assert_eq!(read(&counter.live), 2 * mib, "moved {moved}");
    }
}

/// A real `realloc` through [`Counting`] peaks at both blocks where its
/// pointer moved and at the new block where it grew in place.
///
/// The system heap moves a 1 `MiB` block that grows to 2 `MiB` beside a
/// second live one, and grows a 200,000-byte block by 8 bytes in place; on
/// an allocator that decides otherwise each case checks the peak its own
/// decision calls for, give or take 64 KiB the test harness's own threads
/// may take or give back meanwhile. The counter charged a move the difference alone: 3
/// `MiB` for the first.
#[test]
fn the_counter_charges_a_real_realloc_by_whether_it_moved() {
    let _serial = serial();
    let mib = 1 << 20;
    for (old, new, beside, moved_peak, in_place_peak) in [
        (mib, 2 * mib, mib, 4 * mib, 3 * mib),
        (200_000, 200_008, 0, 400_008, 200_008),
    ] {
        let (moved, extra) = measured(|| {
            let mut a: Vec<u8> = Vec::with_capacity(old);
            let b: Vec<u8> = Vec::with_capacity(beside);
            let before = a.as_ptr();
            a.reserve_exact(new);
            drop(b);
            a.as_ptr() != before
        });
        let peak = if moved { moved_peak } else { in_place_peak };
        assert!(
            (peak - 65_536..peak + 65_536).contains(&extra),
            "{old} to {new} bytes, moved {moved}: peak {extra}, not {peak}"
        );
    }
}
