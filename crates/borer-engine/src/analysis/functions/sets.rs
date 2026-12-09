//! The address sets the walk keeps: a dense bitmap of addresses and an
//! index of the code already covered.

use std::collections::BTreeSet;

use crate::analysis::{BasicBlock, Function};
use crate::num::from_usize;
use crate::program::Program;

/// One run of addresses with a bit per byte, from `base` to `end`.
#[derive(Clone, Copy)]
struct Row {
    /// First address of the run.
    base: u64,
    /// One past its last address.
    end: u64,
    /// Index in [`Bits::words`] of the word holding `base`'s bit.
    word: usize,
}

/// A bit per byte of the executable, file-backed sections: one row per run
/// of sections, the rows' words laid end to end in address order.
///
/// Rows follow the sections rather than spanning the lowest to the highest,
/// so the hole between two code sections (tens of megabytes of data in a
/// large image) costs nothing, and a code span past any fixed size keeps
/// its bits. The rows together cover at most as many bytes as the file
/// holds: sound sections back disjoint file bytes, so that refuses none of
/// theirs, and a table that maps the same bytes over and over cannot size
/// the bits past the file. The budget is spent range by range in address
/// order, each counted for the bytes no range before it covered: the part
/// of a range past it, and every range after, is left without bits, and
/// its addresses answer as outside every row.
#[derive(Clone, Default)]
pub(super) struct Bits {
    /// The rows, sorted by address, none overlapping or touching another.
    rows: Vec<Row>,
    /// The bits of every row.
    words: Vec<u64>,
}

impl Bits {
    /// Lays out zeroed bits over the program's executable, file-backed
    /// sections.
    ///
    /// # Arguments
    ///
    /// * `program` - The loaded image.
    pub(super) fn new(program: &Program) -> Bits {
        Bits::over(
            program
                .sections
                .iter()
                .filter(|s| s.executable && s.file_size > 0)
                .filter_map(|s| Some((s.va.0, s.va.0.checked_add(s.file_size)?))),
            from_usize(program.bytes.len()),
        )
    }

    /// Lays out zeroed bits over address ranges, merging those that overlap
    /// or touch, in address order until they cover `budget` bytes.
    ///
    /// # Arguments
    ///
    /// * `ranges` - Half-open ranges in any order.
    /// * `budget` - Most bytes the rows cover together.
    fn over(ranges: impl Iterator<Item = (u64, u64)>, budget: u64) -> Bits {
        let mut ranges: Vec<(u64, u64)> = ranges.filter(|(lo, hi)| lo < hi).collect();
        ranges.sort_unstable();
        let mut rows: Vec<Row> = Vec::with_capacity(ranges.len());
        let mut left = budget;
        for (lo, hi) in ranges {
            let lo = rows.last().map_or(lo, |r| lo.max(r.end));
            let hi = hi.min(lo.saturating_add(left));
            if hi <= lo {
                continue;
            }
            left -= hi - lo;
            match rows.last_mut() {
                Some(r) if r.end == lo => r.end = hi,
                _ => rows.push(Row {
                    base: lo,
                    end: hi,
                    word: 0,
                }),
            }
        }
        let (mut words, mut kept) = (0usize, rows.len());
        for (k, r) in rows.iter_mut().enumerate() {
            let n = usize::try_from((r.end - r.base).div_ceil(64)).ok();
            let Some(total) = n.and_then(|n| words.checked_add(n)) else {
                kept = k;
                break;
            };
            (r.word, words) = (words, total);
        }
        rows.truncate(kept);
        Bits {
            rows,
            words: vec![0; words],
        }
    }

    /// Finds the row holding `va`.
    ///
    /// # Arguments
    ///
    /// * `va` - Any address.
    ///
    /// # Returns
    ///
    /// The row, or `None` when no row holds `va`.
    fn row(&self, va: u64) -> Option<&Row> {
        let k = self.rows.partition_point(|r| r.base <= va).checked_sub(1)?;
        self.rows.get(k).filter(|r| va < r.end)
    }

    /// Locates the bit for `va`.
    ///
    /// # Arguments
    ///
    /// * `va` - Any address.
    ///
    /// # Returns
    ///
    /// The word index and mask, or `None` when no row holds `va`.
    fn bit(&self, va: u64) -> Option<(usize, u64)> {
        let row = self.row(va)?;
        let off = va - row.base;
        let word = row.word.checked_add(usize::try_from(off / 64).ok()?)?;
        Some((word, 1 << (off % 64)))
    }

    /// Reads the bit for `va`.
    ///
    /// # Arguments
    ///
    /// * `va` - Any address.
    ///
    /// # Returns
    ///
    /// The bit, or `None` when no row holds `va`.
    fn get(&self, va: u64) -> Option<bool> {
        let (w, m) = self.bit(va)?;
        self.words.get(w).map(|b| b & m != 0)
    }

    /// Sets or clears the bit for `va`.
    ///
    /// # Arguments
    ///
    /// * `va` - Any address.
    /// * `on` - Whether the bit is set.
    ///
    /// # Returns
    ///
    /// `false` when no row holds `va`, and nothing changed.
    fn put(&mut self, va: u64, on: bool) -> bool {
        let Some((w, m)) = self.bit(va) else {
            return false;
        };
        let Some(b) = self.words.get_mut(w) else {
            return false;
        };
        if on {
            *b |= m;
        } else {
            *b &= !m;
        }
        true
    }

    /// Sets the bits of `lo..hi`.
    ///
    /// # Arguments
    ///
    /// * `lo` - First address.
    /// * `hi` - One past the last.
    ///
    /// # Returns
    ///
    /// `false` when the range is empty or not inside one row, and nothing
    /// changed.
    fn put_range(&mut self, lo: u64, hi: u64) -> bool {
        let Some(&row) = self.row(lo).filter(|r| lo < hi && hi <= r.end) else {
            return false;
        };
        let Some(words) = self.words.get_mut(row.word..) else {
            return false;
        };
        set_range(words, lo - row.base, hi - row.base);
        true
    }

    /// Finds the first address of `from..hi` whose bit is `set`; an address
    /// outside every row reads as clear.
    ///
    /// # Arguments
    ///
    /// * `from` - Where the search starts.
    /// * `hi` - One past the last address searched.
    /// * `set` - `true` for the first set bit, `false` for the first clear
    ///   one.
    ///
    /// # Returns
    ///
    /// The address, or `hi` when none of the range has it.
    fn next(&self, from: u64, hi: u64, set: bool) -> u64 {
        let mut va = from;
        while va < hi {
            let k = self.rows.partition_point(|r| r.base <= va);
            let Some(row) = k
                .checked_sub(1)
                .and_then(|k| self.rows.get(k))
                .filter(|r| va < r.end)
            else {
                match self.rows.get(k) {
                    Some(r) if set => va = r.base,
                    _ if set => return hi,
                    _ => return va,
                }
                continue;
            };
            let len = row.end.min(hi) - row.base;
            let mut off = va - row.base;
            while off < len {
                let Some(&w) = usize::try_from(off / 64)
                    .ok()
                    .and_then(|i| i.checked_add(row.word))
                    .and_then(|i| self.words.get(i))
                else {
                    break;
                };
                let hit = (if set { w } else { !w }) & (u64::MAX << (off % 64));
                let at = off - off % 64 + u64::from(hit.trailing_zeros());
                if hit != 0 && at < len {
                    return row.base + at;
                }
                off = off - off % 64 + 64;
            }
            va = row.end;
        }
        hi
    }
}

/// A set of addresses: a bit per byte of the executable, file-backed
/// sections ([`Bits`]) plus an ordered spill set for everything else.
///
/// The walks test membership for every decoded instruction, jump and call
/// target and queue entry, so the bits keep those tests to one load; the
/// spill keeps addresses outside the rows exact.
#[derive(Clone)]
pub(super) struct AddrSet {
    /// The addresses inside the rows.
    bits: Bits,
    /// Addresses outside every row.
    spill: BTreeSet<u64>,
}

impl AddrSet {
    /// Builds an empty set with bits over the executable, file-backed
    /// sections.
    ///
    /// # Arguments
    ///
    /// * `program` - The loaded image.
    pub(super) fn new(program: &Program) -> Self {
        Self {
            bits: Bits::new(program),
            spill: BTreeSet::new(),
        }
    }

    /// Tells whether `va` is in the set.
    ///
    /// # Arguments
    ///
    /// * `va` - Any address.
    pub(super) fn contains(&self, va: u64) -> bool {
        self.bits
            .get(va)
            .unwrap_or_else(|| self.spill.contains(&va))
    }

    /// Adds `va`.
    ///
    /// # Arguments
    ///
    /// * `va` - Any address.
    pub(super) fn insert(&mut self, va: u64) {
        if !self.bits.put(va, true) {
            self.spill.insert(va);
        }
    }

    /// Finds the first address in the set after `va`.
    ///
    /// # Arguments
    ///
    /// * `va` - Any address.
    ///
    /// # Returns
    ///
    /// The address, or `None` when nothing in the set lies past `va`.
    pub(super) fn next_after(&self, va: u64) -> Option<u64> {
        let from = va.saturating_add(1);
        let spilled = self.spill.range(from..).next().copied();
        let bit = self.bits.next(from, u64::MAX, true);
        (bit < u64::MAX)
            .then_some(bit)
            .into_iter()
            .chain(spilled)
            .min()
    }

    /// Adds every address of `iter`.
    ///
    /// # Arguments
    ///
    /// * `iter` - Any addresses.
    pub(super) fn extend<I: IntoIterator<Item = u64>>(&mut self, iter: I) {
        for va in iter {
            self.insert(va);
        }
    }

    /// Removes `va`.
    ///
    /// # Arguments
    ///
    /// * `va` - Any address.
    pub(super) fn remove(&mut self, va: u64) {
        if !self.bits.put(va, false) {
            self.spill.remove(&va);
        }
    }

    /// Counts the addresses kept outside the bits.
    #[cfg(test)]
    fn spilled(&self) -> usize {
        self.spill.len()
    }
}

/// The relocated words of an image ([`Program::relocated_words`]) in
/// address order, each once.
pub(super) struct RelocWords(Vec<u64>);

impl RelocWords {
    /// Builds the list from words in any order.
    ///
    /// # Arguments
    ///
    /// * `words` - The addresses, repeats allowed.
    pub(super) fn new(mut words: Vec<u64>) -> Self {
        words.sort_unstable();
        words.dedup();
        Self(words)
    }

    /// Returns the words in address order.
    pub(super) fn as_slice(&self) -> &[u64] {
        &self.0
    }

    /// Tells whether the image relocates no word.
    pub(super) fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

/// Where the loader patches an absolute address.
///
/// A bit per byte of the executable sections answers inside them, and the
/// word list answers every other address the walker decodes: an entry
/// section not marked executable, or code past the bits' budget.
pub(super) struct RelocSites {
    /// The words inside the rows.
    bits: Bits,
    /// Every word, read for an address outside the rows.
    words: RelocWords,
}

impl RelocSites {
    /// Builds the sites of an image.
    ///
    /// # Arguments
    ///
    /// * `program` - The loaded image.
    /// * `words` - Its relocated words.
    pub(super) fn new(program: &Program, words: RelocWords) -> Self {
        let mut bits = Bits::new(program);
        for &va in words.as_slice() {
            bits.put(va, true);
        }
        Self { bits, words }
    }

    /// Tells whether the loader patches a word at `va`.
    ///
    /// # Arguments
    ///
    /// * `va` - Any address.
    pub(super) fn contains(&self, va: u64) -> bool {
        self.bits
            .get(va)
            .unwrap_or_else(|| self.words.as_slice().binary_search(&va).is_ok())
    }

    /// Returns every relocated word.
    pub(super) fn words(&self) -> &RelocWords {
        &self.words
    }
}

/// A half-open address range.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Span {
    /// First address.
    pub(super) start: u64,
    /// One past the last.
    pub(super) end: u64,
}

impl Span {
    /// The range a block covers.
    ///
    /// # Arguments
    ///
    /// * `b` - The block.
    fn of_block(b: &BasicBlock) -> Span {
        Span {
            start: b.start,
            end: b.end,
        }
    }
}

/// Index of the blocks found so far, by address.
///
/// A function's whole span would over-answer: a thunk the linker dropped
/// in a gap between two of a function's blocks would read as claimed, and
/// a function whose walk followed a jump into a shared block far away
/// would claim everything between. Whether an address is worth walking is
/// the finer question of whether any block covers it at all.
///
/// A span inside one row of the code's [`Bits`] sets its bits, so a lookup
/// is one load and a build is one pass with no sort: a large program has
/// millions of blocks, and discovery rebuilds the index every seed round.
/// A span no row holds whole is kept sorted beside the bits. When any span
/// is empty every span is kept sorted, where an empty span still splits
/// the gap around it as it always did.
pub(super) struct Covered {
    /// A bit per byte of the code, set where a span covers it; no rows when
    /// `spans` holds every span.
    bits: Bits,
    /// The spans the bits do not hold, sorted by start, each end raised to
    /// the farthest end at or before it.
    spans: Vec<Span>,
}

impl Covered {
    /// Builds the index from the functions found so far.
    ///
    /// # Arguments
    ///
    /// * `program` - The loaded image, whose code the bits cover.
    /// * `functions` - Functions in any order.
    pub(super) fn new(program: &Program, functions: &[Function]) -> Covered {
        Covered::from_spans(
            Bits::new(program),
            functions
                .iter()
                .flat_map(|f| f.blocks.iter().map(Span::of_block)),
        )
    }

    /// Adds a function's blocks to the bits.
    ///
    /// # Arguments
    ///
    /// * `blocks` - The blocks.
    ///
    /// # Returns
    ///
    /// `false` when the index cannot take them, as it was built would not
    /// have: a block is empty or no row holds it whole. The index is then
    /// partly updated and must be built again.
    pub(super) fn add(&mut self, blocks: &[BasicBlock]) -> bool {
        blocks.iter().all(|b| self.bits.put_range(b.start, b.end))
    }

    /// Builds the index from spans in any order: each non-empty span a row
    /// holds whole in the bits and the rest sorted, or, when any span is
    /// empty, every span sorted.
    ///
    /// # Arguments
    ///
    /// * `bits` - Zeroed bits over the code.
    /// * `spans` - The covered ranges, walked twice.
    fn from_spans<I: Iterator<Item = Span> + Clone>(bits: Bits, spans: I) -> Covered {
        let mut bits = if spans.clone().any(|s| s.end <= s.start) {
            Bits::default()
        } else {
            bits
        };
        let mut rest: Vec<Span> = spans.filter(|s| !bits.put_range(s.start, s.end)).collect();
        rest.sort_unstable();
        let mut max_end = 0;
        for s in &mut rest {
            max_end = max_end.max(s.end);
            s.end = max_end;
        }
        Covered { bits, spans: rest }
    }

    /// Builds the index from the functions' ranges rather than their blocks.
    ///
    /// A function's range spans the alignment inside it - the `nop` run
    /// before a loop head, a jump table the compiler left between two
    /// blocks - and a seed placed there would walk part of the function as
    /// a function of its own.
    ///
    /// # Arguments
    ///
    /// * `program` - The loaded image, whose code the bits cover.
    /// * `functions` - Functions in any order.
    pub(super) fn ranges(program: &Program, functions: &[Function]) -> Covered {
        /// Widest gap between two of a function's blocks that its span
        /// still bridges: the alignment and jump tables inside a function.
        ///
        /// Past that the blocks are chunks apart - a PGO cold chunk, an
        /// `__except` handler moved to the section's end, a followed jump
        /// into a distant shared tail - and bridging them hid every
        /// function between from the seeds below: in 32-bit `KernelBase`, a
        /// quarter of all functions.
        const GAP_MAX: u64 = 0x1000;
        let mut spans: Vec<Span> = Vec::new();
        for f in functions {
            let mut chunk: Option<Span> = None;
            for b in f.blocks.iter().map(Span::of_block) {
                chunk = match chunk {
                    Some(c) if b.start <= c.end.saturating_add(GAP_MAX) => Some(Span {
                        start: c.start,
                        end: c.end.max(b.end),
                    }),
                    Some(done) => {
                        spans.push(done);
                        Some(b)
                    }
                    None => Some(b),
                };
            }
            spans.extend(chunk);
        }
        Covered::from_spans(Bits::new(program), spans.into_iter())
    }

    /// Lists the maximal ranges of `lo..hi` no block covers.
    ///
    /// # Arguments
    ///
    /// * `lo` - First address of the span.
    /// * `hi` - One past the last.
    ///
    /// # Returns
    ///
    /// The gaps in address order, each non-empty.
    pub(super) fn uncovered(&self, lo: u64, hi: u64) -> Vec<Span> {
        let mut gaps = Vec::new();
        if !self.bits.rows.is_empty() {
            let mut at = self.next(lo, hi, false);
            while at < hi {
                let end = self.next(at, hi, true);
                gaps.push(Span { start: at, end });
                at = self.next(end, hi, false);
            }
            return gaps;
        }
        let mut at = lo;
        let first = self.spans.partition_point(|s| s.end <= lo);
        for s in &self.spans[first..] {
            if s.start >= hi {
                break;
            }
            if s.start > at {
                gaps.push(Span {
                    start: at,
                    end: s.start.min(hi),
                });
            }
            at = at.max(s.end);
            if at >= hi {
                break;
            }
        }
        if at < hi {
            gaps.push(Span { start: at, end: hi });
        }
        gaps
    }

    /// Finds the first address of `from..hi` that is covered, or that is
    /// not, over the bits and the sorted spans together; every sorted span
    /// is non-empty while the bits have rows.
    ///
    /// # Arguments
    ///
    /// * `from` - Where the search starts.
    /// * `hi` - One past the last address searched.
    /// * `set` - `true` for the first covered address, `false` for the
    ///   first uncovered one.
    ///
    /// # Returns
    ///
    /// The address, or `hi` when none of the range has it.
    fn next(&self, from: u64, hi: u64, set: bool) -> u64 {
        if set {
            let sorted = if self.spans_reach(from).is_some() {
                from
            } else {
                let k = self.spans.partition_point(|s| s.start <= from);
                self.spans.get(k).map_or(hi, |s| s.start)
            };
            return self.bits.next(from, hi, true).min(sorted).min(hi);
        }
        let mut va = from;
        loop {
            let clear = self.bits.next(va, hi, false);
            match self.spans_reach(clear) {
                Some(end) if clear < hi => va = end,
                _ => return clear,
            }
        }
    }

    /// Finds how far the sorted spans cover from `p` on.
    ///
    /// # Arguments
    ///
    /// * `p` - A virtual address.
    ///
    /// # Returns
    ///
    /// The end of the covered run holding `p`, or `None` when no sorted
    /// span covers `p`.
    fn spans_reach(&self, p: u64) -> Option<u64> {
        let k = self
            .spans
            .partition_point(|s| s.start <= p)
            .checked_sub(1)?;
        self.spans.get(k).map(|s| s.end).filter(|&end| end > p)
    }

    /// Tells whether `p` lies inside some indexed block.
    ///
    /// # Arguments
    ///
    /// * `p` - A virtual address.
    ///
    /// # Returns
    ///
    /// Whether a block starting at or before `p` reaches past it.
    pub(super) fn contains(&self, p: u64) -> bool {
        self.bits.get(p) == Some(true) || self.spans_reach(p).is_some()
    }
}

/// Sets the bits of `lo..hi`, offsets from bit 0.
///
/// # Arguments
///
/// * `bits` - The bitmap, long enough for `hi`.
/// * `lo` - First offset set.
/// * `hi` - One past the last.
fn set_range(bits: &mut [u64], lo: u64, hi: u64) {
    let (first, last) = (lo / 64, (hi - 1) / 64);
    for w in first..=last {
        let from = if w == first { lo % 64 } else { 0 };
        let to = if w == last { (hi - 1) % 64 } else { 63 };
        let mask = (u64::MAX << from) & (u64::MAX >> (63 - to));
        if let Some(b) = usize::try_from(w).ok().and_then(|w| bits.get_mut(w)) {
            *b |= mask;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{AddrSet, Bits, Covered, Span};
    use crate::analysis::{BasicBlock, BlockTerm};
    use crate::program::{Arch, Program, Section};

    /// Returns zeroed bits with one row over the sample's code.
    fn code() -> Bits {
        Bits::over([(0x1000, 0x3100)].into_iter(), u64::MAX)
    }

    /// Returns the spans of a small fixed pseudo-random set, some
    /// overlapping, some nested, some touching.
    fn sample() -> Vec<Span> {
        let mut x: u64 = 0x9e37_79b9;
        (0..200)
            .map(|_| {
                x = x.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
                let start = 0x1000 + (x >> 33) % 0x2000;
                let len = 1 + (x >> 20) % 150;
                Span {
                    start,
                    end: start + len,
                }
            })
            .collect()
    }

    /// Returns the gaps of `lo..hi` byte by byte, the model the index must
    /// match.
    fn model(spans: &[Span], lo: u64, hi: u64) -> Vec<Span> {
        let mut gaps: Vec<Span> = Vec::new();
        for p in lo..hi {
            if spans.iter().any(|s| s.start <= p && p < s.end) {
                continue;
            }
            match gaps.last_mut() {
                Some(g) if g.end == p => g.end = p + 1,
                _ => gaps.push(Span {
                    start: p,
                    end: p + 1,
                }),
            }
        }
        gaps
    }

    /// The bits and the sorted spans give the gaps and the lookups a byte
    /// by byte model gives.
    ///
    /// # Panics
    ///
    /// When either index disagrees with the model.
    #[test]
    fn bits_and_sorted_spans_answer_alike() {
        let spans = sample();
        let bits = Covered::from_spans(code(), spans.iter().copied());
        assert!(!bits.bits.rows.is_empty() && bits.spans.is_empty());
        let far = Span {
            start: 1 << 40,
            end: (1 << 40) + 1,
        };
        let sorted = Covered::from_spans(Bits::default(), spans.iter().copied().chain([far]));
        assert!(sorted.bits.rows.is_empty());
        for (lo, hi) in [
            (0x800, 0x3400),
            (0x1003, 0x1777),
            (0x2fff, 0x9000),
            (0, 0x10),
        ] {
            let want = model(&spans, lo, hi);
            assert_eq!(bits.uncovered(lo, hi), want, "{lo:#x}..{hi:#x}");
            assert_eq!(sorted.uncovered(lo, hi), want, "{lo:#x}..{hi:#x}");
        }
        for p in 0xf00..0x3300 {
            let want = spans.iter().any(|s| s.start <= p && p < s.end);
            assert_eq!(bits.contains(p), want, "{p:#x}");
            assert_eq!(sorted.contains(p), want, "{p:#x}");
        }
    }

    /// An empty span is kept by the sorted index, where it splits the gap
    /// around it.
    ///
    /// # Panics
    ///
    /// When the bits are built or the gap is not split.
    #[test]
    fn an_empty_span_keeps_the_sorted_index() {
        let spans = [
            Span {
                start: 0x10,
                end: 0x20,
            },
            Span {
                start: 0x30,
                end: 0x30,
            },
        ];
        let c = Covered::from_spans(code(), spans.iter().copied());
        assert!(c.bits.rows.is_empty());
        assert_eq!(c.uncovered(0x20, 0x40).len(), 2);
    }

    /// An index of no spans covers nothing.
    ///
    /// # Panics
    ///
    /// When an address reads as covered.
    #[test]
    fn no_spans_cover_nothing() {
        let c = Covered::from_spans(Bits::default(), std::iter::empty());
        assert!(!c.contains(0x1000));
        assert_eq!(
            c.uncovered(0x1000, 0x1010),
            vec![Span {
                start: 0x1000,
                end: 0x1010
            }]
        );
    }

    /// Blocks added to the bits answer as the bits built over every block
    /// at once, and a block the bits cannot take is refused.
    ///
    /// # Panics
    ///
    /// When the added index disagrees with the built one, or takes a block
    /// past its bits.
    #[test]
    fn added_blocks_answer_as_a_fresh_index() {
        let spans = sample();
        let (first, rest) = spans.split_at(120);
        let block = |s: &Span| BasicBlock {
            start: s.start,
            end: s.end,
            term: BlockTerm::Fall,
            successors: smallvec::SmallVec::new(),
        };
        let mut grown = Covered::from_spans(code(), first.iter().copied());
        let top = first.iter().map(|s| s.end).max().unwrap_or(0);
        let base = first.iter().map(|s| s.start).min().unwrap_or(0);
        let rest: Vec<BasicBlock> = rest
            .iter()
            .filter(|s| s.start >= base && s.end <= top)
            .map(block)
            .collect();
        assert!(!rest.is_empty());
        assert!(grown.add(&rest));
        let all: Vec<Span> = first
            .iter()
            .copied()
            .chain(rest.iter().map(|b| Span {
                start: b.start,
                end: b.end,
            }))
            .collect();
        let fresh = Covered::from_spans(code(), all.iter().copied());
        assert_eq!(
            grown.uncovered(0x800, 0x3400),
            fresh.uncovered(0x800, 0x3400)
        );
        let far = Span {
            start: 1 << 40,
            end: (1 << 40) + 1,
        };
        assert!(!grown.add(&[block(&far)]));
    }

    /// Returns an image of two executable sections of `0x1000` bytes each,
    /// `0x2000_0000` bytes apart: a code span past `1 << 28` bytes, with
    /// nothing but a hole between them.
    fn wide() -> Program {
        let sections = vec![
            Section::mapped(".a", 0x1000, 0, 0x1000, false, true),
            Section::mapped(".b", 0x2000_1000, 0x1000, 0x1000, false, true),
        ];
        Program::raw(vec![0xcc; 0x2000], Arch::X86_64, 0, Some(0x1000), sections)
    }

    /// A set over two code sections far apart keeps both in bits and
    /// spills only the address in the hole between them.
    ///
    /// # Panics
    ///
    /// When membership is wrong or an address in a section spills.
    #[test]
    fn sets_stay_bits_across_a_wide_hole() {
        let mut set = AddrSet::new(&wide());
        let held = [0x1000, 0x1fff, 0x1000_0000, 0x2000_1000, 0x2000_1ffe];
        set.extend(held);
        for va in [0xfff, 0x1001, 0x2000, 0x2000_0fff, 0x2000_1fff, 0x2000_2000] {
            assert!(!set.contains(va), "{va:#x}");
        }
        assert!(held.iter().all(|&va| set.contains(va)));
        assert_eq!(set.spilled(), 1);
        let chain: Vec<u64> =
            std::iter::successors(set.next_after(0), |&va| set.next_after(va)).collect();
        assert_eq!(chain, held);
        set.remove(0x2000_1000);
        set.remove(0x1000_0000);
        assert!(!set.contains(0x2000_1000) && !set.contains(0x1000_0000));
        assert_eq!(set.next_after(0x1fff), Some(0x2000_1ffe));
    }

    /// The index over two code sections far apart sets bits in both and
    /// answers as the sorted spans do, alone and beside a span no row holds.
    ///
    /// # Panics
    ///
    /// When the bits are not used or an index disagrees with the sorted
    /// spans.
    #[test]
    fn covered_stays_bits_across_a_wide_hole() {
        let near = sample().into_iter().filter(|s| s.end <= 0x2000);
        let far = near.clone().map(|s| Span {
            start: s.start + 0x2000_0000,
            end: s.end + 0x2000_0000,
        });
        let mut spans: Vec<Span> = near.chain(far).collect();
        let program = wide();
        let bits = Covered::from_spans(Bits::new(&program), spans.iter().copied());
        assert!(bits.bits.rows.len() == 2 && bits.spans.is_empty());
        let sorted = Covered::from_spans(Bits::default(), spans.iter().copied());
        let straddle = Span {
            start: 0x1ff0,
            end: 0x2010,
        };
        spans.push(straddle);
        let mixed = Covered::from_spans(Bits::new(&program), spans.iter().copied());
        assert_eq!(mixed.spans, vec![straddle]);
        let mixed_sorted = Covered::from_spans(Bits::default(), spans.iter().copied());
        for (lo, hi) in [
            (0x800, 0x2400),
            (0x2000_0800, 0x2000_2400),
            (0x1f00, 0x2000_1100),
            (0, u64::MAX),
        ] {
            assert_eq!(
                bits.uncovered(lo, hi),
                sorted.uncovered(lo, hi),
                "{lo:#x}..{hi:#x}"
            );
            assert_eq!(
                mixed.uncovered(lo, hi),
                mixed_sorted.uncovered(lo, hi),
                "{lo:#x}..{hi:#x}"
            );
        }
        for p in (0xf00..0x2100).chain(0x2000_0f00..0x2000_2100) {
            assert_eq!(bits.contains(p), sorted.contains(p), "{p:#x}");
            assert_eq!(mixed.contains(p), mixed_sorted.contains(p), "{p:#x}");
        }
    }

    /// Returns each row of `bits` as its `(base, end)`.
    fn rows(bits: &Bits) -> Vec<(u64, u64)> {
        bits.rows.iter().map(|r| (r.base, r.end)).collect()
    }

    /// The budget gives bits to the leading part of a range that does not
    /// fit and none to the ranges after.
    ///
    /// A range of a terabyte is among them; sections aliasing the file after
    /// `.text` leave `.text` its bits; and touching ranges merge into one
    /// row.
    ///
    /// # Panics
    ///
    /// When a range past the budget is given bits, the leading part is not,
    /// or touching ranges stay apart.
    #[test]
    fn bits_stop_at_their_budget() {
        let vast = Bits::over(
            [(0, 1 << 40), (1 << 41, (1 << 41) + 0x1000)].into_iter(),
            0x1000,
        );
        assert_eq!(rows(&vast), vec![(0, 0x1000)]);
        assert_eq!(vast.words.len(), 0x1000 / 64);
        let apart = (0..64u64).map(|k| (k << 20, (k << 20) + 0x1000));
        assert_eq!(Bits::over(apart, 0x4000).rows.len(), 4);
        let text = (0x1000, 0x10_1000);
        let aliases = (1..14u64).map(|k| (0x1000 + k * 0x10_0000, 0x1000 + (k + 1) * 0x10_0000));
        let aliased = Bits::over(std::iter::once(text).chain(aliases), 0x10_0400);
        assert_eq!(rows(&aliased), vec![(0x1000, 0x10_1400)]);
        assert_eq!(aliased.words.len(), 0x10_0400 / 64);
        let touching = Bits::over([(0x3000, 0x4000), (0x1000, 0x3000)].into_iter(), u64::MAX);
        assert_eq!(touching.rows.len(), 1);
        assert_eq!(touching.next(0x1000, 0x4000, false), 0x1000);
        assert_eq!(touching.next(0x1000, 0x5000, true), 0x5000);
    }

    /// A search over a short window of a long row reads the window, not the
    /// row to its end.
    ///
    /// 4,096 windows of 16 KiB over a row of 128 MiB, as the gap seeds ask
    /// of many touching sections, take under 200 ms.
    ///
    /// # Panics
    ///
    /// When a window finds a bit in empty bits, or the searches take 200 ms,
    /// as reading on to the row's end (billions of words, seconds) did.
    #[test]
    #[expect(
        clippy::disallowed_methods,
        reason = "the regression is the time a search takes, not its answer"
    )]
    fn a_search_stops_at_its_window() {
        let bits = Bits::over([(0, 128 << 20)].into_iter(), u64::MAX);
        let started = std::time::Instant::now();
        for k in 0..4096u64 {
            let lo = k * 0x4000;
            assert_eq!(bits.next(lo, lo + 0x4000, true), lo + 0x4000);
        }
        let took = started.elapsed();
        assert!(
            took < std::time::Duration::from_millis(200),
            "took {took:?}"
        );
    }

    /// The index answers as the sorted spans do at the seams between bits
    /// and sorted spans.
    ///
    /// The seams are a bits span ending where a sorted one starts, and a
    /// span in the zero-filled tail of an executable section, which no row
    /// holds.
    ///
    /// # Panics
    ///
    /// When the seam spans land on the wrong side, or a gap or a lookup
    /// disagrees with the sorted index or with the gaps written out.
    #[test]
    fn covered_answers_alike_across_its_seams() {
        let text = Section {
            vsize: 0x2000,
            ..Section::mapped(".a", 0x1000, 0, 0x1000, false, true)
        };
        let program = Program::raw(
            vec![0xcc; 0x1000],
            Arch::X86_64,
            0,
            Some(0x1000),
            vec![text],
        );
        let (seam, tail) = (
            Span {
                start: 0x2000,
                end: 0x2040,
            },
            Span {
                start: 0x2100,
                end: 0x2180,
            },
        );
        let edge = Span {
            start: 0x1f80,
            end: 0x2000,
        };
        let spans = [edge, seam, tail];
        let mixed = Covered::from_spans(Bits::new(&program), spans.iter().copied());
        assert_eq!(mixed.spans, vec![seam, tail]);
        let sorted = Covered::from_spans(Bits::default(), spans.iter().copied());
        let gap = |start, end| Span { start, end };
        assert_eq!(
            mixed.uncovered(0x1f00, 0x2200),
            vec![
                gap(0x1f00, 0x1f80),
                gap(0x2040, 0x2100),
                gap(0x2180, 0x2200)
            ]
        );
        for (lo, hi) in [
            (0x1f00, 0x2200),
            (0x1fff, 0x2041),
            (0x2000, 0x2100),
            (0, u64::MAX),
        ] {
            assert_eq!(
                mixed.uncovered(lo, hi),
                sorted.uncovered(lo, hi),
                "{lo:#x}..{hi:#x}"
            );
        }
        for p in 0x1f00..0x2200 {
            assert_eq!(mixed.contains(p), sorted.contains(p), "{p:#x}");
        }
    }
}
