//! The loosening of a PE header damaged on purpose, and the data directory
//! entries goblin walks entry by entry, hidden from its parse and given back
//! after it ([`disarm`]).

use std::borrow::Cow;

use super::*;

/// Loosens PE header fields the Windows loader ignores or goblin copies
/// unboundedly, and hides the data directory entries goblin walks entry by
/// entry ([`disarm`]), for the length of a parse.
///
/// The loader never reads the DOS stub, where a linker leaves its Rich
/// header, and reads at most sixteen data directories whatever
/// `NumberOfRvaAndSizes` states; the parser refused a whole file for one
/// flipped bit in the Rich header's `DanS` marker or a count of seventeen.
/// Section names starting with `/` are also hidden from goblin's unbounded
/// COFF string-table copy and resolved boundedly by [`section_name`].
///
/// It checks, then changes: every range is decided and saved from the file
/// as it is before any byte is written, so a range that meets another (a
/// row name over a hidden entry) saves the file's own bytes, and
/// [`Loosened::restore`] puts every one back after the parse.
///
/// # Arguments
///
/// * `bytes` - The whole file, patched in place.
///
/// # Returns
///
/// What was changed, and a note for each damaged header field.
pub(in crate::program) fn loosen_pe(bytes: &mut [u8]) -> (Loosened, Vec<String>) {
    let entries = disarm(bytes);
    let mut copy = copies(&entries);
    let (mut writes, mut notes) = loosening(bytes, copy);
    if !copy
        && mapped_below(
            bytes,
            writes.iter().map(|&(at, _)| at.saturating_add(4)).max(),
        )
    {
        copy = true;
        (writes, notes) = loosening(bytes, copy);
    }
    let mut patches = Vec::with_capacity(writes.len());
    patches.extend(writes.iter().filter_map(|&(at, _)| {
        let saved = bytes.get(at..at.checked_add(4)?)?.try_into().ok()?;
        Some(Patch { at, saved })
    }));
    for (at, value) in writes {
        if let Some(slot) = bytes.get_mut(at..at.saturating_add(4)) {
            slot.copy_from_slice(&value);
        }
    }
    for h in entries.iter().flatten().filter(|h| h.fate.zeroed()) {
        if let Some(slot) = bytes.get_mut(h.at..h.at.saturating_add(DIRECTORY_ENTRY)) {
            slot.fill(0);
        }
    }
    (
        Loosened {
            patches,
            entries,
            copy,
        },
        notes,
    )
}

/// Returns a note for each table whose address only a section row past
/// the rows `cut` reads maps: the parse finds it nowhere.
///
/// A row maps the table's address as goblin 0.10.7's `find_offset` maps it:
/// a row with file bytes, from `VirtualAddress` over a read size that
/// rounds `PointerToRawData + SizeOfRawData` up to `FileAlignment` from
/// `PointerToRawData` rounded down to a [`SECTOR`], at most `SizeOfRawData`
/// and a nonzero `VirtualSize` each rounded up to a [`PAGE`]; the first
/// such row is taken, and none maps when `FileAlignment` is no power of
/// two. The parser reads as many entries as
/// `NumberOfRvaAndSizes` states, at most sixteen; the certificate table is
/// skipped, its entry holding a file offset.
///
/// # Arguments
///
/// * `bytes` - The whole file, as the file states it.
/// * `dirs` - The file offset of the first data directory entry, just past
///   `NumberOfRvaAndSizes`.
/// * `cut` - The rows the header states and those read.
fn past_the_cut(bytes: &[u8], dirs: usize, cut: RowsCut) -> Vec<String> {
    /// The tables of the data directory slots, in slot order.
    const TABLES: [&str; 15] = [
        "export table",
        "import table",
        "resource table",
        "exception table",
        "certificate table",
        "base relocation table",
        "debug directory",
        "architecture table",
        "global pointer",
        "TLS directory",
        "load configuration",
        "bound import table",
        "import address table",
        "delay-load import table",
        "CLR header",
    ];
    let Some(table) = section_table(bytes) else {
        return Vec::new();
    };
    let align = pe_signature(bytes)
        .and_then(|sig| u32_le(bytes, sig.checked_add(24 + 36)?))
        .map(u64::from)
        .filter(|a| a.is_power_of_two());
    let Some(align) = align else {
        return Vec::new();
    };
    let page = |n: u64| n.div_ceil(PAGE) * PAGE;
    let row = |k: usize| {
        let at = table.checked_add(k.checked_mul(SECTION_ROW)?)?;
        let field = |f: usize| u32_le(bytes, at.checked_add(f)?).map(u64::from);
        let (vsize, va, raw, off) = (field(8)?, field(12)?, field(16)?, field(20)?);
        let read = ((off + raw).div_ceil(align) * align - (off & !(SECTOR - 1))).min(page(raw));
        let read = if raw == 0 {
            0
        } else if vsize == 0 {
            read
        } else {
            read.min(page(vsize))
        };
        Some(va..va + read)
    };
    let mut notes = Vec::new();
    let stated = dirs
        .checked_sub(4)
        .and_then(|at| u32_le(bytes, at))
        .and_then(|n| usize::try_from(n).ok())
        .unwrap_or(0);
    let slots = TABLES.iter().enumerate().take(stated);
    for (slot, name) in slots.filter(|&(slot, _)| slot != 4) {
        let Some(rva) = dirs
            .checked_add(slot * DIRECTORY_ENTRY)
            .and_then(|at| u32_le(bytes, at))
            .filter(|&rva| rva != 0)
        else {
            continue;
        };
        let first = (0..cut.stated)
            .map_while(row)
            .position(|r| r.contains(&u64::from(rva)));
        if let Some(k) = first.filter(|&k| k >= cut.read) {
            notes.push(format!(
                "the {name} at rva {rva:#x} lies in section row {k}, past the {} rows read: it is not read",
                cut.read
            ));
        }
    }
    notes
}

/// Tells whether a section with file bytes maps any byte below `end`, so a
/// reader of it may land on a patch there ([`Loosened::original`]).
///
/// Every patch lies in the headers, which a linker puts before every
/// section's bytes; a row maps from its `PointerToRawData` rounded down to a
/// [`SECTOR`] ([`entangled`]).
///
/// # Arguments
///
/// * `bytes` - The whole file, as the file states it.
/// * `end` - The file offset just past the last patch, `None` for none.
fn mapped_below(bytes: &[u8], end: Option<usize>) -> bool {
    end.is_some_and(|end| {
        raw_rows(bytes).any(|r| r.raw > 0 && u64::from(r.off) & !(SECTOR - 1) < from_usize(end))
    })
}

/// Returns the four-byte writes [`loosen_pe`] makes, decided on the file as
/// it is, and a note for each damaged header field.
///
/// A section row count past what the file may hold within the heap bar
/// ([`RowsCut`]) is cut to that for the parse.
///
/// # Arguments
///
/// * `bytes` - The whole file.
/// * `copy` - Whether the readers take a copy of the file
///   ([`Loosened::original`]), which the rows share the allowance with.
///
/// # Returns
///
/// Each write's file offset and the bytes it puts there, in ascending
/// offset order.
fn loosening(bytes: &[u8], copy: bool) -> (Vec<(usize, [u8; 4])>, Vec<String>) {
    /// The data directories a PE optional header has room for.
    const DIRECTORIES_MAX: u32 = 16;
    /// The Rich header's end marker.
    const RICH: [u8; 4] = *b"Rich";
    /// Bytes of the DOS header; the stub, and any Rich header, follow it.
    const DOS_HEADER: usize = 0x40;
    let mut writes = Vec::new();
    let mut notes = Vec::new();
    let Some(pe) = pe_signature(bytes) else {
        return (writes, notes);
    };
    let damaged = caught(|| goblin::pe::header::RichHeader::parse(bytes).is_err()).unwrap_or(true);
    if damaged
        && let Some(at) = bytes
            .get(DOS_HEADER..pe)
            .and_then(|stub| stub.windows(4).position(|w| w == RICH))
            .map(|k| DOS_HEADER + k)
    {
        writes.push((at, [0; 4]));
        notes.push("the Rich header in the DOS stub is damaged; it is not read".to_owned());
    }
    let count = usize::from(u16_le(bytes, pe + 6).unwrap_or(0));
    let cut = RowsCut {
        stated: count,
        read: rows_within_the_bar(bytes.len(), copy).min(count),
        len: bytes.len(),
    };
    if cut.read < count
        && let Ok(read) = u16::try_from(cut.read)
        && let Some(&[a, b]) = bytes.get(pe + 8..pe + 10)
    {
        let [lo, hi] = read.to_le_bytes();
        writes.push((pe + 6, [lo, hi, a, b]));
        notes.push(cut.note());
    }
    let opt = pe + 24;
    let table = section_table(bytes).unwrap_or(opt);
    let count_at = match u16_le(bytes, opt) {
        Some(0x10b) => Some(opt + 92),
        Some(0x20b) => Some(opt + 108),
        _ => None,
    };
    if cut.read < count
        && let Some(at) = count_at
    {
        notes.extend(past_the_cut(bytes, at.saturating_add(4), cut));
    }
    if let Some(count_at) = count_at.filter(|&at| at + 4 <= table)
        && let Some(count) = u32_le(bytes, count_at).filter(|&c| c > DIRECTORIES_MAX)
    {
        writes.push((count_at, DIRECTORIES_MAX.to_le_bytes()));
        notes.push(format!(
            "the header states {count} data directories; the loader reads {DIRECTORIES_MAX}"
        ));
    }
    let rows = cut
        .read
        .min(bytes.len().saturating_sub(table) / SECTION_ROW);
    let named = (0..rows)
        .map(|i| table + i * SECTION_ROW)
        .filter(|&row_at| bytes.get(row_at) == Some(&b'/') && row_at + 4 <= bytes.len());
    writes.reserve_exact(named.clone().count());
    writes.extend(named.map(|row_at| (row_at, [0; 4])));
    (writes, notes)
}

/// Returns the most section rows a file of `len` bytes may hold within the
/// heap bar: what the symbol allowance's heap ([`SYMBOL_BYTES`]) leaves
/// beside the copy of the file, at [`ROW_HEAP`] a row.
///
/// # Arguments
///
/// * `len` - The file's length.
/// * `copy` - Whether the readers take a copy of the file.
fn rows_within_the_bar(len: usize, copy: bool) -> usize {
    let heap = len.saturating_mul(ENTRY_HEAP) / SYMBOL_BYTES;
    heap.saturating_sub(if copy { len } else { 0 }) / ROW_HEAP
}

/// A section row count cut to what the file may hold within the heap bar.
///
/// Each row costs the load [`ROW_HEAP`] bytes of heap beside its name, and
/// a row takes 40 bytes of the file, so a table of rows alone passed the
/// bar of 8 bytes per file byte.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct RowsCut {
    /// The rows the header states.
    stated: usize,
    /// The rows read: the first ones, as many as the file may hold.
    read: usize,
    /// The file's length.
    len: usize,
}

impl RowsCut {
    /// Returns the summary's note on the rows left unread.
    fn note(self) -> String {
        format!(
            "the header states {} section rows; the first {} are read, the most a file of {} bytes holds within the heap bar",
            self.stated, self.read, self.len
        )
    }
}

/// Tells whether the readers take a copy of the file
/// ([`Loosened::original`]): an entry hidden from the parse overlaps the
/// headers it describes.
///
/// # Arguments
///
/// * `entries` - What [`disarm`] decided.
fn copies(entries: &[Option<Entry>]) -> bool {
    entries
        .iter()
        .flatten()
        .any(|h| h.fate.zeroed() && h.tangle.is_tangled())
}

/// Four bytes of the file changed for the length of a parse.
#[derive(Debug, Clone, Copy)]
pub(in crate::program) struct Patch {
    /// File offset of the first byte.
    pub(super) at: usize,
    /// What the file held there before any change.
    pub(super) saved: [u8; 4],
}

/// What [`loosen_pe`] changed in the file for the length of a parse, each
/// range saved from the file as it was before any change, and what
/// [`disarm`] decided for each data directory entry of [`HIDDEN`].
#[must_use]
#[derive(Debug)]
pub(in crate::program) struct Loosened {
    /// The four-byte patches, in ascending file-offset order.
    pub(super) patches: Vec<Patch>,
    /// One per slot of [`HIDDEN`], in its order; `None` for a slot whose
    /// entry the file leaves zero or does not reach.
    entries: [Option<Entry>; HIDDEN.len()],
    /// Whether the readers take a copy of the file ([`Loosened::original`]).
    pub(super) copy: bool,
}

impl Loosened {
    /// Returns the data directory entries zeroed for the parse, in slot
    /// order.
    pub(super) fn hidden(&self) -> impl Iterator<Item = &Entry> {
        self.entries.iter().flatten().filter(|h| h.fate.zeroed())
    }

    /// Puts back every byte [`loosen_pe`] changed and refreshes `checksum`,
    /// which was taken over the changed bytes during the parse.
    ///
    /// Every range holds what the file held before any change, so they go
    /// back in any order. When only data directory entries were zeroed, each
    /// at an even file offset, the words of each are added back to the sum
    /// in turn ([`checksum_with`]; the sum does not depend on their order);
    /// else the restored file is summed again.
    ///
    /// # Arguments
    ///
    /// * `bytes` - The whole file.
    /// * `checksum` - Declared and computed PE checksum to refresh on
    ///   restored bytes.
    pub(in crate::program) fn restore(self, bytes: &mut [u8], checksum: &mut Option<(u32, u32)>) {
        self.put_back(bytes);
        let Some((_, computed)) = checksum else {
            return;
        };
        if self.patches.is_empty() && self.hidden().all(|h| h.at % 2 == 0) {
            for h in self.hidden() {
                *computed = checksum_with(*computed, bytes.len(), &h.saved);
            }
        } else if let Some(sig) = pe_signature(bytes) {
            *computed = crate::headers::pe_checksum(bytes, sig.saturating_add(88));
        }
    }

    /// Puts back every byte [`loosen_pe`] changed.
    ///
    /// # Arguments
    ///
    /// * `bytes` - The whole file.
    fn put_back(&self, bytes: &mut [u8]) {
        for p in &self.patches {
            if let Some(slot) = bytes.get_mut(p.at..p.at.saturating_add(4)) {
                slot.copy_from_slice(&p.saved);
            }
        }
        for h in self.hidden() {
            if let Some(slot) = bytes.get_mut(h.at..h.at.saturating_add(DIRECTORY_ENTRY)) {
                slot.copy_from_slice(&h.saved);
            }
        }
    }

    /// Returns the file as it was before [`loosen_pe`] changed it.
    ///
    /// borer's own table readers ([`pe_symbols`], [`x64_pdata`],
    /// [`arm64_pdata`], the load configuration [`give_back`] reads) read it
    /// while the parse still holds the changed bytes.
    ///
    /// When an entry hidden although it overlaps the headers it describes
    /// ([`Entry::tangle`]) or a patch lies where those readers can land
    /// ([`mapped_below`]), the file is copied and given its own bytes back.
    /// Else no changed byte lies in a section's bytes, and `bytes` is
    /// borrowed.
    ///
    /// # Arguments
    ///
    /// * `bytes` - The whole file, as the parse holds it.
    pub(in crate::program) fn original<'a>(&self, bytes: &'a [u8]) -> Cow<'a, [u8]> {
        if !self.copy {
            return Cow::Borrowed(bytes);
        }
        let mut own = bytes.to_vec();
        self.put_back(&mut own);
        Cow::Owned(own)
    }
}

/// Returns `checksum`, the PE checksum of a file of `len` bytes taken while
/// some word-aligned bytes of it were zero, as taken over the file holding
/// `saved` there.
///
/// The checksum is the ones'-complement sum of the file's 16-bit words,
/// folded to 16 bits, plus its length ([`crate::headers::pe_checksum`]). That
/// sum does not depend on the order of its words: it is zero when every word
/// is, else the one value in `1..=0xffff` congruent to their sum modulo
/// `0xffff`. So the words put back join the sum taken without them, and the
/// file is not summed a second time.
///
/// # Arguments
///
/// * `checksum` - The checksum taken while the bytes were zero.
/// * `len` - The file's length in bytes.
/// * `saved` - The bytes put back, starting at an even file offset.
///
/// # Returns
///
/// The checksum of the file holding `saved`.
fn checksum_with(checksum: u32, len: usize, saved: &[u8]) -> u32 {
    let len = u32::try_from(len).unwrap_or(u32::MAX);
    let mut sum = checksum.wrapping_sub(len) & 0xffff;
    for word in saved.chunks(2) {
        sum += u32::from(u16_le(word, 0).unwrap_or(0));
        sum = (sum & 0xffff) + (sum >> 16);
    }
    sum.wrapping_add(len)
}

/// The data directory slots whose tables goblin walks entry by entry inside
/// its parse, each with the noun its warning names it by.
///
/// The export parse maps every name and address by a scan of every section
/// row and reads each name to its NUL; the TLS parse maps every callback by
/// a scan of every row, with no bound, and reads its `parse_tls_data` option
/// nowhere. No option turns either off.
const HIDDEN: [(usize, &str); 2] = [(EXPORT_SLOT, "export"), (9, "TLS")];

/// The export directory's data directory slot.
const EXPORT_SLOT: usize = 0;

/// What [`disarm`] decided for a data directory entry the file states.
#[derive(Debug, Clone, Copy)]
enum Fate {
    /// Zeroed for the length of the parse.
    Hidden,
    /// Left in place: it overlaps the headers it describes in a file whose
    /// walks are cheap.
    Kept,
}

impl Fate {
    /// Tells whether the entry is zeroed for the parse.
    fn zeroed(self) -> bool {
        match self {
            Fate::Hidden => true,
            Fate::Kept => false,
        }
    }
}

/// A non-zero data directory entry of [`HIDDEN`], as the file states it.
#[derive(Debug, Clone, Copy)]
pub(super) struct Entry {
    /// Its slot.
    slot: usize,
    /// The noun its warning names its table by ([`HIDDEN`]).
    pub(super) noun: &'static str,
    /// File offset of the entry.
    at: usize,
    /// What the entry holds in the file.
    saved: [u8; DIRECTORY_ENTRY],
    /// How the entry overlaps the headers it describes ([`entangled`]),
    /// so that zeroing it changes what they state.
    pub(super) tangle: Tangle,
    /// Whether it is zeroed for the parse.
    fate: Fate,
}

/// Decides, for each data directory entry of [`HIDDEN`] a PE states,
/// whether it is zeroed for the parse.
///
/// A zeroed entry makes the parser skip its table. The export entry always
/// is, since the parser reserves its tables at the counts the directory
/// states and borer never reads them; the TLS entry is, unless it overlaps
/// the headers it describes and the parser's walks are cheap.
///
/// The parser walks those tables inside its parse ([`HIDDEN`]); borer reads
/// them itself ([`pe_symbols`]) and never uses the parser's. The parsed
/// header gets each entry back right after the parse ([`give_back`]), so it
/// states what the file states, and the bytes once the load is done
/// ([`Loosened::restore`]); the computed checksum in
/// [`Headers`](crate::headers::Headers) is taken over the zeroed bytes
/// meanwhile.
///
/// An entry inside the section table, or in bytes a section maps, is part of
/// what the parser and the header readers read, and zeroed it would change
/// their answers ([`entangled`]). Such a TLS entry is left in place, so every
/// reader sees the file's own bytes, unless the file is longer than
/// [`ENTANGLED_LEN_MAX`] or the parser's walk of its table could cost more
/// than [`WALK_MAX`] ([`walk_cost`]). An entangled entry that is hidden all
/// the same, the export entry always, is named in a warning
/// ([`pe_symbols`]): answers read through it may be off.
///
/// # Arguments
///
/// * `bytes` - The whole file, as it is before any change.
///
/// # Returns
///
/// One per slot of [`HIDDEN`], `None` where the entry is zero or past the
/// directories the header counts.
pub(super) fn disarm(bytes: &[u8]) -> [Option<Entry>; HIDDEN.len()] {
    let mut entries = [None; HIDDEN.len()];
    for (entry, &(slot, noun)) in entries.iter_mut().zip(&HIDDEN) {
        *entry = directory_entry(bytes, slot).and_then(|(at, _)| {
            let saved: [u8; DIRECTORY_ENTRY] = bytes
                .get(at..at.checked_add(DIRECTORY_ENTRY)?)?
                .try_into()
                .ok()?;
            (saved != [0; DIRECTORY_ENTRY]).then(|| Entry {
                slot,
                noun,
                at,
                saved,
                tangle: entangled(bytes, at),
                fate: Fate::Hidden,
            })
        });
    }
    let cheap = entries.iter().flatten().any(|h| h.tangle.is_tangled())
        && bytes.len() <= ENTANGLED_LEN_MAX
        && walk_cost(bytes) <= WALK_MAX;
    for h in entries.iter_mut().flatten() {
        if cheap && h.tangle.is_tangled() && h.slot != EXPORT_SLOT {
            h.fate = Fate::Kept;
        }
    }
    entries
}

/// Longest file, in bytes (256 KiB), whose entangled TLS entry is left in
/// place for the parser ([`disarm`]).
///
/// goblin 0.10.7's TLS parse
/// (`pe/tls.rs`) reserves nothing ahead (`Vec::new` and `push`) and holds one
/// eight-byte value per callback word read: two bytes of heap per file byte
/// for a PE32's four-byte words, up to four with the slack of a vector grown
/// by doubling. [`give_back`] drops that list before borer reads its own
/// ([`read_tls`]), reserved at its exact length, two bytes of heap per file
/// byte, so the two are never held at once; the strict checks of
/// [`give_back`] ([`strict_errors`]) parse the list again only once the
/// parser's is dropped, and drop each at once. The cap holds the parser's list
/// to about 1.5 MiB at its peak. The entangled files the tests build to keep
/// their entries are at most 133,632 bytes, the one that keeps a TLS list of
/// 32,769 callbacks.
const ENTANGLED_LEN_MAX: usize = 256 << 10;

/// Most section-row checks the parser's walk of a TLS table may cost, as
/// [`walk_cost`] bounds it, before an entangled TLS entry is hidden from it
/// all the same ([`disarm`]).
///
/// A row check or a byte read costs a few nanoseconds, so 2^26 of them, about
/// 67 million, keep the worst walk left in place to a few tenths of a second.
/// The entangled files the tests build to keep their entries have a few
/// rows and runs of at most 512 bytes, and are at most 133,632 bytes long:
/// a few million.
const WALK_MAX: u64 = 1 << 26;

/// Returns the file offset of a PE's section table: the end of its optional
/// header, as `SizeOfOptionalHeader` states it.
///
/// # Arguments
///
/// * `bytes` - The whole file.
///
/// # Returns
///
/// `None` when the file has no PE signature or ends inside the COFF header.
pub(in crate::program) fn section_table(bytes: &[u8]) -> Option<usize> {
    let sig = pe_signature(bytes)?;
    let optional = usize::from(u16_le(bytes, sig.checked_add(20)?)?);
    sig.checked_add(24)?.checked_add(optional)
}

/// One section table row as the file states it: where its bytes are in the
/// file and in the image.
#[derive(Clone, Copy)]
pub(crate) struct RawRow {
    /// `SizeOfRawData`, in bytes.
    raw: u32,
    /// `PointerToRawData`, a file offset.
    off: u32,
    /// `VirtualSize`, in bytes.
    pub(crate) vsize: u32,
    /// `VirtualAddress`, an RVA.
    pub(crate) rva: u32,
}

/// Returns a PE's `NumberOfSections`.
///
/// # Arguments
///
/// * `bytes` - The image from its first byte.
///
/// # Returns
///
/// The count, `None` when the bytes have no PE signature or end before it.
pub(crate) fn section_count(bytes: &[u8]) -> Option<usize> {
    pe_signature(bytes)
        .and_then(|sig| u16_le(bytes, sig.checked_add(6)?))
        .map(usize::from)
}

/// Returns the rows of a PE's section table as the file states them, as
/// many as `NumberOfSections` counts and the file holds.
///
/// # Arguments
///
/// * `bytes` - The whole file.
///
/// # Returns
///
/// The rows in table order; none when the file has no section table.
pub(crate) fn raw_rows(bytes: &[u8]) -> impl Iterator<Item = RawRow> + '_ {
    let table = section_table(bytes);
    let count = section_count(bytes).unwrap_or(0);
    (0..count).map_while(move |k| {
        let row = bytes.get(table?.checked_add(k.checked_mul(SECTION_ROW)?)?..)?;
        Some(RawRow {
            raw: u32_le(row, 16)?,
            off: u32_le(row, 20)?,
            vsize: u32_le(row, 8)?,
            rva: u32_le(row, 12)?,
        })
    })
}

/// Tells how the data directory entry at file offset `at` overlaps the
/// headers it describes.
///
/// It does when a section with file bytes covers it, when it meets `[PointerToRawData & !0x1FF,
/// PointerToRawData + SizeOfRawData + 0x1000)`. The parser maps a section's
/// addresses from its `PointerToRawData` as stated, over a read size it
/// rounds up to at most [`PAGE`] past `SizeOfRawData`, and borer's
/// [`Layout::map`] reads no further, so that range holds every byte either
/// reads through the row; it starts a [`SECTOR`] lower than need be. It
/// does too when it reaches the section table.
///
/// # Arguments
///
/// * `bytes` - The whole file.
/// * `at` - The entry's file offset.
///
/// # Returns
///
/// [`Tangle::Free`] for every file a linker writes: its headers lie before
/// its sections' bytes.
fn entangled(bytes: &[u8], at: usize) -> Tangle {
    let start = from_usize(at);
    let end = start.saturating_add(from_usize(DIRECTORY_ENTRY));
    if raw_rows(bytes).any(|r| {
        let first = u64::from(r.off) & !(SECTOR - 1);
        let past = u64::from(r.off) + u64::from(r.raw) + PAGE;
        r.raw > 0 && first < end && start < past
    }) {
        Tangle::Mapped
    } else if section_table(bytes).is_some_and(|t| end > from_usize(t)) {
        Tangle::Rows
    } else {
        Tangle::Free
    }
}

/// How a data directory entry overlaps the headers it describes
/// ([`entangled`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Tangle {
    /// It overlaps none of them.
    Free,
    /// It reaches the section table, and no section's bytes cover it: the
    /// rows parsed over it get its bytes back and the tables read through
    /// them are read again ([`give_back`]).
    Rows,
    /// A section's bytes cover it, so a reader of that section reads the
    /// zeroes it is hidden by.
    Mapped,
}

impl Tangle {
    /// Tells whether the entry overlaps the headers it describes at all.
    fn is_tangled(self) -> bool {
        match self {
            Self::Free => false,
            Self::Rows | Self::Mapped => true,
        }
    }
}

/// Bytes the parser rounds a section's file offset down to.
const SECTOR: u64 = 0x200;

/// Returns an upper bound on what the parser's walk of any TLS table in
/// `bytes` costs, wherever the table maps, in section-row checks.
///
/// goblin 0.10.7's TLS parse (`pe/tls.rs`) maps four directory fields and
/// then at most one callback per word of the file from where
/// `AddressOfCallBacks` maps, each by a scan of every row. A failed strict
/// parse is followed by a permissive one, and [`give_back`]'s strict checks
/// ([`strict_errors`]) walk it twice more: at most 4 * (`len` / 4 + 5) *
/// `rows` = (`len` + 20) * `rows`, where 20 * `rows` is below `len` since
/// each row takes 40 bytes of the file. The bound, `len` * (`rows` +
/// `run` + 1) with `run` the longest stretch of the file without a NUL, is
/// looser than that, so a walk left in place costs at most [`WALK_MAX`].
///
/// # Arguments
///
/// * `bytes` - The whole file.
///
/// # Returns
///
/// The bound, saturated at `u64::MAX`.
fn walk_cost(bytes: &[u8]) -> u64 {
    let rows = from_usize(raw_rows(bytes).count());
    let run = bytes.split(|&b| b == 0).map(<[u8]>::len).max().unwrap_or(0);
    from_usize(bytes.len()).saturating_mul(rows.saturating_add(from_usize(run)).saturating_add(1))
}

/// Puts each data directory entry of [`HIDDEN`] the file states back into
/// the parsed header as the file states it, and into the section rows
/// parsed over it.
///
/// A hidden entry was zeroed for the parse, and a kept one may have met a
/// row-name patch ([`loosen_pe`]), so both are given back. The TLS list the
/// parser read for a kept entry is dropped: borer reads its own
/// ([`read_tls`]). The header's
/// entry holds what the file states and, beside it, the file offset just
/// past the entry (the parser's own entries hold that offset relative to the
/// optional header; nothing reads it). The parser reads the data directories
/// `NumberOfRvaAndSizes` long whatever `SizeOfOptionalHeader` states, and
/// the section table from where that size ends, so a short optional header
/// puts an entry inside the section table: each row parsed over it gets its
/// own bytes back, and the tables read through those rows are read again
/// ([`reread`]).
///
/// # Arguments
///
/// * `pe` - The parsed image.
/// * `bytes` - The file goblin parsed.
/// * `original` - The file as it was before [`loosen_pe`] changed it
///   ([`Loosened::original`]).
/// * `l` - What [`loosen_pe`] changed.
/// * `why` - What failed the strict parse, `None` when it passed: the
///   parse that succeeded was permissive. Dropped only when a table read
///   through the rows failed it and every table the strict parse reads
///   now parses through the rows given back ([`strict_errors`]).
pub(in crate::program) fn give_back<'b>(
    pe: &mut goblin::pe::PE<'b>,
    bytes: &'b [u8],
    original: &[u8],
    l: &Loosened,
    why: &mut Option<String>,
) {
    use goblin::pe::options::ParseMode;
    let strict = crate::program::file::pe_options();
    let opts = match why {
        Some(_) => crate::program::file::pe_options().with_parse_mode(ParseMode::Permissive),
        None => crate::program::file::pe_options(),
    };
    let tls = l
        .entries
        .iter()
        .flatten()
        .any(|h| h.slot != EXPORT_SLOT && !h.fate.zeroed());
    pe.tls_data = None;
    let table = section_table(bytes);
    let row_of = |h: &Entry, k: usize| {
        let rel = h.at.checked_add(k)?.checked_sub(table?)?;
        Some((rel / SECTION_ROW, rel % SECTION_ROW))
    };
    let rows = l.entries.iter().flatten().any(|h| {
        (0..DIRECTORY_ENTRY).any(|k| row_of(h, k).is_some_and(|(r, _)| r < pe.sections.len()))
    });
    let before = (why.is_some() && rows).then(|| strict_errors(pe, bytes, &strict, tls));
    for h in l.entries.iter().flatten() {
        for (k, &b) in h.saved.iter().enumerate() {
            if let Some((r, at)) = row_of(h, k)
                && let Some(row) = pe.sections.get_mut(r)
            {
                put_row_byte(row, at, b);
            }
        }
        let (Some(virtual_address), Some(size)) = (u32_le(&h.saved, 0), u32_le(&h.saved, 4)) else {
            continue;
        };
        if let Some(o) = pe.header.optional_header.as_mut()
            && let Some(slot) = o.data_directories.data_directories.get_mut(h.slot)
        {
            *slot = Some((
                h.at.saturating_add(DIRECTORY_ENTRY),
                goblin::pe::data_directories::DataDirectory {
                    virtual_address,
                    size,
                },
            ));
        }
    }
    if rows || l.copy {
        reread(pe, original, &opts);
    }
    if rows {
        let after = strict_errors(pe, bytes, &strict, tls);
        let named = before.iter().flatten().any(|b| b == &*why);
        if named && after.iter().all(Option::is_none) {
            *why = None;
        }
    }
}

/// Returns what a strict parse of each table goblin's strict parse reads
/// says through `pe`'s rows, in its order.
///
/// The tables are the debug directory, the TLS directory when its entry was
/// kept for the parse, an x64 or ARM64 exception table, the base
/// relocations, the load configuration and the CLR header: `None` for one
/// that parses or that the image lacks, a panic counted as a failure.
///
/// # Arguments
///
/// * `pe` - The parsed image.
/// * `bytes` - The file goblin parsed.
/// * `strict` - The strict parse's options.
/// * `tls` - Whether the TLS entry was kept for the parse.
#[expect(
    clippy::disallowed_methods,
    reason = "a kept TLS entry is one whose walk disarm found cheap, as the strict parse walked it"
)]
fn strict_errors(
    pe: &goblin::pe::PE<'_>,
    bytes: &[u8],
    strict: &goblin::pe::options::ParseOptions,
    tls: bool,
) -> Vec<Option<String>> {
    use goblin::pe::{
        clr::ClrData, debug::DebugData, exception::ExceptionData, header,
        load_config::LoadConfigData, relocation::RelocationData, tls::TlsData,
    };
    let Some(o) = pe.header.optional_header else {
        return Vec::new();
    };
    let (dirs, align, rows) = (
        &o.data_directories,
        o.windows_fields.file_alignment,
        &pe.sections,
    );
    let said = |e: goblin::error::Error| e.to_string();
    let check = |r: anyhow::Result<Option<String>>| r.unwrap_or_else(|e| Some(e.to_string()));
    let arm64 = match pe.header.coff_header.machine {
        header::COFF_MACHINE_X86_64 => Some(false),
        header::COFF_MACHINE_ARM64 => Some(true),
        _ => None,
    };
    vec![
        dirs.get_debug_table().and_then(|&d| {
            check(caught(|| {
                DebugData::parse_with_opts(bytes, d, rows, align, strict)
                    .err()
                    .map(said)
            }))
        }),
        dirs.get_tls_table().filter(|_| tls).and_then(|d| {
            check(caught(|| {
                TlsData::parse_with_opts(bytes, pe.image_base, d, rows, align, strict, pe.is_64)
                    .err()
                    .map(said)
            }))
        }),
        arm64
            .zip(dirs.get_exception_table())
            .and_then(|(arm64, &d)| {
                check(caught(|| {
                    let parsed = if arm64 {
                        ExceptionData::parse_arm64_with_opts(bytes, d, rows, align, strict)
                    } else {
                        ExceptionData::parse_with_opts(bytes, d, rows, align, strict)
                    };
                    parsed.err().map(said)
                }))
            }),
        dirs.get_base_relocation_table().and_then(|&d| {
            check(caught(|| {
                RelocationData::parse_with_opts(bytes, d, rows, align, strict)
                    .err()
                    .map(said)
            }))
        }),
        dirs.get_load_config_table().and_then(|&d| {
            check(caught(|| {
                LoadConfigData::parse_with_opts(bytes, d, rows, align, strict, pe.is_64)
                    .err()
                    .map(said)
            }))
        }),
        dirs.get_clr_runtime_header().and_then(|d| {
            check(caught(|| {
                ClrData::parse_with_opts(bytes, d, rows, align, strict)
                    .err()
                    .map(said)
            }))
        }),
    ]
}

/// Reads again the load configuration, the one table borer uses of the
/// parser's, through the rows [`give_back`] changed from the file's own
/// bytes.
///
/// The exception table is read by [`x64_pdata`] and [`arm64_pdata`], the
/// debug directory once the file's bytes are back ([`Late`]). It is read
/// as the parse read it, at the same bounded cost; one that fails to read
/// now is dropped, as a permissive parse drops it.
///
/// # Arguments
///
/// * `pe` - The parsed image, its rows given back.
/// * `bytes` - The file as it was before [`loosen_pe`] changed it.
/// * `opts` - The options of the parse that succeeded.
fn reread(pe: &mut goblin::pe::PE<'_>, bytes: &[u8], opts: &goblin::pe::options::ParseOptions) {
    use goblin::pe::load_config::LoadConfigData;
    let Some(o) = pe.header.optional_header else {
        return;
    };
    let (dirs, align, rows) = (
        &o.data_directories,
        o.windows_fields.file_alignment,
        &pe.sections,
    );
    pe.load_config_data = dirs.get_load_config_table().and_then(|&d| {
        caught(|| LoadConfigData::parse_with_opts(bytes, d, rows, align, opts, pe.is_64))
            .ok()?
            .ok()
    });
}

/// Sets the byte `at` bytes into the section table row `row` was parsed from.
///
/// # Arguments
///
/// * `row` - The parsed row.
/// * `at` - The byte's offset in the row, below [`SECTION_ROW`].
/// * `b` - Its value.
fn put_row_byte(row: &mut goblin::pe::section_table::SectionTable, at: usize, b: u8) {
    let set32 = |v: &mut u32, from: usize| {
        let mut le = v.to_le_bytes();
        if let Some(slot) = le.get_mut(at - from) {
            *slot = b;
        }
        *v = u32::from_le_bytes(le);
    };
    let set16 = |v: &mut u16, from: usize| {
        let mut le = v.to_le_bytes();
        if let Some(slot) = le.get_mut(at - from) {
            *slot = b;
        }
        *v = u16::from_le_bytes(le);
    };
    match at {
        0..8 => {
            if let Some(slot) = row.name.get_mut(at) {
                *slot = b;
            }
        }
        8..12 => set32(&mut row.virtual_size, 8),
        12..16 => set32(&mut row.virtual_address, 12),
        16..20 => set32(&mut row.size_of_raw_data, 16),
        20..24 => set32(&mut row.pointer_to_raw_data, 20),
        24..28 => set32(&mut row.pointer_to_relocations, 24),
        28..32 => set32(&mut row.pointer_to_linenumbers, 28),
        32..34 => set16(&mut row.number_of_relocations, 32),
        34..36 => set16(&mut row.number_of_linenumbers, 34),
        _ => set32(&mut row.characteristics, 36),
    }
}
