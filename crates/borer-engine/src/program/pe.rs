//! PE-specific reads of the file.
//!
//! They are the data directories, the section table, imports, exports and
//! the TLS directory, and the ARM64 exception data; the loosening of a
//! header damaged on purpose is [`loosen`]'s.

mod loosen;

#[cfg(test)]
pub(super) use loosen::Patch;
use loosen::Tangle;
pub(super) use loosen::{Loosened, give_back, loosen_pe};
pub(crate) use loosen::{raw_rows, section_count, section_table};

use super::{Symbol, SymbolKind, caught};
use crate::headers::{ExportsUnread, ImportName, ImportOrigins, OrdinalName, TableAllowance};
use crate::num::{from_usize, u16_le, u32_le, word_le};

/// Most descriptors and entries an import or delay-load table may name
/// before it is refused.
///
/// A module imports a few thousand names at most, and the hint/name table
/// of one DLL addresses 65,536; a directory that reaches past that is a
/// rewritten or shifted one, where every word of whatever it lands on
/// reads as an import, or a list of empty descriptors made to be walked.
const IMPORTS_MAX: u64 = 1 << 16;

/// File bytes per symbol the import, delay-load and export tables may add
/// to a load between them.
///
/// The names the tables copy come out of the name budget, two bytes per
/// file byte ([`Names`](crate::text::Names)), an ordinal's new name among
/// them ([`name_imports`]). Beside its name an entry costs the load at most
/// [`ENTRY_HEAP`] bytes of heap at once. One symbol per 20 file bytes keeps
/// a load to 2 + 117 / 20, about 7.85 bytes of heap per file byte, under the
/// bar of 8; the copy of the file the readers take when an entry hidden
/// from the parse overlaps the headers ([`Loosened::original`]), one byte
/// per file byte, the section rows ([`ROW_HEAP`] each), each import
/// descriptor read (a symbol each), the exception table's functions,
/// chunks and handlers ([`Unwinds::heap`]) and the TLS callbacks past
/// [`TLS_FLOOR`] ([`read_tls`]) are taken from the same allowance at that
/// rate. A real table spends more of the file than that on an entry.
pub(crate) const SYMBOL_BYTES: usize = 20;

/// Most heap bytes one table entry costs a load at once beside its name.
///
/// That is its [`Symbol`], reserved for its table, held twice while the next table's
/// reservation moves the vector, two marks ([`ImportMarks`]), a
/// `<name N>` placeholder and, for a delay-load import, its slot in
/// `PeTables::delay_slots`; an [`ImportName`] comes only once the moves are
/// over.
pub(super) const ENTRY_HEAP: usize = 117;

/// Heap bytes one TLS callback costs: its address in the list
/// [`read_tls`] keeps.
pub(super) const CALLBACK_HEAP: usize = 8;

/// TLS callbacks a load reads past what the tables left of its allowance
/// ([`read_tls`]), 256 heap bytes ([`CALLBACK_HEAP`]).
///
/// The loader calls them before the entry point, so tables that spent the
/// allowance must not hide them; real images register a handful. Each takes
/// a word of the file, four bytes at least, so they cost at most two heap
/// bytes per file byte of the words they take, and 256 bytes fit the 0.15
/// bytes per file byte the allowance leaves under the bar ([`SYMBOL_BYTES`])
/// in any file of 1,707 bytes or more.
const TLS_FLOOR: usize = 32;

/// Most heap bytes one section row costs a load at once beside its name.
///
/// That is goblin's row (64 bytes), borer's [`Section`](super::Section)
/// (72), reserved at the row count, the patch of a row whose name
/// [`loosen_pe`] hides (16), what the section index holds while it is
/// built (184), and a `<name N>` placeholder for a name past the budget
/// (13). The sizes are a 64-bit host's, written out so the allowance
/// and every refusal read the same on any host; a test checks each still
/// covers the structs it stands for.
pub(super) const ROW_HEAP: usize = 349;

/// Most entries an export table may name before it is refused.
///
/// An export is reached by a sixteen-bit ordinal, from the name table or
/// from the caller, so a table that claims more entries than that names
/// ones nothing can reach: the count is a damaged header, not a table.
pub(super) const EXPORTS_MAX: u32 = 1 << 16;

/// Bytes of one data directory entry: a virtual address and a size.
const DIRECTORY_ENTRY: usize = 8;

/// Bytes of one section table row.
const SECTION_ROW: usize = 40;

/// Largest section size a sane image carries (1 GiB), in memory or in the file.
pub(super) const SANE_MAX: u64 = 1 << 30;

/// Where the PE signature of an `MZ` file sits.
///
/// # Arguments
///
/// * `bytes` - The whole file.
///
/// # Returns
///
/// The file offset of `PE\0\0`, or `None` when the file has no such header.
pub(crate) fn pe_signature(bytes: &[u8]) -> Option<usize> {
    if bytes.first_chunk::<2>() != Some(b"MZ") {
        return None;
    }
    let pe = usize::try_from(u32_le(bytes, 0x3c)?).ok()?;
    (bytes.get(pe..pe.checked_add(4)?)? == b"PE\0\0").then_some(pe)
}

/// Where a data directory entry sits in the file.
///
/// # Arguments
///
/// * `bytes` - The whole file.
/// * `index` - The entry's slot: `0` export, `1` import, `5` relocation.
///
/// # Returns
///
/// The file offset of the entry's eight bytes and whether the image is
/// PE32+ (eight-byte words), or `None` when the headers do not reach that
/// slot.
pub(crate) fn directory_entry(bytes: &[u8], index: usize) -> Option<(usize, bool)> {
    let opt = pe_signature(bytes)?.checked_add(24)?;
    let (count_at, plus) = match u16_le(bytes, opt)? {
        0x10b => (opt + 92, false),
        0x20b => (opt + 108, true),
        _ => return None,
    };
    if usize::try_from(u32_le(bytes, count_at)?).ok()? <= index {
        return None;
    }
    Some((count_at + 4 + index * DIRECTORY_ENTRY, plus))
}

/// Tells whether a PE's section table is sound enough to trust a row the
/// end of the file cuts short.
///
/// A truncated download ends inside a section, and its row states more
/// bytes than the file holds; the rows themselves are intact, so the code
/// before the cut is worth keeping. A damaged section count runs the table
/// into whatever follows it, where a row is garbage that may fit the file
/// by chance: `NumberOfSections = 0xfff` on kernel32 named 763 such rows,
/// and clamping them all sent discovery through them for minutes. A table
/// that ends inside the headers and maps its sections in ascending,
/// non-overlapping order is the one a linker wrote; garbage holds neither.
///
/// # Arguments
///
/// * `bytes` - The whole file.
/// * `rows` - The section table as parsed, one entry per row the count states.
/// * `size_of_headers` - `SizeOfHeaders` from the optional header: where
///   the headers, and so the table, must end.
///
/// # Returns
///
/// `true` when the table ends within the headers and the file, and each
/// section's memory extent (its virtual size, or its raw size when that is
/// zero) ends at or before the next one's address.
pub(super) fn sound_section_table(
    bytes: &[u8],
    rows: &[goblin::pe::section_table::SectionTable],
    size_of_headers: u32,
) -> bool {
    let Some(table) = section_table(bytes) else {
        return false;
    };
    let table_end = rows
        .len()
        .checked_mul(SECTION_ROW)
        .and_then(|len| len.checked_add(table));
    let headers = usize::try_from(size_of_headers).unwrap_or(usize::MAX);
    let extent = |s: &goblin::pe::section_table::SectionTable| {
        u64::from(s.virtual_address)
            + u64::from(if s.virtual_size == 0 {
                s.size_of_raw_data
            } else {
                s.virtual_size
            })
    };
    table_end.is_some_and(|end| end <= headers.min(bytes.len()))
        && rows
            .windows(2)
            .all(|w| extent(&w[0]) <= u64::from(w[1].virtual_address))
}

/// Returns the virtual address an RVA names in an image at its preferred
/// base.
///
/// A PE32+ states its base in 64 bits the file chooses, so the base plus an
/// RVA can pass the top of the address space. An RVA that does names an
/// address there is not: its reader skips what it names, where a sum that
/// wraps answers a low address the image does not map and an unchecked one
/// overflows.
///
/// # Arguments
///
/// * `image_base` - The image's preferred load base.
/// * `rva` - An address relative to the base.
///
/// # Returns
///
/// The address, or `None` when it does not fit 64 bits.
pub(crate) fn rva_to_va(image_base: u64, rva: u32) -> Option<u64> {
    image_base.checked_add(u64::from(rva))
}

/// Splits a PE base relocation table into its blocks: each block's page
/// RVA and its two-byte entries.
///
/// The walk ends at a block whose stated size is under its 8-byte header;
/// a block the table ends inside keeps the entries the table holds and
/// ends the walk. Offsets are 64-bit, so a 32-bit host reads the same
/// blocks as a 64-bit one.
///
/// # Arguments
///
/// * `table` - The table's bytes.
pub(super) fn base_reloc_blocks(table: &[u8]) -> impl Iterator<Item = (u32, &[u8])> {
    let mut at = 0u64;
    std::iter::from_fn(move || {
        let start = usize::try_from(at).ok()?;
        let page = u32_le(table, start)?;
        let block = u32_le(table, start.checked_add(4)?)?;
        let next = at.checked_add(u64::from(block)).filter(|_| block >= 8)?;
        let end = usize::try_from(next).map_or(table.len(), |n| n.min(table.len()));
        let entries = table.get(start.checked_add(8)?..end)?;
        at = next;
        Some((page, entries))
    })
}

/// Reads a NUL-terminated name at a file offset, cut to its
/// [`head`](crate::text::head).
///
/// # Arguments
///
/// * `bytes` - The whole file.
/// * `at` - The offset of the name's first byte.
///
/// # Returns
///
/// The name's head, invalid UTF-8 replaced; `None` when the offset is past
/// the end of the file or the name is empty.
pub(super) fn c_name(bytes: &[u8], at: usize) -> Option<String> {
    name_text(name_bytes(bytes, at)?)
}

/// Returns the name `raw` spells, cut to its [`head`](crate::text::head).
///
/// # Arguments
///
/// * `raw` - The name's bytes, as [`name_bytes`] reads them.
///
/// # Returns
///
/// The head, invalid UTF-8 replaced; `None` when `raw` is empty.
fn name_text(raw: &[u8]) -> Option<String> {
    (!raw.is_empty()).then(|| crate::text::head(&String::from_utf8_lossy(raw)).to_owned())
}

/// Returns the bytes [`c_name`] reads at a file offset: up to the first NUL,
/// at most enough for [`crate::text::OUTSIDE_MAX`] + 2 four-byte UTF-8
/// scalars, borrowed from the file.
///
/// # Arguments
///
/// * `bytes` - The whole file.
/// * `at` - The offset of the name's first byte.
///
/// # Returns
///
/// The bytes, empty for an empty name; `None` when the offset is past the
/// end of the file.
fn name_bytes(bytes: &[u8], at: usize) -> Option<&[u8]> {
    /// Bytes covering [`crate::text::OUTSIDE_MAX`] + 2 four-byte UTF-8 scalars.
    const NAME_MAX: usize = (crate::text::OUTSIDE_MAX + 2) * 4;
    let rest = bytes.get(at..)?;
    let window = rest.get(..NAME_MAX).unwrap_or(rest);
    let len = window.iter().position(|&b| b == 0).unwrap_or(window.len());
    window.get(..len)
}

/// Which of a PE's two import directories a walk reads.
///
/// Both are a list of descriptors, each naming a module and a table of
/// entries, one per slot of the module's address table; they differ in the
/// descriptor's shape and in which table the entries are read from.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Imports {
    /// The import directory: 20-byte descriptors, the entries read from the
    /// lookup table, else from the address table, which must map.
    Load,
    /// The delay-load directory: 32-byte `ImgDelayDescr`s, the entries read
    /// from the name table, the addresses relative to the image base or, in
    /// an old descriptor, virtual.
    Delay,
}

impl Imports {
    /// Returns the data directory slot the table's descriptors start at.
    fn slot(self) -> usize {
        match self {
            Self::Load => 1,
            Self::Delay => 13,
        }
    }

    /// Returns the bytes of one descriptor.
    fn descriptor_len(self) -> usize {
        match self {
            Self::Load => 20,
            Self::Delay => 32,
        }
    }

    /// Returns the table's name as a note spells it.
    fn noun(self) -> &'static str {
        match self {
            Self::Load => "the import table",
            Self::Delay => "the delay-load table",
        }
    }
}

/// A descriptor as an import walk reads it.
struct Descriptor {
    /// File offset of its module's name; `None` when the name maps nowhere.
    module: Option<usize>,
    /// Whether its addresses are relative to the image base, not virtual.
    relative: bool,
    /// Where its entries are.
    entries: Entries,
}

/// Where a descriptor's entries are.
enum Entries {
    /// From file offset `table` on, the first one's slot at virtual address `slot`.
    At {
        /// File offset of the first entry.
        table: usize,
        /// Virtual address of the first entry's slot.
        slot: u64,
    },
    /// Nowhere the file holds, which the directory allows: the descriptor has none.
    Absent,
    /// Nowhere, because the address table maps nowhere: its entries are not read.
    Unmapped,
}

/// Where an entry's name is.
enum Named {
    /// The entry imports by this ordinal.
    Ordinal(u64),
    /// File offset of its hint/name entry; `None` when that maps nowhere.
    At(Option<usize>),
}

/// What an import walk meets, in table order.
enum Step {
    /// A descriptor whose entries follow, with the file offset of its
    /// module's name (`None` when that maps nowhere).
    Module(Option<usize>),
    /// An entry of the last module: its slot's virtual address and its name.
    Entry(u64, Named),
    /// Damage the walk read past.
    Damage(Damage),
}

/// Damage an import walk met, each with the file offset of the name of the
/// module it hit where there is one.
enum Damage {
    /// The directory maps nowhere.
    Unmapped,
    /// The descriptors run into the end of the file.
    Descriptors,
    /// The module's entries run into the end of the file.
    Entries(Option<usize>),
    /// The module's address table maps nowhere, so its entries are not read.
    AddressTable(Option<usize>),
}

/// How an import walk ended.
enum Walked {
    /// At the end of the table, or where damage stopped it.
    Read,
    /// Past its limit, with the count of descriptors and entries reached.
    Refused(u64),
}

/// One import directory of a PE, walked a descriptor and an entry at a time.
///
/// Each descriptor and each entry spends one unit of a limit fixed before the
/// walk starts, every address is mapped through [`Layout`], and nothing is
/// read: a walk only says what it meets, so one that counts and one that
/// reads meet the same.
struct ImportWalk<'a> {
    /// Which directory.
    kind: Imports,
    /// The file.
    bytes: &'a [u8],
    /// The sections the addresses map through.
    layout: &'a Layout<'a>,
    /// Bytes of one entry: 8 in a PE32+, else 4.
    word: usize,
    /// Most descriptors and entries the walk visits: the symbols the load
    /// has left ([`SYMBOL_BYTES`]) or [`IMPORTS_MAX`], whichever is less.
    limit: u64,
}

impl<'a> ImportWalk<'a> {
    /// Returns the walk of `kind`'s directory in `bytes`.
    ///
    /// # Arguments
    ///
    /// * `kind` - Which directory.
    /// * `bytes` - The file.
    /// * `layout` - The sections the addresses map through.
    /// * `is_64` - Whether the image is PE32+ (eight-byte entries).
    /// * `left` - Symbols the load may still add ([`SYMBOL_BYTES`]).
    fn new(kind: Imports, bytes: &'a [u8], layout: &'a Layout<'a>, is_64: bool, left: u64) -> Self {
        Self {
            kind,
            bytes,
            layout,
            word: if is_64 { 8 } else { 4 },
            limit: left.min(IMPORTS_MAX),
        }
    }

    /// Walks the directory, telling `visit` each step.
    ///
    /// The descriptors are read contiguously from where the directory maps,
    /// up to one whose name or address-table field is zero; each one's
    /// entries up to a zero word.
    ///
    /// # Arguments
    ///
    /// * `visit` - Told each descriptor, entry and damage, in table order.
    ///
    /// # Returns
    ///
    /// [`Walked::Refused`] once the descriptors and entries pass the limit,
    /// else [`Walked::Read`], damage or none.
    fn walk(&self, visit: &mut impl FnMut(Step)) -> Walked {
        let Some((entry, _)) = directory_entry(self.bytes, self.kind.slot()) else {
            return Walked::Read;
        };
        let rva = u32_le(self.bytes, entry).unwrap_or(0);
        if rva == 0
            && entry
                .checked_add(4)
                .and_then(|k| u32_le(self.bytes, k))
                .unwrap_or(0)
                == 0
        {
            return Walked::Read;
        }
        let Some(start) = self.layout.map(rva) else {
            visit(Step::Damage(Damage::Unmapped));
            return Walked::Read;
        };
        let len = self.kind.descriptor_len();
        let mut spent = 0u64;
        for k in 0usize.. {
            let Some(raw) = k
                .checked_mul(len)
                .and_then(|rel| start.off.checked_add(rel))
                .and_then(|at| self.bytes.get(at..at.checked_add(len)?))
            else {
                visit(Step::Damage(Damage::Descriptors));
                return Walked::Read;
            };
            let Some(d) = self.descriptor(raw) else {
                return Walked::Read;
            };
            spent += 1;
            if spent > self.limit {
                return Walked::Refused(spent);
            }
            match d.entries {
                Entries::Unmapped => visit(Step::Damage(Damage::AddressTable(d.module))),
                Entries::Absent => visit(Step::Module(d.module)),
                Entries::At { table, slot } => {
                    visit(Step::Module(d.module));
                    if let Some(end) = self.entries(&d, (table, slot), &mut spent, visit) {
                        return end;
                    }
                }
            }
        }
        Walked::Read
    }

    /// Walks one descriptor's entries, from file offset `table` with the
    /// first slot at virtual address `slot`, spending from `spent`.
    ///
    /// # Arguments
    ///
    /// * `d` - The descriptor, for the module its damage names.
    /// * `table` - File offset of its first entry.
    /// * `slot` - Virtual address of its first entry's slot.
    /// * `spent` - Descriptors and entries the walk has visited, raised by
    ///   each entry.
    /// * `visit` - Told each entry and damage, in table order.
    ///
    /// # Returns
    ///
    /// How the whole walk ends when it ends here, past the limit or at the
    /// end of the file; `None` when the entries end at their zero word.
    fn entries(
        &self,
        d: &Descriptor,
        (table, slot): (usize, u64),
        spent: &mut u64,
        visit: &mut impl FnMut(Step),
    ) -> Option<Walked> {
        let ordinal = if self.word == 8 { 1 << 63 } else { 1 << 31 };
        for k in 0usize.. {
            let Some(w) = k
                .checked_mul(self.word)
                .and_then(|rel| table.checked_add(rel))
                .and_then(|at| word_le(self.bytes, at, self.word))
            else {
                visit(Step::Damage(Damage::Entries(d.module)));
                return Some(Walked::Read);
            };
            if w == 0 {
                return None;
            }
            *spent += 1;
            if *spent > self.limit {
                return Some(Walked::Refused(*spent));
            }
            let named = if w & ordinal != 0 {
                Named::Ordinal(w & 0xffff)
            } else {
                Named::At(self.map(d.relative, crate::num::lo32(w) & 0x7fff_ffff))
            };
            let at = slot.wrapping_add(from_usize(k).wrapping_mul(from_usize(self.word)));
            visit(Step::Entry(at, named));
        }
        None
    }

    /// Returns the file offset of the address `v` a descriptor states.
    ///
    /// # Arguments
    ///
    /// * `relative` - Whether `v` is relative to the image base, not virtual.
    /// * `v` - The address.
    ///
    /// # Returns
    ///
    /// `None` when it lies below the image base or maps nowhere.
    fn map(&self, relative: bool, v: u32) -> Option<usize> {
        self.rva(relative, v)
            .and_then(|rva| self.layout.map(rva))
            .map(|at| at.off)
    }

    /// Returns the address `v` a descriptor states relative to the image base.
    ///
    /// # Arguments
    ///
    /// * `relative` - Whether `v` already is, not virtual.
    /// * `v` - The address.
    ///
    /// # Returns
    ///
    /// `None` when a virtual `v` lies below the image base.
    fn rva(&self, relative: bool, v: u32) -> Option<u32> {
        if relative {
            return Some(v);
        }
        self.layout.rva(u64::from(v))
    }

    /// Returns the descriptor `raw` states.
    ///
    /// # Arguments
    ///
    /// * `raw` - The descriptor's bytes, [`Imports::descriptor_len`] of them.
    ///
    /// # Returns
    ///
    /// `None` for the one that ends the list: its name or address-table
    /// field is zero.
    fn descriptor(&self, raw: &[u8]) -> Option<Descriptor> {
        /// `dlattrRva`: a delay descriptor's addresses are relative to the base.
        const RVA_ATTR: u32 = 1;
        let field = |k: usize| u32_le(raw, k).unwrap_or(0);
        match self.kind {
            Imports::Load => {
                let (lookup, name, iat) = (field(0), field(12), field(16));
                if name == 0 || iat == 0 {
                    return None;
                }
                let entries = match self.layout.map(iat) {
                    Some(slots) => Entries::At {
                        table: (lookup != 0)
                            .then(|| self.map(true, lookup))
                            .flatten()
                            .unwrap_or(slots.off),
                        slot: slots.va,
                    },
                    None => Entries::Unmapped,
                };
                Some(Descriptor {
                    module: self.map(true, name),
                    relative: true,
                    entries,
                })
            }
            Imports::Delay => {
                let (attrs, name, iat, table) = (field(0), field(4), field(12), field(16));
                if name == 0 || iat == 0 {
                    return None;
                }
                let relative = attrs & RVA_ATTR != 0;
                let slot = self
                    .rva(relative, iat)
                    .and_then(|r| rva_to_va(self.layout.base, r));
                let entries = match (self.map(relative, table), slot) {
                    (Some(table), Some(slot)) => Entries::At { table, slot },
                    _ => Entries::Absent,
                };
                Some(Descriptor {
                    module: self.map(relative, name),
                    relative,
                    entries,
                })
            }
        }
    }
}

/// The damage the import walks of one load met: the first, spelled, and how
/// many in all.
#[derive(Debug, Default)]
struct Damages {
    /// The first damage, with the table it hit.
    first: Option<String>,
    /// How many.
    count: usize,
}

impl Damages {
    /// Records damage `d` that a walk of `kind`'s table met in `bytes`.
    ///
    /// # Arguments
    ///
    /// * `kind` - The table walked.
    /// * `d` - The damage.
    /// * `bytes` - The file, where the module's name is read.
    fn note(&mut self, kind: Imports, d: &Damage, bytes: &[u8]) {
        self.count += 1;
        if self.first.is_some() {
            return;
        }
        let module = |at: &Option<usize>| {
            at.and_then(|o| c_name(bytes, o))
                .unwrap_or_else(|| "an unnamed module".to_owned())
        };
        let cause = match d {
            Damage::Unmapped => "the directory maps nowhere".to_owned(),
            Damage::Descriptors => "the descriptors run past the end of the file".to_owned(),
            Damage::Entries(at) => {
                format!("the entries of {} run past the end of the file", module(at))
            }
            Damage::AddressTable(at) => {
                format!("the address table of {} maps nowhere", module(at))
            }
        };
        self.first = Some(format!("{}: {cause}", kind.noun()));
    }

    /// Returns the summary's warning, `None` when the walks met no damage.
    fn line(&self) -> Option<String> {
        self.first.as_ref().map(|first| {
            format!(
                "the headers do not all parse ({first}; {} in all); read leniently, what does not parse is skipped",
                self.count
            )
        })
    }
}

/// Reads one import directory's entries into `symbols` as imports, unless it
/// names more descriptors and entries than its limit.
///
/// The walk runs twice: once counting, allocating nothing, and when the count
/// stays within the limit once reading. Each entry becomes `module!name` (or
/// `module!ORDINAL n`) at its own slot; a name that maps nowhere or reads
/// empty is `(unnamed)`, a module whose name maps nowhere `(unnamed)` and one
/// that reads empty the empty string, each made up and marked so.
///
/// # Arguments
///
/// * `walk` - The directory's walk.
/// * `names` - The load's name budget.
/// * `symbols` - The symbol table, appended to.
/// * `tables` - Receives the marks and, from the import directory, where
///   each module's name is.
/// * `damage` - Receives the damage the walk met.
///
/// # Returns
///
/// The count reached when the table was refused, `None` when it was read.
fn read_imports(
    walk: &ImportWalk<'_>,
    names: &mut crate::text::Names,
    symbols: &mut Vec<Symbol>,
    tables: &mut PeTables,
    damage: &mut Damages,
) -> Option<u64> {
    let mut entries = 0;
    if let Walked::Refused(n) = walk.walk(&mut |step| {
        entries += usize::from(matches!(step, Step::Entry(..)));
    }) {
        return Some(n);
    }
    symbols.reserve_exact(entries);
    tables.marks.made_name.reserve_exact(entries);
    tables.marks.made_module.reserve_exact(entries);
    let bytes = walk.bytes;
    let mut module = (String::new(), false);
    walk.walk(&mut |step| match step {
        Step::Module(at) => {
            match walk.kind {
                Imports::Load => tables.modules.push(at),
                Imports::Delay => {}
            }
            let read = at.map(|o| c_name(bytes, o).unwrap_or_default());
            module = read.map_or_else(
                || ("(unnamed)".to_owned(), true),
                |name| {
                    let empty = name.is_empty();
                    (name, empty)
                },
            );
        }
        Step::Entry(addr, named) => {
            let cut = names.cut();
            let import = match named {
                Named::Ordinal(n) => Some(format!("ORDINAL {n}")),
                Named::At(at) => at.and_then(|o| c_name(bytes, o.saturating_add(2))),
            };
            let name = names.joined(&module.0, '!', import.as_deref().unwrap_or("(unnamed)"));
            let spent = names.cut() > cut;
            if import.is_none() || spent {
                tables.marks.made_name.push(symbols.len());
            }
            if module.1 || spent {
                tables.marks.made_module.push(symbols.len());
            }
            symbols.push(Symbol {
                name,
                addr,
                kind: SymbolKind::Import,
            });
        }
        Step::Damage(d) => damage.note(walk.kind, &d, bytes),
    });
    None
}

/// Names a PE's imports by ordinal, which the import table spells
/// `module!ORDINAL n`, and records how the loader named each import the
/// file does not name whole.
///
/// Each import by ordinal takes the name of the export it is where a table
/// of the system DLLs' exports lists it, else `<module>_ord<n>`
/// ([`crate::hashing::import_ordinal_name`]), so a call to one reads as a
/// C call to a function (`ldap_initW(..)`, `certcli_ord60000(..)`). The new
/// name is cut to its [`head`](crate::text::head), and the bytes it adds are
/// taken from the name budget; past it the import keeps the name the table
/// spelled, already paid for, its ordinal still recorded.
///
/// # Arguments
///
/// * `symbols` - The program's symbols; its ordinal imports are renamed.
/// * `marks` - Which imports the loader named itself ([`pe_symbols`]).
/// * `names` - The load's name budget.
///
/// # Returns
///
/// Each import renamed as an ordinal's and each made-up one, by symbol:
/// for the import hash, which names an import by its ordinal, and for a
/// view, which says who named it. An import made up and by ordinal is made
/// up; every renamed one, a name that spells an ordinal among them, takes
/// the name's origin from the table, and one the budget left as the table
/// spelled it none.
pub(super) fn name_imports(
    symbols: &mut [Symbol],
    marks: &ImportMarks,
    names: &mut crate::text::Names,
) -> ImportOrigins {
    let imports = symbols
        .iter()
        .filter(|s| s.kind == SymbolKind::Import)
        .count();
    let mut out = Vec::with_capacity(imports);
    for (k, s) in symbols.iter_mut().enumerate() {
        if s.kind != SymbolKind::Import {
            continue;
        }
        let made = marks.made_name.binary_search(&k).is_ok();
        let module = marks.made_module.binary_search(&k).is_ok();
        let renamed = s.name.rsplit_once('!').and_then(|(dll, func)| {
            let n = func.strip_prefix("ORDINAL ")?.parse::<u16>().ok()?;
            let (name, origin) = crate::hashing::import_ordinal_name(dll, n);
            Some((
                crate::text::head(&format!("{dll}!{name}")).to_owned(),
                n,
                origin,
            ))
        });
        let (ordinal, origin) = match renamed {
            Some((name, n, origin)) => {
                let grow = name.len().saturating_sub(s.name.len());
                let fits = grow <= names.left();
                if fits {
                    names.spend(grow);
                    s.name = name;
                }
                (Some(n), fits.then_some(origin))
            }
            None if made || module => (None, None),
            None => continue,
        };
        out.push(ImportName {
            slot: s.addr,
            symbol: k,
            ordinal,
            origin: if made {
                Some(OrdinalName::Made)
            } else {
                origin
            },
            module: module.then_some(OrdinalName::Made),
        });
    }
    out.shrink_to_fit();
    ImportOrigins::new(out)
}

/// Which import symbols the loader named itself, each by its place in the
/// symbol table, in ascending order.
#[derive(Debug, Default)]
pub(super) struct ImportMarks {
    /// The imports whose name after the module the loader made up:
    /// `(unnamed)` for a name that reads nowhere or is empty, `<name N>`
    /// past the budget.
    made_name: Vec<usize>,
    /// The imports whose module's name the loader made up: `(unnamed)` for
    /// one that reads nowhere, the empty name of one that reads as nothing,
    /// `<name N>` past the budget.
    made_module: Vec<usize>,
}

/// Reads a PE's export directory into `symbols`: the named exports in
/// name-table order, then those reached by ordinal alone in ordinal order.
///
/// The directory's three tables are each mapped once through `layout` and
/// read from there, as many entries as the directory counts or the file
/// holds. A named export's address comes from the address table at its
/// ordinal-table index, and one whose index or address is missing is skipped;
/// its name is read as its head and taken through the budget, `sub_<rva>`
/// when it maps nowhere. An address-table entry no name points at, a
/// `NONAME` export, is `Ordinal_<n>` with `n` its ordinal (the index plus the
/// ordinal base); an empty one (address zero) is no export. An address inside
/// the directory's own range is a forwarder's text.
///
/// # Arguments
///
/// * `pe` - The parsed image, whose header states the directory.
/// * `bytes` - The file.
/// * `layout` - The sections the addresses map through.
/// * `names` - The load's name budget.
/// * `symbols` - The symbol table, appended to.
/// * `(left, allowance)` - Symbols the load may still add, and those it
///   could add before the other tables took theirs ([`SYMBOL_BYTES`]).
///
/// # Returns
///
/// Why the table was refused, `None` when it was read.
fn read_exports(
    pe: &goblin::pe::PE<'_>,
    bytes: &[u8],
    layout: &Layout<'_>,
    names: &mut crate::text::Names,
    symbols: &mut Vec<Symbol>,
    (left, allowance): (u64, u64),
) -> Option<ExportsUnread> {
    let dir = pe
        .header
        .optional_header
        .and_then(|o| o.data_directories.get_export_table().copied())?;
    let at = layout.map(dir.virtual_address)?.off;
    let head = bytes.get(at..at.checked_add(40)?)?;
    let field = |k: usize| u32_le(head, k).unwrap_or(0);
    let (functions, count) = (field(20), field(24));
    let most = functions.max(count);
    if most > EXPORTS_MAX {
        return Some(ExportsUnread::Ordinals(most));
    }
    let table = |rva: u32, len: u32, width: usize| {
        let start = layout.map(rva).map(|m| m.off);
        move |i: usize| -> Option<u32> {
            if i >= usize::try_from(len).ok()? {
                return None;
            }
            let at = start?.checked_add(i.checked_mul(width)?)?;
            word_le(bytes, at, width).map(crate::num::lo32)
        }
    };
    let (address, name, ordinal) = (
        table(field(28), functions, 4),
        table(field(32), count, 4),
        table(field(36), count, 2),
    );
    let end = u64::from(dir.virtual_address) + u64::from(dir.size);
    let symbol = |rva: u32, name: String| Symbol {
        name,
        addr: pe.image_base.wrapping_add(u64::from(rva)),
        kind: if (u64::from(dir.virtual_address)..end).contains(&u64::from(rva)) {
            SymbolKind::Forwarder
        } else {
            SymbolKind::Export
        },
    };
    let words = layout
        .map(field(28))
        .map_or(0, |m| bytes.len().saturating_sub(m.off) / 4);
    let mut named = vec![false; usize::try_from(functions).unwrap_or(0).min(words)];
    for o in (0usize..).map_while(&ordinal) {
        if let Some(seen) = usize::try_from(o).ok().and_then(|i| named.get_mut(i)) {
            *seen = true;
        }
    }
    let unnamed = named
        .iter()
        .enumerate()
        .filter(|&(index, seen)| !*seen && address(index).is_some_and(|rva| rva != 0));
    let wanted = u64::from(count) + from_usize(unnamed.count());
    if wanted > allowance {
        return Some(ExportsUnread::Symbols { wanted, allowance });
    }
    if wanted > left {
        return Some(ExportsUnread::Starved { wanted, left });
    }
    symbols.reserve_exact(usize::try_from(wanted).unwrap_or_default());
    for (k, ptr) in (0usize..).map_while(|k| Some((k, name(k)?))) {
        let index = ordinal(k).and_then(|o| usize::try_from(o).ok());
        let Some(rva) = index.and_then(&address) else {
            continue;
        };
        let text = layout
            .map(ptr)
            .map(|m| c_name(bytes, m.off).unwrap_or_default());
        let text = text.map_or_else(|| format!("sub_{rva:x}"), |t| names.take(&t));
        symbols.push(symbol(rva, text));
    }
    let base = u64::from(field(16));
    for (index, _) in named.iter().enumerate().filter(|(_, seen)| !**seen) {
        if let Some(rva) = address(index).filter(|&rva| rva != 0) {
            symbols.push(symbol(rva, format!("Ordinal_{}", base + from_usize(index))));
        }
    }
    None
}

/// What [`pe_symbols`] read beside the symbols.
#[derive(Debug, Default)]
pub(super) struct PeTables {
    /// Sorted slot addresses of the delay-loaded imports.
    pub(super) delay_slots: Vec<u64>,
    /// Which imports the loader named itself, for [`name_imports`].
    pub(super) marks: ImportMarks,
    /// The count of descriptors and entries the import table reached when it
    /// was refused.
    pub(super) refused_imports: Option<u64>,
    /// Why the export table was not read, `None` when it was.
    pub(super) refused_exports: Option<ExportsUnread>,
    /// The modules of the import descriptors read, sorted, each once, as the
    /// file spells them and taken through the name budget: the empty string
    /// for one whose name is empty or reads nowhere.
    pub(super) libraries: Vec<String>,
    /// File offset of each import descriptor's module name, in table order;
    /// `None` for one that maps nowhere. [`libraries()`] reads them.
    modules: Vec<Option<usize>>,
    /// Warnings for the summary: the delay-load table refused, the damage
    /// the walks met, where the TLS callback list stops early.
    pub(super) notes: Vec<String>,
    /// What [`read_tls`] read of the TLS directory.
    pub(super) tls: Tls,
    /// The symbols the tables were allowed between them.
    pub(super) allowance: TableAllowance,
    /// What the exception directory states ([`pdata`]), read first so
    /// that its heap is charged to the allowance.
    pub(super) unwinds: Unwinds,
}

/// What [`read_tls`] read of a PE's TLS directory: the callbacks travel with
/// whether they are the whole list, so no reader counts them without it.
#[derive(Debug, Default)]
pub(super) struct Tls {
    /// The callbacks, in slot order.
    callbacks: Vec<u64>,
    /// Whether `callbacks` is the whole list or only its first callbacks.
    list: crate::headers::TlsList,
    /// `AddressOfIndex`, `None` when zero or below the image base.
    index: Option<u64>,
}

impl PeTables {
    /// Moves why each table was not read, and what the tables were
    /// allowed, into the header facts `h`.
    ///
    /// # Arguments
    ///
    /// * `h` - The header facts.
    pub(super) fn refusals(&self, h: &mut crate::headers::Headers) {
        h.implausible_imports = self.refused_imports;
        h.implausible_exports = self.refused_exports;
        h.table_allowance = self.allowance;
    }
}

impl Tls {
    /// Moves what was read into the header facts `h`.
    ///
    /// # Arguments
    ///
    /// * `h` - The header facts the callbacks, their cut state and the
    ///   index go to.
    pub(super) fn fill(self, h: &mut crate::headers::Headers) {
        h.tls_callbacks = self.callbacks;
        h.tls_list = self.list;
        h.tls_index = self.index;
    }
}

/// Appends a PE's imports, named exports, ordinal-only exports and
/// delay-loaded imports to `symbols`.
///
/// The import and delay-load tables are walked through one sorted index of
/// `sections` ([`Layout`]) against their limit ([`ImportWalk`]); a table past
/// it is refused whole, and a refused import table skips the delay-load one.
/// The export table is read through the same index ([`read_exports`]), and
/// the modules' names, each place once ([`libraries()`]), and the TLS
/// directory last ([`read_tls`]). The import, export and delay-load tables of
/// a DLL, read in that order, the exports before the delay-load imports as
/// every module that imports from it reads them, and the import, delay-load
/// and export tables of any other image, its exports last (an executable's
/// are imported by no module, and a driver exports without the DLL flag),
/// share one allowance of symbols ([`SYMBOL_BYTES`]), and
/// each is refused whole past what it leaves, a table the ones before it
/// starved saying so; the TLS callbacks take what is left and
/// [`TLS_FLOOR`] more.
///
/// The exception directory is read first ([`pdata`]), its entries only as
/// far as the allowance the section rows and the copy of the file leave
/// holds them, a note naming the entries past it ([`UnwindsCut`]), and the
/// heap its tables hold is taken from the allowance before any table reads; a table
/// that would have fit without that share is named as starved, not
/// implausible ([`refused`]).
///
/// Each data directory entry hidden although it overlaps the headers it
/// describes ([`disarm`](loosen::disarm)) is named in a warning, since the header parse read
/// zeroes there; the readers here read the file's own bytes
/// ([`Loosened::original`]). The TLS directory is read from the
/// entry the parsed header states, given back after the parse
/// ([`give_back`]).
///
/// # Arguments
///
/// * `pe` - The parsed PE image.
/// * `bytes` - The file as it was before [`loosen_pe`] changed it
///   ([`Loosened::original`]).
/// * `hidden` - What [`loosen_pe`] changed.
/// * `sections` - borer's sections of the image, in declaration order.
/// * `names` - Per-load name budget.
/// * `symbols` - Output symbol table.
///
/// # Returns
///
/// What was read beside the symbols ([`PeTables`]).
pub(super) fn pe_symbols(
    pe: &goblin::pe::PE<'_>,
    bytes: &[u8],
    hidden: &Loosened,
    sections: &[super::Section],
    names: &mut crate::text::Names,
    symbols: &mut Vec<Symbol>,
) -> PeTables {
    let layout = Layout::new(pe, bytes, pe.image_base, sections);
    let copied = if hidden.copy { bytes.len() } else { 0 };
    let rows = pe.sections.len().saturating_mul(ROW_HEAP);
    let first = symbols.len();
    let tables_alone = TableAllowance {
        file: from_usize(bytes.len() / SYMBOL_BYTES),
        rows: from_usize(rows / ENTRY_HEAP),
        copy: from_usize(copied / ENTRY_HEAP),
        exceptions: 0,
    };
    let alone = tables_alone.symbols();
    let budget = usize::try_from(alone).map_or(usize::MAX, |n| n.saturating_mul(ENTRY_HEAP));
    let unwinds = pdata(pe, bytes, &layout, budget);
    let cut = unwinds.cut;
    let whole = TableAllowance {
        exceptions: from_usize(unwinds.heap().div_ceil(ENTRY_HEAP)),
        ..tables_alone
    };
    let allowance = whole.symbols();
    let left = |symbols: &[Symbol], tables: &PeTables| {
        let spent = symbols.len().saturating_sub(first) + tables.modules.len();
        allowance.saturating_sub(from_usize(spent))
    };
    let walk = |kind, left| ImportWalk::new(kind, bytes, &layout, pe.is_64, left);
    let mut tables = PeTables {
        unwinds,
        allowance: whole,
        ..PeTables::default()
    };
    let mut damage = Damages::default();
    let refused = read_imports(
        &walk(Imports::Load, left(symbols, &tables)),
        names,
        symbols,
        &mut tables,
        &mut damage,
    );
    tables.refused_imports = refused.map(|n| match walk(Imports::Load, alone).walk(&mut |_| {}) {
        Walked::Refused(alone) => alone,
        Walked::Read => n,
    });
    let dll = pe.is_lib;
    if dll {
        let room = left(symbols, &tables);
        tables.refused_exports = read_exports(pe, bytes, &layout, names, symbols, (room, alone));
    }
    if refused.is_none() {
        let room = left(symbols, &tables);
        let delay = (walk(Imports::Delay, room), walk(Imports::Delay, alone));
        read_delay(&delay, names, symbols, &mut tables, &mut damage);
    }
    if !dll {
        let room = left(symbols, &tables);
        tables.refused_exports = read_exports(pe, bytes, &layout, names, symbols, (room, alone));
    }
    tables.libraries = libraries(bytes, &tables.modules, names);
    tables.notes.extend(cut.map(|c| c.note(&tables_alone)));
    tables.notes.extend(damage.line());
    for h in hidden.hidden().filter(|h| h.tangle == Tangle::Mapped) {
        tables.notes.push(format!(
            "the {} entry was hidden from the header parse although it overlaps the headers it describes: answers read through it may be off",
            h.noun
        ));
    }
    let callbacks = usize::try_from(left(symbols, &tables)).unwrap_or(usize::MAX);
    let callbacks = callbacks.saturating_mul(ENTRY_HEAP) / CALLBACK_HEAP;
    read_tls(
        pe,
        bytes,
        &layout,
        &mut tables,
        callbacks.saturating_add(TLS_FLOOR),
    );
    tables
}

/// Reads a PE's delay-load table into `symbols` and its slots into
/// `tables` ([`read_imports`]), noting a refusal.
///
/// # Arguments
///
/// * `(walk, whole)` - The table's walk, its limit what the tables before
///   it left, and the same walk against the allowance before any table,
///   the exception table included, took its share, which says whether a
///   refusal starved the table or would have refused it alone.
/// * `names` - The load's name budget.
/// * `symbols` - The symbol table, appended to.
/// * `tables` - Where the slots and the note go.
/// * `damage` - The damage the walks met.
fn read_delay(
    (walk, whole): &(ImportWalk<'_>, ImportWalk<'_>),
    names: &mut crate::text::Names,
    symbols: &mut Vec<Symbol>,
    tables: &mut PeTables,
    damage: &mut Damages,
) {
    let first = symbols.len();
    if let Some(n) = read_imports(walk, names, symbols, tables, damage) {
        tables.notes.push(match whole.walk(&mut |_| {}) {
            Walked::Refused(alone) => refused("delay-load table", alone, &tables.allowance),
            Walked::Read => starved("delay-load table", n, &tables.allowance),
        });
    }
    tables.delay_slots = symbols
        .get(first..)
        .unwrap_or_default()
        .iter()
        .map(|s| s.addr)
        .collect();
    tables.delay_slots.sort_unstable();
}

/// Returns the modules of the import descriptors whose names lie at
/// `modules`, sorted, each once, every distinct name read once through the
/// budget.
///
/// Each place's name is read once as the bytes it spans, borrowed from the
/// file, and those are sorted and merged before any is taken: many
/// descriptors naming one name, at one place or many, cost one take, and
/// distinct names each cost one the budget bounds.
///
/// # Arguments
///
/// * `bytes` - The file.
/// * `modules` - File offset of each module's name, `None` for one that maps
///   nowhere.
/// * `names` - The load's name budget.
///
/// # Returns
///
/// The names, the empty string for one that is empty or maps nowhere.
fn libraries(
    bytes: &[u8],
    modules: &[Option<usize>],
    names: &mut crate::text::Names,
) -> Vec<String> {
    let mut raw: Vec<&[u8]> = modules
        .iter()
        .map(|at| at.and_then(|o| name_bytes(bytes, o)).unwrap_or_default())
        .collect();
    raw.sort_unstable();
    raw.dedup();
    let mut out: Vec<String> = raw
        .into_iter()
        .map(|r| names.take(&name_text(r).unwrap_or_default()))
        .collect();
    out.sort_unstable();
    out.dedup();
    out
}

/// Returns the summary's note on an import or delay-load table refused
/// whole: what the walk counted and the limit it passed.
///
/// # Arguments
///
/// * `table` - The table, as the note names it.
/// * `reached` - The descriptors and entries counted when the walk stopped,
///   one past its limit.
///
/// * `allowance` - What the load's tables were allowed.
///
/// # Returns
///
/// The note, saying which limit applied: [`IMPORTS_MAX`] or the
/// allowance before the exception table's share
/// ([`TableAllowance::alone`]), whichever is less, or, for a limit below
/// that allowance, that the tables read before it, the exception table
/// among them, starved the table ([`starved`]).
pub(crate) fn refused(table: &str, reached: u64, allowance: &TableAllowance) -> String {
    let limit = reached.saturating_sub(1);
    let alone = allowance.alone();
    let why = if limit == IMPORTS_MAX {
        "the most a table may name".to_owned()
    } else if limit < alone.symbols() {
        return starved(table, reached, allowance);
    } else {
        alone.why()
    };
    format!(
        "{table} implausible ({reached}+ descriptors and entries, past the limit of {limit}, {why}): not read"
    )
}

/// Returns the summary's note on an import or delay-load table refused
/// because the tables read before it, the exception table among them, took
/// symbols it would have fit in otherwise.
///
/// # Arguments
///
/// * `table` - The table, as the note names it.
/// * `reached` - The descriptors and entries counted when the walk stopped,
///   one past what the tables before it left.
/// * `allowance` - What the load's tables were allowed.
fn starved(table: &str, reached: u64, allowance: &TableAllowance) -> String {
    format!(
        "{table} not read: its {reached}+ descriptors and entries pass the {} the tables read before it left of the {}",
        reached.saturating_sub(1),
        allowance.why()
    )
}

/// Most TLS callbacks a list is read to ([`read_tls`]).
///
/// The loader calls every callback the list names before the entry point and
/// the format sets no bound; real images register a handful (seven at most
/// over about 7,500 system and application PEs read), so a list past it was
/// made to be walked, and the rest is not read.
const TLS_CALLBACKS_MAX: usize = 1 << 16;

/// Most callbacks kept of a TLS list that damage ends ([`read_tls`]).
///
/// A linker ends the list with a zero word, so damage says the walk is not
/// reading a list a linker wrote but whatever its address landed on: the
/// callbacks before it are believed only as far as a real list goes. A list
/// the limit cuts shows no damage and keeps what was read.
const TLS_DAMAGED_KEPT: usize = 64;

/// The TLS directory field that holds `AddressOfIndex`, counted in words.
const ADDRESS_OF_INDEX: usize = 2;

/// The TLS directory field that holds `AddressOfCallBacks`, counted in words.
const ADDRESS_OF_CALLBACKS: usize = 3;

/// What one slot of a TLS callback list holds, as [`read_tls`] reads it.
#[derive(Clone, Copy)]
enum Slot {
    /// A callback: an address in a section's span or in the mapped headers.
    Callback(u64),
    /// The list's end: a zero word, read from the file or from memory the
    /// image holds past a section's file bytes, which the loader fills with
    /// zeroes.
    End,
    /// Damage: the slot, at this address, lies in no section.
    Unmapped(u64),
    /// Damage: the slot at the first address holds the second, no address
    /// in the image.
    NotAddress(u64, u64),
}

/// Reads a PE's TLS directory into `tables`: its index and its callback
/// list, each slot mapped through `layout`, as the loader reads the list.
///
/// The entry comes from the parsed header and its stated size is not read.
/// Each field is read where its own address maps, one that maps nowhere
/// reading zero. The list is read slot by slot to a zero word, a slot past
/// its section's file bytes, damage, or one past the limit: one slot per
/// word of the file, at most [`TLS_CALLBACKS_MAX`], and no more than the
/// limit the caller gives. A first pass finds
/// where it ends, allocating nothing; a second reads that many callbacks
/// into a list of that length. A list damage ends keeps at most
/// [`TLS_DAMAGED_KEPT`] callbacks; damage and a cut are named in
/// `tables.notes`.
///
/// # Arguments
///
/// * `pe` - The parsed image.
/// * `bytes` - The file goblin parsed.
/// * `layout` - Where the image's sections lie in `bytes`.
/// * `tables` - Where the index, the callbacks and the notes go.
/// * `left` - Most callbacks the load's allowance leaves ([`SYMBOL_BYTES`]),
///   [`TLS_FLOOR`] included.
fn read_tls(
    pe: &goblin::pe::PE<'_>,
    bytes: &[u8],
    layout: &Layout<'_>,
    tables: &mut PeTables,
    left: usize,
) {
    let Some(o) = pe.header.optional_header.as_ref() else {
        return;
    };
    let Some(dir) = o
        .data_directories
        .get_tls_table()
        .filter(|d| d.virtual_address != 0)
    else {
        return;
    };
    let word = if pe.is_64 { 8 } else { 4 };
    let field = |k: usize| {
        let va = rva_to_va(layout.base, dir.virtual_address)?;
        layout.word(
            bytes,
            va.checked_add(from_usize(k.checked_mul(word)?))?,
            word,
        )
    };
    tables.tls.index = field(ADDRESS_OF_INDEX).filter(|&v| v != 0 && v >= layout.base);
    let Some(first) = field(ADDRESS_OF_CALLBACKS).filter(|&v| v != 0) else {
        return;
    };
    let headers = layout.base
        ..layout
            .base
            .saturating_add(u64::from(o.windows_fields.size_of_headers));
    let slot = |k: usize| {
        let at = first.saturating_add(from_usize(k).saturating_mul(from_usize(word)));
        tls_slot(bytes, layout, word, &headers, at)
    };
    let (words, limit) = (
        bytes.len() / word,
        (bytes.len() / word).min(TLS_CALLBACKS_MAX).min(left),
    );
    let why = if limit == TLS_CALLBACKS_MAX {
        "the most a list is read to".to_owned()
    } else if limit == words {
        "one per word of the file".to_owned()
    } else {
        format!(
            "what the tables read before it left of the {}, and {TLS_FLOOR} more",
            tables.allowance.why()
        )
    };
    let mut k = 0;
    let keep = loop {
        let damage = match slot(k) {
            Slot::Callback(_) if k == limit => {
                tables.notes.push(format!(
                    "the TLS callback list runs past {limit} entries, {why}: the rest is not read"
                ));
                tables.tls.list = crate::headers::TlsList::Cut;
                break limit;
            }
            Slot::Callback(_) => {
                k += 1;
                continue;
            }
            Slot::End => break k,
            Slot::Unmapped(at) => format!("({at:#x}), which no section holds"),
            Slot::NotAddress(at, w) => {
                format!("({at:#x}), which holds {w:#x}, no address in the image")
            }
        };
        let cut = if k > TLS_DAMAGED_KEPT {
            tables.tls.list = crate::headers::TlsList::Cut;
            format!(": only its first {TLS_DAMAGED_KEPT} callbacks are kept")
        } else {
            String::new()
        };
        tables.notes.push(format!(
            "the TLS callback list ends at slot {k} {damage}{cut}"
        ));
        break k.min(TLS_DAMAGED_KEPT);
    };
    let mut callbacks = Vec::with_capacity(keep);
    callbacks.extend((0..keep).filter_map(|k| slot(k).callback()));
    tables.tls.callbacks = callbacks;
}

impl Slot {
    /// Returns the callback the slot holds, `None` for the end or damage.
    fn callback(self) -> Option<u64> {
        match self {
            Slot::Callback(w) => Some(w),
            Slot::End | Slot::Unmapped(_) | Slot::NotAddress(..) => None,
        }
    }
}

/// Reads the TLS callback slot at `at` ([`read_tls`]).
///
/// # Arguments
///
/// * `bytes` - The file goblin parsed.
/// * `layout` - Where the image's sections lie in `bytes`.
/// * `word` - Bytes of a slot: eight in a PE32+, four in a PE32.
/// * `headers` - The addresses of the headers the loader maps.
/// * `at` - The slot's address.
///
/// # Returns
///
/// What the slot holds ([`Slot`]).
fn tls_slot(
    bytes: &[u8],
    layout: &Layout<'_>,
    word: usize,
    headers: &std::ops::Range<u64>,
    at: u64,
) -> Slot {
    match layout.word(bytes, at, word) {
        None => Slot::Unmapped(at),
        Some(0) => Slot::End,
        Some(w) if layout.holds(w) || headers.contains(&w) => Slot::Callback(w),
        Some(w) => Slot::NotAddress(at, w),
    }
}

/// What a PE's readers by raw file offset need once the file has its own
/// bytes back ([`Loosened::restore`]), so no answer they give depends on a
/// data directory entry hidden from the parse.
///
/// They are the attribute certificate table ([`crate::headers::certificates`])
/// and the debug directory's `CodeView` record.
#[derive(Debug)]
pub(super) struct Late {
    /// The certificate table's entry, as the header states it.
    certificates: Option<goblin::pe::data_directories::DataDirectory>,
    /// The debug directory's entry.
    debug: Option<goblin::pe::data_directories::DataDirectory>,
    /// The parsed rows the debug directory is mapped through; empty without
    /// one.
    rows: Vec<goblin::pe::section_table::SectionTable>,
    /// `FileAlignment`.
    file_alignment: u32,
}

impl Late {
    /// Takes what the late readers need from a parsed PE.
    ///
    /// # Arguments
    ///
    /// * `pe` - The parsed image.
    pub(super) fn of(pe: &goblin::pe::PE<'_>) -> Self {
        let o = pe.header.optional_header;
        let dirs = o.map(|o| o.data_directories);
        let debug = dirs.and_then(|d| d.get_debug_table().copied());
        Self {
            certificates: dirs.and_then(|d| d.get_certificate_table().copied()),
            rows: debug.map(|_| pe.sections.clone()).unwrap_or_default(),
            debug,
            file_alignment: o.map_or(0, |o| o.windows_fields.file_alignment),
        }
    }

    /// Reads the certificate table and the `CodeView` record from the file
    /// into `h`.
    ///
    /// The record is read as a permissive parse reads it, the mode that
    /// gives the strict parse's answer wherever that one succeeds.
    ///
    /// # Arguments
    ///
    /// * `bytes` - The whole file, every byte the parse changed put back.
    /// * `h` - The header facts: whether the file is signed, its signature
    ///   and debug id, and a warning for a certificate record that is no
    ///   signature.
    ///
    /// # Returns
    ///
    /// The PDB record the debug directory names.
    pub(super) fn read(
        self,
        bytes: &[u8],
        h: &mut crate::headers::Headers,
    ) -> Option<crate::pdb::Record> {
        let (signed, signature) =
            crate::headers::certificates(self.certificates, bytes, &mut h.lenient);
        h.signed = Some(signed);
        h.signature = signature;
        let opts =
            super::file::pe_options().with_parse_mode(goblin::pe::options::ParseMode::Permissive);
        let parse = |d| {
            goblin::pe::debug::DebugData::parse_with_opts(
                bytes,
                d,
                &self.rows,
                self.file_alignment,
                &opts,
            )
        };
        let debug = caught(|| parse(self.debug?).ok()).ok().flatten()?;
        let record = debug
            .codeview_pdb70_debug_info
            .as_ref()
            .map(crate::pdb::Record::from_debug_info);
        h.debug_id = record.as_ref().map(crate::pdb::Record::debug_id);
        record
    }
}

/// `(start, end)` virtual addresses of the code extents an unwind table
/// states, `end` exclusive.
pub(super) type Extents = Vec<(u64, u64)>;

/// Heap bytes one extent of an unwind table costs a load: its `(start, end)`.
pub(super) const EXTENT_HEAP: usize = 16;

/// Heap bytes one handler an x64 unwind table registers costs a load
/// ([`ExceptionHandler`](crate::headers::ExceptionHandler)).
pub(super) const HANDLER_HEAP: usize = 24;

/// What an image's exception directory states, each table reserved for
/// the most it may hold ([`gather`]).
#[derive(Debug, Default)]
pub(super) struct Unwinds {
    /// The functions' extents, in table order.
    pub(super) functions: Extents,
    /// The handlers the functions register, in table order.
    pub(super) handlers: Vec<crate::headers::ExceptionHandler>,
    /// The extents that are no function start, sorted: x64 chunks whose
    /// unwind info is chained, ARM64 fragments.
    pub(super) chunks: Extents,
    /// The entries past the heap bar that were not read; `None` when every
    /// entry was.
    pub(super) cut: Option<UnwindsCut>,
}

/// An exception directory read only to its first entries, the most whose
/// tables fit the heap the section rows and the copy of the file leave.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct UnwindsCut {
    /// The entries the directory holds.
    stated: usize,
    /// The entries read: the first ones.
    kept: usize,
}

impl UnwindsCut {
    /// Returns the summary's note on the entries not read: what an entry
    /// costs, and the symbols, and so the heap, left for them.
    ///
    /// # Arguments
    ///
    /// * `alone` - The tables' allowance before the exception table's
    ///   share, whose symbols the entries read fit at [`ENTRY_HEAP`] each.
    pub(super) fn note(self, alone: &TableAllowance) -> String {
        format!(
            "exception table: the first {} of {} entries are read, as many as fit at {EXTENT_HEAP} heap bytes ({} with a handler) in {ENTRY_HEAP} per symbol of {} for the file less {} for the section rows and {} for the copy of it",
            self.kept,
            self.stated,
            EXTENT_HEAP + HANDLER_HEAP,
            alone.file,
            alone.rows,
            alone.copy
        )
    }
}

/// What one exception entry adds to the tables, decided once from the
/// entry alone ([`x64_kind`], [`arm64_kind`]), so that the count that
/// reserves the tables and the read that fills them agree.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Kind {
    /// A function start that registers no handler.
    Function,
    /// A function start whose unwind info names a handler.
    Handler,
    /// An extent that is no function start.
    Chunk,
}

impl Kind {
    /// Returns the heap bytes the tables reserve for an entry of the kind.
    fn heap(self) -> usize {
        match self {
            Self::Function | Self::Chunk => EXTENT_HEAP,
            Self::Handler => EXTENT_HEAP + HANDLER_HEAP,
        }
    }
}

/// The entries of an exception directory read and what each table
/// reserves for them ([`count`]).
#[derive(Debug, Default)]
struct Counted {
    /// The leading entries read, those of no kind among them.
    kept: usize,
    /// The entries the directory holds.
    stated: usize,
    /// The functions the read entries may yield.
    functions: usize,
    /// The handlers the read entries may yield.
    handlers: usize,
    /// The chunks the read entries may yield.
    chunks: usize,
    /// The heap bytes the read entries reserve ([`Kind::heap`]).
    heap: usize,
}

/// Returns how many leading entries fit `budget` heap bytes, and what the
/// tables reserve for them.
///
/// # Arguments
///
/// * `kinds` - Each entry's kind in table order, `None` for one that adds
///   nothing.
/// * `budget` - The heap bytes the tables may hold.
fn count(kinds: impl Iterator<Item = Option<Kind>>, budget: usize) -> Counted {
    let mut c = Counted::default();
    let mut full = false;
    for kind in kinds {
        c.stated = c.stated.saturating_add(1);
        let heap = c.heap.saturating_add(kind.map_or(0, Kind::heap));
        full |= heap > budget;
        if full {
            continue;
        }
        c.heap = heap;
        c.kept = c.kept.saturating_add(1);
        let (functions, handlers, chunks) = match kind {
            Some(Kind::Function) => (1, 0, 0),
            Some(Kind::Handler) => (1, 1, 0),
            Some(Kind::Chunk) => (0, 0, 1),
            None => (0, 0, 0),
        };
        c.functions = c.functions.saturating_add(functions);
        c.handlers = c.handlers.saturating_add(handlers);
        c.chunks = c.chunks.saturating_add(chunks);
    }
    c
}

impl Unwinds {
    /// Returns the heap bytes the tables hold, at [`EXTENT_HEAP`] and
    /// [`HANDLER_HEAP`] each.
    pub(super) fn heap(&self) -> usize {
        let extents = self
            .functions
            .capacity()
            .saturating_add(self.chunks.capacity());
        extents
            .saturating_mul(EXTENT_HEAP)
            .saturating_add(self.handlers.capacity().saturating_mul(HANDLER_HEAP))
    }
}

/// One entry of an exception directory that states an extent.
enum Unwound {
    /// A function's extent and the handler it registers, if any.
    Function((u64, u64), Option<crate::headers::ExceptionHandler>),
    /// The extent of a chunk that is no function start.
    Chunk((u64, u64)),
}

/// Returns the tables of the entries `entries` yields, each reserved for
/// the most of its kind [`count`] counted.
///
/// The counts are upper bounds, so that no table grows by doubling and none
/// is held twice while it moves.
///
/// # Arguments
///
/// * `counted` - What the read entries may yield, and how many the
///   directory holds.
/// * `entries` - The entries read.
fn gather(counted: &Counted, entries: impl Iterator<Item = Unwound>) -> Unwinds {
    let mut out = Unwinds {
        functions: Vec::with_capacity(counted.functions),
        handlers: Vec::with_capacity(counted.handlers),
        chunks: Vec::with_capacity(counted.chunks),
        cut: (counted.kept < counted.stated).then_some(UnwindsCut {
            stated: counted.stated,
            kept: counted.kept,
        }),
    };
    for entry in entries {
        match entry {
            Unwound::Function(extent, handler) => {
                out.functions.push(extent);
                out.handlers.extend(handler);
            }
            Unwound::Chunk(extent) => out.chunks.push(extent),
        }
    }
    out.chunks.sort_unstable();
    out
}

/// Reads an ARM64 image's exception directory (`.pdata`): the extent of
/// every function it declares, and of every fragment.
///
/// An entry states the function's start and either packs its unwind data,
/// length included, into its second word, or points at an `.xdata` record
/// whose header states the length. A packed entry flagged as a fragment
/// describes code with no prologue, a function's separated chunk, which
/// is no function start; an entry with the reserved flag, or whose
/// `.xdata` record does not parse, states no length and is skipped, since a
/// guessed extent would misplace the function's end. A record's address is
/// mapped through one sorted index of borer's sections ([`Layout`]), so an
/// entry costs a binary search, not a scan of the section table.
///
/// # Arguments
///
/// * `pe` - The parsed image; no exception directory states nothing.
/// * `bytes` - The file as it was before [`loosen_pe`] changed it
///   ([`Loosened::original`]).
/// * `layout` - The image's sections in `bytes`.
/// * `budget` - The heap bytes the tables may hold: the entries past it are
///   not read ([`count`]).
///
/// # Returns
///
/// The functions and, as chunks, the fragments; no handlers. Reading the
/// directory can panic in goblin on a damaged file, so the caller runs
/// this under [`caught`].
pub(super) fn arm64_pdata(
    pe: &goblin::pe::PE<'_>,
    bytes: &[u8],
    layout: &Layout<'_>,
    budget: usize,
) -> Unwinds {
    use goblin::pe::exception::Arm64UnwindInfo;
    let Some(o) = pe.header.optional_header else {
        return Unwinds::default();
    };
    let (dirs, align) = (&o.data_directories, o.windows_fields.file_alignment);
    let permissive = crate::program::file::pe_options()
        .with_parse_mode(goblin::pe::options::ParseMode::Permissive);
    let Some(Ok(ex)) = dirs.get_exception_table().map(|&d| {
        goblin::pe::exception::ExceptionData::parse_arm64_with_opts(
            bytes,
            d,
            &pe.sections,
            align,
            &permissive,
        )
    }) else {
        return Unwinds::default();
    };
    let base = layout.base;
    let entry = |rf: goblin::pe::exception::Arm64RuntimeFunction| {
        let kind = arm64_kind(rf.flag())?;
        let len = if rf.flag() == goblin::pe::exception::ARM64_PDATA_REF_TO_FULL_XDATA {
            let at = layout.map(rf.unwind_data_rva())?;
            Arm64UnwindInfo::parse(bytes, at.off)
                .ok()?
                .header
                .function_length()
        } else {
            rf.function_length()
        };
        let start = base.checked_add(u64::from(rf.begin_address))?;
        let end = start
            .checked_add(u64::from(len))
            .filter(|&end| end > start)?;
        Some(match kind {
            Kind::Chunk => Unwound::Chunk((start, end)),
            Kind::Function | Kind::Handler => Unwound::Function((start, end), None),
        })
    };
    let rows = || ex.functions_arm64().flatten();
    let counted = count(rows().map(|rf| arm64_kind(rf.flag())), budget);
    gather(&counted, rows().take(counted.kept).filter_map(entry))
}

/// Returns what an ARM64 exception entry adds by its flag: a packed
/// function or one whose `.xdata` record states it a function, a packed
/// fragment a chunk, and the reserved flag nothing.
///
/// # Arguments
///
/// * `flag` - The entry's two-bit flag.
fn arm64_kind(flag: u32) -> Option<Kind> {
    use goblin::pe::exception::{
        ARM64_PDATA_PACKED_UNWIND_FRAGMENT, ARM64_PDATA_PACKED_UNWIND_FUNCTION,
        ARM64_PDATA_REF_TO_FULL_XDATA,
    };
    match flag {
        ARM64_PDATA_PACKED_UNWIND_FUNCTION | ARM64_PDATA_REF_TO_FULL_XDATA => Some(Kind::Function),
        ARM64_PDATA_PACKED_UNWIND_FRAGMENT => Some(Kind::Chunk),
        _ => None,
    }
}

/// Returns what an x64 or ARM64 image's exception directory states.
///
/// Those are its functions, the handlers they register, and the chunks
/// that are no function start ([`x64_pdata`], [`arm64_pdata`]); nothing
/// for another machine or a directory whose read panics in goblin.
///
/// # Arguments
///
/// * `pe` - The parsed image.
/// * `bytes` - The file as it was before [`loosen_pe`] changed it
///   ([`Loosened::original`]).
/// * `layout` - The image's sections in `bytes`.
/// * `budget` - The heap bytes the tables may hold: the entries past it are
///   not read ([`count`]).
fn pdata(pe: &goblin::pe::PE<'_>, bytes: &[u8], layout: &Layout<'_>, budget: usize) -> Unwinds {
    use goblin::pe::header::{COFF_MACHINE_ARM64, COFF_MACHINE_X86_64};
    let read = match pe.header.coff_header.machine {
        COFF_MACHINE_X86_64 => x64_pdata,
        COFF_MACHINE_ARM64 => arm64_pdata,
        _ => return Unwinds::default(),
    };
    caught(|| read(pe, bytes, layout, budget)).unwrap_or_default()
}

/// Returns what an x64 image's exception directory states: its functions,
/// the handlers they register, and the chunks whose unwind info is chained.
///
/// The entries are read from where borer's sections place the directory, as
/// many as the stated size holds up to the end of the file, and every unwind
/// address is mapped through one sorted index of those sections ([`Layout`]),
/// so an entry costs a binary search, not a scan of the section table.
///
/// # Arguments
///
/// * `pe` - The parsed image; no exception directory states nothing.
/// * `bytes` - The file as it was before [`loosen_pe`] changed it
///   ([`Loosened::original`]).
/// * `layout` - The image's sections in `bytes`.
/// * `budget` - The heap bytes the tables may hold: the entries past it are
///   not read ([`count`]).
///
/// # Returns
///
/// The tables read. Each entry's kind comes from its unwind info's first
/// byte alone ([`x64_kind`]), and goblin parses only the unwind info of an
/// entry that names a handler, so the caller runs this under [`caught`].
pub(super) fn x64_pdata(
    pe: &goblin::pe::PE<'_>,
    bytes: &[u8],
    layout: &Layout<'_>,
    budget: usize,
) -> Unwinds {
    use goblin::pe::exception::UnwindHandler::{ExceptionHandler, TerminationHandler};
    use goblin::pe::exception::UnwindInfo;
    let Some(table) = pe
        .header
        .optional_header
        .and_then(|o| o.data_directories.get_exception_table().copied())
    else {
        return Unwinds::default();
    };
    let base = layout.base;
    let Some(dir) = layout
        .map(table.virtual_address)
        .zip(usize::try_from(table.size).ok())
        .map(|(at, len)| Directory {
            rva: table.virtual_address,
            off: at.off,
            len,
        })
    else {
        return Unwinds::default();
    };
    let held = dir.len.min(bytes.len().saturating_sub(dir.off));
    let rows = || {
        (0..held / RUNTIME_FUNCTION_LEN).filter_map(|k| {
            let rf = dir.at(bytes, k.checked_mul(RUNTIME_FUNCTION_LEN)?)?;
            let extent = rva_to_va(base, rf.begin_address)
                .zip(rva_to_va(base, rf.end_address))
                .filter(|(start, end)| start < end)?;
            Some((rf, extent))
        })
    };
    let info = |rf| {
        let at = unwind_rva(bytes, rf, dir).and_then(|rva| layout.map(rva))?;
        Some((at, x64_kind(*bytes.get(at.off)?)))
    };
    let kind = |rf| info(rf).map_or(Kind::Function, |(_, kind)| kind);
    let counted = count(rows().map(|(rf, _)| Some(kind(rf))), budget);
    let entry = |(rf, extent): (_, (u64, u64))| {
        let at = match info(rf) {
            Some((at, Kind::Handler)) => at,
            Some((_, Kind::Chunk)) => return Unwound::Chunk(extent),
            Some((_, Kind::Function)) | None => return Unwound::Function(extent, None),
        };
        let handler = match UnwindInfo::parse(bytes, at.off)
            .ok()
            .and_then(|u| u.handler)
        {
            Some(ExceptionHandler(handler, data) | TerminationHandler(handler, data)) => {
                let off = (data.as_ptr() as usize).wrapping_sub(bytes.as_ptr() as usize);
                off.checked_sub(at.off)
                    .and_then(|rel| at.va.checked_add(from_usize(rel)))
                    .zip(rva_to_va(base, handler))
                    .map(|(data, handler)| crate::headers::ExceptionHandler {
                        function: extent.0,
                        handler,
                        data,
                    })
            }
            None => None,
        };
        Unwound::Function(extent, handler)
    };
    gather(&counted, rows().take(counted.kept).map(entry))
}

/// Returns what an x64 exception entry adds by its unwind info's first
/// byte.
///
/// The byte is read as goblin reads it: of a version other than 1 or 2
/// the entry is a function, chained a chunk, else a function that names a
/// handler when its flags say so.
///
/// # Arguments
///
/// * `head` - The unwind info's first byte: the version in its low three
///   bits, the flags above them.
fn x64_kind(head: u8) -> Kind {
    let flags = head >> 3;
    if !matches!(head & UNWIND_VERSION, 1 | 2) {
        Kind::Function
    } else if flags & UNW_CHAINED != 0 {
        Kind::Chunk
    } else if flags & UNW_HANDLER != 0 {
        Kind::Handler
    } else {
        Kind::Function
    }
}

/// The bits of an x64 unwind info's first byte that state its version.
const UNWIND_VERSION: u8 = 0b111;

/// `UNW_FLAG_EHANDLER | UNW_FLAG_UHANDLER`: the unwind info names a handler.
const UNW_HANDLER: u8 = 0b011;

/// `UNW_FLAG_CHAININFO`: the unwind info chains to another entry's.
const UNW_CHAINED: u8 = 0b100;

/// Bytes of one x64 `RUNTIME_FUNCTION` entry.
const RUNTIME_FUNCTION_LEN: usize = 12;

/// The most unwind-info indirections [`unwind_rva`] follows; the linker writes one at most.
const UNWIND_HOPS_MAX: usize = 8;

/// The most bytes, a page, a section's raw size rounds up to for the Windows loader.
const PAGE: u64 = 0x1000;

/// Where an address of the image lies in the file.
#[derive(Clone, Copy)]
struct Mapped {
    /// Its file offset.
    off: usize,
    /// The virtual address.
    va: u64,
}

/// How the Windows loader places an image's data in its file: borer's sections, one sorted
/// index of them, and the alignment a section's raw size rounds up to.
pub(super) struct Layout<'s> {
    /// borer's sections of the image, in declaration order.
    sections: &'s [super::Section],
    /// The rows of `sections`, built from them ([`super::Program::index_sections`]).
    index: Vec<super::SectionRow>,
    /// The image base the addresses are relative to.
    base: u64,
    /// The bytes a section's raw size rounds up to: the file alignment, at most a [`PAGE`],
    /// `1` when the header's is not a power of two.
    unit: u64,
    /// The bytes a section's span rounds up to in memory: the section alignment, `1` when the
    /// header's is not a power of two.
    page: u64,
    /// `SizeOfImage`: the bytes the loader maps from the image base.
    image_size: u64,
    /// The file's length in bytes.
    file_len: u64,
}

impl<'s> Layout<'s> {
    /// Returns the layout of `pe`'s sections in `bytes`, their index built once.
    ///
    /// # Arguments
    ///
    /// * `pe` - The parsed image, whose header states the file and section alignments.
    /// * `bytes` - The file goblin parsed.
    /// * `base` - The image base the addresses are relative to.
    /// * `sections` - borer's sections of the image, in declaration order.
    fn new(
        pe: &goblin::pe::PE<'_>,
        bytes: &[u8],
        base: u64,
        sections: &'s [super::Section],
    ) -> Self {
        let align = |field: fn(&goblin::pe::optional_header::WindowsFields) -> u32| {
            pe.header
                .optional_header
                .map(|o| u64::from(field(&o.windows_fields)))
                .filter(|align| align.is_power_of_two())
                .unwrap_or(1)
        };
        Self {
            sections,
            index: super::Program::index_sections(sections),
            base,
            unit: align(|w| w.file_alignment).min(PAGE),
            page: align(|w| w.section_alignment),
            image_size: pe
                .header
                .optional_header
                .map_or(0, |o| u64::from(o.windows_fields.size_of_image)),
            file_len: from_usize(bytes.len()),
        }
    }

    /// Tells whether the image holds the address `va`: a section's span, file-backed or not,
    /// or the rest of the span's last page ([`Layout::tail_end`]), which the loader maps and
    /// fills with zeroes; one binary search of the index.
    ///
    /// # Arguments
    ///
    /// * `va` - A virtual address.
    fn holds(&self, va: u64) -> bool {
        super::stretch_at(self.sections, &self.index, va)
            .is_some_and(|(s, end)| va < end || self.tail_end(s, end).is_some_and(|t| va < t))
    }

    /// Returns where the zero-filled rest of a section's last page ends: the section's address
    /// relative to the image base plus its span rounded up to the section alignment
    /// ([`Layout::page`]), never past `SizeOfImage`.
    ///
    /// The next section starts at or past it, since `end` is where the stretch of the index
    /// ends.
    ///
    /// # Arguments
    ///
    /// * `s` - The section.
    /// * `end` - One past the last address of its span.
    ///
    /// # Returns
    ///
    /// The virtual address one past the tail, or `None` when the section's address is not a
    /// multiple of the alignment, so the header's alignment cannot be the loader's, or a sum
    /// overflows.
    fn tail_end(&self, s: &super::Section, end: u64) -> Option<u64> {
        let rva = s.va.0.checked_sub(self.base)?;
        if !rva.is_multiple_of(self.page) {
            return None;
        }
        let len = end
            .checked_sub(s.va.0)?
            .checked_next_multiple_of(self.page)?;
        self.base
            .checked_add(rva.checked_add(len)?.min(self.image_size))
    }

    /// Returns the address `va` relative to the image base.
    ///
    /// # Returns
    ///
    /// `None` when it lies below the image base or more than 32 bits past it.
    fn rva(&self, va: u64) -> Option<u32> {
        u32::try_from(va.checked_sub(self.base)?).ok()
    }

    /// Returns the little-endian word of `width` bytes, at most eight, the loaded image holds
    /// at `va`.
    ///
    /// Each byte is read where its own address lies ([`Layout::map`]): from the file where a
    /// section's file bytes hold it, as zero where the image holds it but the file does not
    /// ([`Layout::holds`]), as the loader fills a section past its raw data.
    ///
    /// # Returns
    ///
    /// `None` when the image does not hold one of the bytes.
    fn word(&self, bytes: &[u8], va: u64, width: usize) -> Option<u64> {
        let mut le = [0u8; 8];
        for (k, b) in le.iter_mut().enumerate().take(width) {
            let at = va.checked_add(from_usize(k))?;
            match self.rva(at).and_then(|rva| self.map(rva)) {
                Some(m) => *b = *bytes.get(m.off)?,
                None if self.holds(at) => {}
                None => return None,
            }
        }
        Some(u64::from_le_bytes(le))
    }

    /// Returns where the address `rva`, relative to the image base, lies in the file.
    ///
    /// Past a section's raw size the loader reads on to the file alignment, so this does too,
    /// where [`super::Program::va_to_offset`] stops at the raw size.
    ///
    /// # Returns
    ///
    /// `None` when no file-backed section holds the address, it lies past the section's raw
    /// size rounded up to [`Layout::unit`], or past the end of the file.
    fn map(&self, rva: u32) -> Option<Mapped> {
        let va = rva_to_va(self.base, rva)?;
        let s = super::section_in(self.sections, &self.index, va)?;
        let rel = va.checked_sub(s.va.0)?;
        let off = s.file_off.0.checked_add(rel)?;
        let read = s.file_size.checked_next_multiple_of(self.unit)?;
        if rel >= read || off >= self.file_len {
            return None;
        }
        Some(Mapped {
            off: usize::try_from(off).ok()?,
            va,
        })
    }
}

/// An x64 image's exception directory, where an indirect unwind address must land.
#[derive(Clone, Copy)]
struct Directory {
    /// Its address, relative to the image base.
    rva: u32,
    /// Its file offset.
    off: usize,
    /// Its length in bytes, as the data directory states it.
    len: usize,
}

impl Directory {
    /// Returns the entry `rel` bytes into the directory, read from `bytes`.
    ///
    /// # Returns
    ///
    /// `None` when the file ends before the entry does.
    fn at(self, bytes: &[u8], rel: usize) -> Option<goblin::pe::exception::RuntimeFunction> {
        let at = self.off.checked_add(rel)?;
        Some(goblin::pe::exception::RuntimeFunction {
            begin_address: u32_le(bytes, at)?,
            end_address: u32_le(bytes, at.checked_add(4)?)?,
            unwind_info_address: u32_le(bytes, at.checked_add(8)?)?,
        })
    }

    /// Returns the entry that starts at `rva`, read from `bytes`.
    ///
    /// # Returns
    ///
    /// `None` when `rva` is not the start of an entry inside the directory, or the file
    /// ends before the entry does.
    fn entry(self, bytes: &[u8], rva: u32) -> Option<goblin::pe::exception::RuntimeFunction> {
        let rel = usize::try_from(rva.checked_sub(self.rva)?).ok()?;
        if rel >= self.len || rel % RUNTIME_FUNCTION_LEN != 0 {
            return None;
        }
        self.at(bytes, rel)
    }
}

/// Returns the address of the x64 entry `rf`'s unwind info: its own, or that of the entry its
/// odd unwind address names, followed at most [`UNWIND_HOPS_MAX`] times.
///
/// goblin's `get_unwind_info` follows the same chain with no bound and maps each address by
/// scanning the section table; this follows it in place inside the exception directory.
///
/// # Arguments
///
/// * `bytes` - The file goblin parsed.
/// * `rf` - The `.pdata` entry.
/// * `dir` - Where the directory lies.
///
/// # Returns
///
/// The even address, relative to the image base, or `None` when a hop leaves the directory
/// or the chain is longer than the bound.
fn unwind_rva(
    bytes: &[u8],
    mut rf: goblin::pe::exception::RuntimeFunction,
    dir: Directory,
) -> Option<u32> {
    for _ in 0..UNWIND_HOPS_MAX {
        if rf.unwind_info_address & 1 == 0 {
            break;
        }
        rf = dir.entry(bytes, rf.unwind_info_address & !1)?;
    }
    (rf.unwind_info_address & 1 == 0).then_some(rf.unwind_info_address)
}

/// Resolves one PE section's name under `names`, reading `/N` and `//` COFF
/// string-table entries boundedly without scanning past the row cap.
///
/// # Arguments
///
/// * `pe` - The parsed PE object.
/// * `bytes` - The file image (with `/` section headers zeroed by [`loosen_pe`]).
/// * `loosened` - What [`loosen_pe`] changed, its patches sorted by offset.
/// * `idx` - Index of `s` in `pe.sections`.
/// * `s` - The parsed section row.
/// * `names` - Per-load name budget.
///
/// # Returns
///
/// The budgeted section name, or the raw 8-byte header text when an indirect
/// offset cannot be resolved.
pub(super) fn section_name(
    pe: &goblin::pe::PE<'_>,
    bytes: &[u8],
    loosened: &Loosened,
    idx: usize,
    s: &goblin::pe::section_table::SectionTable,
    names: &mut crate::text::Names,
) -> String {
    let mut raw = s.name;
    if let Some(table) = section_table(bytes)
        && let Some(row_at) = idx
            .checked_mul(SECTION_ROW)
            .and_then(|off| table.checked_add(off))
        && let Ok(k) = loosened.patches.binary_search_by_key(&row_at, |p| p.at)
        && let Some(p) = loosened.patches.get(k)
    {
        raw[..4].copy_from_slice(&p.saved);
    }
    let end = raw.iter().position(|&b| b == 0).unwrap_or(raw.len());
    let inline = &raw[..end];
    if inline.first() == Some(&b'/')
        && let Some(resolved) = coff_section_name(pe, bytes, inline)
    {
        return names.take(resolved);
    }
    match std::str::from_utf8(inline) {
        Ok(valid) => names.take(valid),
        Err(_) => names.take(&String::from_utf8_lossy(inline)),
    }
}

/// Reads the bounded UTF-8 prefix a `/N` or `//` COFF section header names.
///
/// # Arguments
///
/// * `pe` - The parsed PE object.
/// * `bytes` - The file image.
/// * `inline` - Raw section header bytes up to its first NUL, starting with `/`.
///
/// # Returns
///
/// A slice of `bytes` long enough for [`crate::text::head`], or `None` when
/// the offset or target string is invalid or out of range.
fn coff_section_name<'a>(
    pe: &goblin::pe::PE<'_>,
    bytes: &'a [u8],
    inline: &[u8],
) -> Option<&'a str> {
    /// Most UTF-8 bytes needed to cover `OUTSIDE_MAX + 1` code points.
    const SCAN_MAX: usize = (crate::text::OUTSIDE_MAX + 2) * 4;
    let str_off = if let Some(b64) = inline.strip_prefix(b"//") {
        if b64.is_empty() || b64.len() > 6 {
            return None;
        }
        let mut val = 0u64;
        for &c in b64 {
            let digit = match c {
                b'A'..=b'Z' => c - b'A',
                b'a'..=b'z' => c - b'a' + 26,
                b'0'..=b'9' => c - b'0' + 52,
                b'+' => 62,
                b'/' => 63,
                _ => return None,
            };
            val = val * 64 + u64::from(digit);
        }
        usize::try_from(val).ok()?
    } else {
        let dec = inline.strip_prefix(b"/")?;
        if dec.is_empty() || !dec.iter().all(u8::is_ascii_digit) {
            return None;
        }
        std::str::from_utf8(dec).ok()?.parse::<usize>().ok()?
    };
    if str_off < 4 {
        return None;
    }
    let sym_at = usize::try_from(pe.header.coff_header.pointer_to_symbol_table).ok()?;
    if sym_at == 0 {
        return None;
    }
    let sym_bytes = usize::try_from(pe.header.coff_header.number_of_symbol_table)
        .ok()?
        .checked_mul(18)?;
    let strtab_at = sym_at.checked_add(sym_bytes)?;
    let size_bytes: [u8; 4] = bytes
        .get(strtab_at..strtab_at.checked_add(4)?)?
        .try_into()
        .ok()?;
    let table_size = usize::try_from(u32::from_le_bytes(size_bytes)).ok()?;
    if str_off >= table_size {
        return None;
    }
    let avail = bytes.get(strtab_at..)?.len().min(table_size);
    let tail = bytes.get(strtab_at..strtab_at + avail)?.get(str_off..)?;
    let window = &tail[..tail.len().min(SCAN_MAX)];
    if let Some(nul) = window.iter().position(|&b| b == 0) {
        return std::str::from_utf8(&window[..nul]).ok();
    }
    if tail.len() < SCAN_MAX {
        return None;
    }
    match std::str::from_utf8(window) {
        Ok(s) => Some(s),
        Err(e) if e.error_len().is_none() => std::str::from_utf8(&window[..e.valid_up_to()]).ok(),
        Err(_) => None,
    }
}
