//! PE-specific reads of the file: the data directories, the section table,
//! imports and exports, the ARM64 exception data, and the loosening of a
//! header damaged on purpose.

use std::collections::BTreeSet;

use super::{Symbol, SymbolKind, caught};
use crate::headers::{ImportName, ImportOrigins, OrdinalName};
use crate::num::{from_usize, u16_le, u32_le};

/// Loosens PE header fields the Windows loader ignores or goblin copies
/// unboundedly, for the length of a parse.
///
/// The loader never reads the DOS stub, where a linker leaves its Rich
/// header, and reads at most sixteen data directories whatever
/// `NumberOfRvaAndSizes` states; the parser refused a whole file for one
/// flipped bit in the Rich header's `DanS` marker or a count of seventeen.
/// Section names starting with `/` are also hidden from goblin's unbounded
/// COFF string-table copy and resolved boundedly by [`section_name`];
/// [`restore`] puts every patched byte back after the parse.
///
/// # Arguments
///
/// * `bytes` - The whole file, patched in place.
///
/// # Returns
///
/// What was patched, in ascending file-offset order, and a note for each
/// damaged header field.
pub(super) fn loosen_pe(bytes: &mut [u8]) -> (Vec<Patch>, Vec<String>) {
    /// The data directories a PE optional header has room for.
    const DIRECTORIES_MAX: u32 = 16;
    /// The Rich header's end marker.
    const RICH: [u8; 4] = *b"Rich";
    /// Bytes of the DOS header; the stub, and any Rich header, follow it.
    const DOS_HEADER: usize = 0x40;
    let mut patches = Vec::new();
    let mut notes = Vec::new();
    let Some(pe) = pe_signature(bytes) else {
        return (patches, notes);
    };
    let damaged = caught(|| goblin::pe::header::RichHeader::parse(bytes).is_err()).unwrap_or(true);
    if damaged
        && let Some(at) = bytes
            .get(DOS_HEADER..pe)
            .and_then(|stub| stub.windows(4).position(|w| w == RICH))
            .map(|k| DOS_HEADER + k)
        && let Some(slot) = bytes.get_mut(at..at + 4)
    {
        patches.push(Patch::zeroed(at, slot));
        notes.push("the Rich header in the DOS stub is damaged; it is not read".to_owned());
    }
    let opt = pe + 24;
    let optional = usize::from(u16_le(bytes, pe + 20).unwrap_or(0));
    let table = opt.saturating_add(optional);
    let count_at = match u16_le(bytes, opt) {
        Some(0x10b) => Some(opt + 92),
        Some(0x20b) => Some(opt + 108),
        _ => None,
    };
    if let Some(count_at) = count_at.filter(|&at| at + 4 <= table)
        && let Some(count) = u32_le(bytes, count_at).filter(|&c| c > DIRECTORIES_MAX)
        && let Some(slot) = bytes.get_mut(count_at..count_at + 4)
    {
        let saved = Patch::zeroed(count_at, slot);
        slot.copy_from_slice(&DIRECTORIES_MAX.to_le_bytes());
        patches.push(saved);
        notes.push(format!(
            "the header states {count} data directories; the loader reads {DIRECTORIES_MAX}"
        ));
    }
    let count = usize::from(u16_le(bytes, pe + 6).unwrap_or(0));
    let rows = count.min(bytes.len().saturating_sub(table) / SECTION_ROW);
    for i in 0..rows {
        let row_at = table + i * SECTION_ROW;
        if bytes.get(row_at) == Some(&b'/')
            && let Some(slot) = bytes.get_mut(row_at..row_at + 4)
        {
            patches.push(Patch::zeroed(row_at, slot));
        }
    }
    (patches, notes)
}

/// Four bytes of the file changed for the length of a parse.
#[derive(Debug, Clone, Copy)]
pub(super) struct Patch {
    /// File offset of the first byte.
    pub(super) at: usize,
    /// What the bytes held.
    pub(super) saved: [u8; 4],
}

impl Patch {
    /// Saves four bytes and zeroes them.
    ///
    /// # Arguments
    ///
    /// * `at` - The bytes' file offset.
    /// * `slot` - The four bytes, zeroed in place.
    pub(super) fn zeroed(at: usize, slot: &mut [u8]) -> Patch {
        let mut saved = [0u8; 4];
        saved.copy_from_slice(slot);
        slot.fill(0);
        Patch { at, saved }
    }
}

/// Puts back what [`loosen_pe`] and [`disarm_exports`] changed and refreshes
/// `checksum` when header bytes were temporarily rewritten during the parse.
///
/// # Arguments
///
/// * `bytes` - The whole file.
/// * `patches` - What [`loosen_pe`] changed.
/// * `disarmed` - Export directory entry zeroed by [`disarm_exports`], if any.
/// * `checksum` - Declared and computed PE checksum to refresh on restored bytes.
pub(super) fn restore(
    bytes: &mut [u8],
    patches: &[Patch],
    disarmed: Option<Disarmed>,
    checksum: &mut Option<(u32, u32)>,
) {
    if let Some(d) = disarmed
        && let Some(slot) = bytes.get_mut(d.at..d.at + DIRECTORY_ENTRY)
    {
        slot.copy_from_slice(&d.saved);
    }
    for p in patches {
        if let Some(slot) = bytes.get_mut(p.at..p.at + 4) {
            slot.copy_from_slice(&p.saved);
        }
    }
    if (!patches.is_empty() || disarmed.is_some())
        && let Some((_, computed)) = checksum
        && let Some(sig) = pe_signature(bytes)
    {
        *computed = crate::headers::pe_checksum(bytes, sig.saturating_add(88));
    }
}

/// Most entries an import table may name before it is refused.
///
/// A module imports a few thousand names at most, and the hint/name table
/// of one DLL addresses 65,536; a directory that reaches past that is a
/// rewritten or shifted one, where every word of whatever it lands on
/// reads as an import.
const IMPORTS_MAX: u64 = 1 << 16;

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

/// A row of the section table as the file states it, before any sanity check.
#[derive(Debug, Clone, Copy)]
pub(super) struct RawSection {
    /// Where the section maps, relative to the image base.
    pub(super) rva: u64,
    /// Where its bytes sit in the file.
    pub(super) file_off: u64,
    /// How many of its bytes the file holds.
    pub(super) file_size: u64,
}

/// Reads the section table rows a PE's headers state.
///
/// # Arguments
///
/// * `bytes` - The whole file.
///
/// # Returns
///
/// The rows the file holds, in table order, or `None` for a file without a
/// PE header. A row whose bytes lie outside the file is kept with no file
/// size, so nothing maps into it.
pub(super) fn raw_sections(bytes: &[u8]) -> Option<Vec<RawSection>> {
    let pe = pe_signature(bytes)?;
    let count = usize::from(u16_le(bytes, pe + 6)?);
    let table = pe + 24 + usize::from(u16_le(bytes, pe + 20)?);
    let rows = count.min(bytes.len().saturating_sub(table) / SECTION_ROW);
    let file_len = from_usize(bytes.len());
    (0..rows)
        .map(|i| {
            let row = table + i * SECTION_ROW;
            let file_off = u64::from(u32_le(bytes, row + 20)?);
            let file_size =
                u64::from(u32_le(bytes, row + 16)?).min(file_len.saturating_sub(file_off));
            Some(RawSection {
                rva: u64::from(u32_le(bytes, row + 12)?),
                file_off,
                file_size,
            })
        })
        .collect()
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
    let Some(pe) = pe_signature(bytes) else {
        return false;
    };
    let Some(optional) = u16_le(bytes, pe + 20) else {
        return false;
    };
    let table_end = rows
        .len()
        .checked_mul(SECTION_ROW)
        .and_then(|len| len.checked_add(pe + 24 + usize::from(optional)));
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

/// Maps an RVA to the file offset of its byte.
///
/// # Arguments
///
/// * `sections` - The section table rows.
/// * `rva` - An address relative to the image base.
///
/// # Returns
///
/// The offset, or `None` when no row's file bytes cover `rva`.
fn file_offset(sections: &[RawSection], rva: u64) -> Option<usize> {
    sections.iter().find_map(|s| {
        let delta = rva.checked_sub(s.rva)?;
        (delta < s.file_size).then(|| usize::try_from(s.file_off + delta).ok())?
    })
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

/// The entries a PE's import directory reaches before it is refused.
///
/// The parser synthesizes one import per non-zero word of each descriptor's
/// lookup table and, parsing permissively, walks every descriptor the
/// directory reaches: with `.rdata` moved one byte in the file, kernel32's
/// directory named 6.8 million imports of its 844 KB, a gigabyte of them
/// before the analysis began. The descriptors are walked here first, the way
/// the parser walks them, counting the words each table holds until the
/// count passes what the file can hold (one word per import) or
/// [`IMPORTS_MAX`], whichever is less; a sound table ends long before
/// either, so its count is exact and nothing changes for it.
///
/// # Arguments
///
/// * `bytes` - The whole file.
///
/// # Returns
///
/// The count reached when it passed the limit, or `None` when the table
/// is plausible or absent.
pub(super) fn implausible_imports(bytes: &[u8]) -> Option<u64> {
    /// Bytes of one import descriptor.
    const DESCRIPTOR: usize = 20;
    let (entry, plus) = directory_entry(bytes, 1)?;
    let word = if plus { 8 } else { 4 };
    let sections = raw_sections(bytes)?;
    let mut at = file_offset(&sections, u64::from(u32_le(bytes, entry)?))?;
    let limit = from_usize(bytes.len() / word).min(IMPORTS_MAX);
    let mut total = 0u64;
    while let Some(descriptor) = bytes.get(at..at + DESCRIPTOR) {
        let field = |k: usize| u32_le(descriptor, k).unwrap_or(0);
        if field(12) == 0 || field(16) == 0 {
            break;
        }
        let table = file_offset(&sections, u64::from(field(0)))
            .or_else(|| file_offset(&sections, u64::from(field(16))));
        if let Some(off) = table
            && let Some(words) = bytes.get(off..)
        {
            let room = usize::try_from(limit + 1 - total).unwrap_or(usize::MAX);
            total += from_usize(
                words
                    .chunks_exact(word)
                    .take_while(|w| w.iter().any(|b| *b != 0))
                    .take(room)
                    .count(),
            );
            if total > limit {
                return Some(total);
            }
        }
        at += DESCRIPTOR;
    }
    None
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
    /// Bytes covering [`crate::text::OUTSIDE_MAX`] + 2 four-byte UTF-8 scalars.
    const NAME_MAX: usize = (crate::text::OUTSIDE_MAX + 2) * 4;
    let rest = bytes.get(at..)?;
    let len = rest
        .iter()
        .take(NAME_MAX)
        .position(|&b| b == 0)
        .unwrap_or(rest.len().min(NAME_MAX));
    (len > 0).then(|| crate::text::head(&String::from_utf8_lossy(&rest[..len])).to_owned())
}

/// Reads a PE's delay-load import table as imports.
///
/// A DLL linked `/DELAYLOAD` is named in its own directory, not the import
/// directory: its descriptors give the module name, the address table the
/// code calls through and the name table, the same shape as an import
/// descriptor's. Each slot of the address table becomes an import
/// `module!name` (or `module!ORDINAL n`, the import table's spelling) at
/// the slot's address, so a call through it is named as a call through an
/// import slot is. The walk stops at a zeroed descriptor and holds the
/// same total bound the import table does, [`IMPORTS_MAX`].
///
/// # Arguments
///
/// * `bytes` - The whole file.
/// * `image_base` - The preferred load base: an old descriptor states
///   virtual addresses, a current one relative ones.
/// * `is_64` - Whether the image is PE32+ (eight-byte slots).
/// * `names` - The load's name budget.
/// * `(marks, first)` - Receives which imports the loader named itself
///   ([`ImportMarks`]), and the place the first one returned takes in the
///   symbol table.
///
/// # Returns
///
/// The imports in table order; empty when the image has no delay-load
/// directory or it maps nowhere.
fn delay_imports(
    bytes: &[u8],
    image_base: u64,
    is_64: bool,
    names: &mut crate::text::Names,
    (marks, first): (&mut ImportMarks, usize),
) -> Vec<Symbol> {
    /// Bytes of one `ImgDelayDescr`.
    const DESCRIPTOR: usize = 32;
    /// `dlattrRva`: the descriptor's addresses are relative to the base.
    const RVA_ATTR: u32 = 1;
    /// The delay-load directory's slot.
    const DELAY_DIR: usize = 13;
    let mut out = Vec::new();
    let Some((entry, _)) = directory_entry(bytes, DELAY_DIR) else {
        return out;
    };
    let (Some(rva), Some(sections)) = (u32_le(bytes, entry), raw_sections(bytes)) else {
        return out;
    };
    let Some(mut at) = file_offset(&sections, u64::from(rva)).filter(|_| rva != 0) else {
        return out;
    };
    let (word, ordinal_bit) = if is_64 {
        (8u64, 1u64 << 63)
    } else {
        (4, 1 << 31)
    };
    let limit = from_usize(bytes.len() / 4).min(IMPORTS_MAX);
    while let Some(descriptor) = bytes.get(at..at + DESCRIPTOR) {
        let field = |k: usize| u32_le(descriptor, k).unwrap_or(0);
        let (attrs, name, iat, table_rva) = (field(0), field(4), field(12), field(16));
        if name == 0 || iat == 0 {
            break;
        }
        let rva_of = |v: u64| {
            if attrs & RVA_ATTR != 0 {
                Some(v)
            } else {
                v.checked_sub(image_base)
            }
        };
        let module = rva_of(u64::from(name))
            .and_then(|r| file_offset(&sections, r))
            .and_then(|o| c_name(bytes, o));
        let unnamed = module.is_none();
        let module = module.unwrap_or_else(|| "(unnamed)".to_owned());
        let table = rva_of(u64::from(table_rva)).and_then(|r| file_offset(&sections, r));
        if let (Some(iat), Some(table)) = (rva_of(u64::from(iat)), table) {
            for i in 0u64.. {
                if from_usize(out.len()) >= limit {
                    return out;
                }
                let Some(thunk) = usize::try_from(i * word)
                    .ok()
                    .and_then(|k| table.checked_add(k))
                    .and_then(|k| {
                        if is_64 {
                            let b = bytes.get(k..k + 8)?;
                            Some(u64::from_le_bytes(b.try_into().ok()?))
                        } else {
                            u32_le(bytes, k).map(u64::from)
                        }
                    })
                    .filter(|&t| t != 0)
                else {
                    break;
                };
                let (cut, mut invented) = (names.cut(), false);
                let full = if names.is_spent() {
                    names.placeholder()
                } else {
                    let import = if thunk & ordinal_bit != 0 {
                        Some(format!("ORDINAL {}", thunk & 0xffff))
                    } else {
                        rva_of(u64::from(crate::num::lo32(thunk)))
                            .and_then(|r| file_offset(&sections, r))
                            .and_then(|o| c_name(bytes, o.saturating_add(2)))
                    };
                    invented |= import.is_none();
                    let import = import.unwrap_or_else(|| "(unnamed)".to_owned());
                    names.joined(&module, '!', &import)
                };
                let at = first.saturating_add(out.len());
                let spent = names.cut() > cut;
                if invented || spent {
                    marks.made_name.push(at);
                }
                if unnamed || spent {
                    marks.made_module.push(at);
                }
                out.push(Symbol {
                    name: full,
                    addr: image_base.wrapping_add(iat).wrapping_add(i * word),
                    kind: SymbolKind::Import,
                });
            }
        }
        at += DESCRIPTOR;
    }
    out
}

/// Names a PE's imports by ordinal, which the import table spells
/// `module!ORDINAL n`, and records how the loader named each import the
/// file does not name whole.
///
/// Each import by ordinal takes the name of the export it is where a table
/// of the system DLLs' exports lists it, else `<module>_ord<n>`
/// ([`crate::hashing::import_ordinal_name`]), so a call to one reads as a
/// C call to a function (`ldap_initW(..)`, `certcli_ord60000(..)`).
///
/// # Arguments
///
/// * `symbols` - The program's symbols; its ordinal imports are renamed.
/// * `marks` - Which imports the loader named itself ([`pe_symbols`]).
///
/// # Returns
///
/// Each import renamed as an ordinal's and each made-up one, by symbol:
/// for the import hash, which names an import by its ordinal, and for a
/// view, which says who named it. An import made up and by ordinal is made
/// up; every renamed one, a name that spells an ordinal among them, takes
/// the name's origin from the table.
pub(super) fn name_imports(symbols: &mut [Symbol], marks: &ImportMarks) -> ImportOrigins {
    let mut out = Vec::new();
    for (k, s) in symbols.iter_mut().enumerate() {
        if s.kind != SymbolKind::Import {
            continue;
        }
        let made = marks.made_name.binary_search(&k).is_ok();
        let module = marks.made_module.binary_search(&k).is_ok();
        let renamed = s.name.rsplit_once('!').and_then(|(dll, func)| {
            let n = func.strip_prefix("ORDINAL ")?.parse::<u16>().ok()?;
            let (name, origin) = crate::hashing::import_ordinal_name(dll, n);
            Some((format!("{dll}!{name}"), n, origin))
        });
        let (ordinal, origin) = match renamed {
            Some((name, n, origin)) => {
                s.name = name;
                (Some(n), Some(origin))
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

/// The exports a PE names by ordinal alone, which the parser leaves out.
///
/// The parser reads the exports through the name table, so an
/// address-table entry no name points at, a `NONAME` export reached only
/// by its ordinal, was never listed: a DLL exporting by ordinal showed no
/// exports at all. Each such entry is an export named `Ordinal_<n>` with
/// `n` its ordinal (the address-table index plus the ordinal base), a
/// forwarder when its address holds the forwarding text. Empty slots
/// (address zero) are not exports.
///
/// # Arguments
///
/// * `pe` - The parsed image.
///
/// # Returns
///
/// The ordinal-only exports, in ordinal order.
fn ordinal_exports(pe: &goblin::pe::PE<'_>) -> Vec<Symbol> {
    use goblin::pe::export::ExportAddressTableEntry::{ExportRVA, ForwarderRVA};
    let Some(data) = &pe.export_data else {
        return Vec::new();
    };
    let named: BTreeSet<u16> = data.export_ordinal_table.iter().copied().collect();
    let base = u64::from(data.export_directory_table.ordinal_base);
    (0u16..=u16::MAX)
        .zip(&data.export_address_table)
        .filter(|(index, _)| !named.contains(index))
        .filter_map(|(index, entry)| {
            let (rva, kind) = match *entry {
                ExportRVA(rva) => (rva, SymbolKind::Export),
                ForwarderRVA(rva) => (rva, SymbolKind::Forwarder),
            };
            (rva != 0).then(|| Symbol {
                name: format!("Ordinal_{}", base + u64::from(index)),
                addr: pe.image_base.wrapping_add(u64::from(rva)),
                kind,
            })
        })
        .collect()
}

/// Appends a PE's imports, named exports, ordinal-only exports and
/// delay-loaded imports to `symbols`.
///
/// # Arguments
///
/// * `pe` - The parsed PE image.
/// * `bytes` - Raw file bytes, for delay-load descriptors.
/// * `include_delay` - Whether delay-load descriptors may be read.
/// * `names` - Per-load name budget.
/// * `symbols` - Output symbol table.
///
/// # Returns
///
/// Sorted slot addresses of the delay-loaded imports, and which imports
/// the loader named itself ([`ImportMarks`]), for [`name_imports`].
pub(super) fn pe_symbols(
    pe: &goblin::pe::PE<'_>,
    bytes: &[u8],
    include_delay: bool,
    names: &mut crate::text::Names,
    symbols: &mut Vec<Symbol>,
) -> (Vec<u64>, ImportMarks) {
    let mut marks = ImportMarks::default();
    for imp in &pe.imports {
        let sym = if imp.name.is_empty() {
            "(unnamed)"
        } else {
            &imp.name
        };
        let rva = if imp.offset != 0 { imp.offset } else { imp.rva };
        let (cut, addr) = (names.cut(), pe.image_base.wrapping_add(from_usize(rva)));
        let module = imp.dll.trim_end_matches('\0');
        let name = names.joined(module, '!', sym);
        let spent = names.cut() > cut;
        if imp.name.is_empty() || spent {
            marks.made_name.push(symbols.len());
        }
        if module.is_empty() || spent {
            marks.made_module.push(symbols.len());
        }
        symbols.push(Symbol {
            name,
            addr,
            kind: SymbolKind::Import,
        });
    }
    for exp in &pe.exports {
        let name = exp
            .name
            .map_or_else(|| format!("sub_{:x}", exp.rva), |n| names.take(n));
        symbols.push(Symbol {
            name,
            addr: pe.image_base.wrapping_add(from_usize(exp.rva)),
            kind: if exp.reexport.is_some() {
                SymbolKind::Forwarder
            } else {
                SymbolKind::Export
            },
        });
    }
    symbols.extend(ordinal_exports(pe));
    let delayed = if include_delay {
        let first = symbols.len();
        delay_imports(bytes, pe.image_base, pe.is_64, names, (&mut marks, first))
    } else {
        Vec::new()
    };
    let mut delay_slots: Vec<u64> = delayed.iter().map(|s| s.addr).collect();
    delay_slots.sort_unstable();
    symbols.extend(delayed);
    (delay_slots, marks)
}

/// A data directory entry zeroed for the length of a parse.
#[derive(Debug, Clone, Copy)]
pub(super) struct Disarmed {
    /// File offset of the entry.
    pub(super) at: usize,
    /// What the entry held.
    pub(super) saved: [u8; DIRECTORY_ENTRY],
    /// The larger of the counts that condemned it.
    pub(super) count: u32,
}

/// Zeroes the export directory entry of a PE whose export table claims more
/// entries than an ordinal can reach, so the parser skips the table.
///
/// The parser sizes the name, ordinal and address tables by the counts the
/// export directory states, each up to the file's own length, and reads
/// the entries one by one until one fails: thirty times the file in
/// transient memory for a directory that lands on garbage. An export is
/// reached by a sixteen-bit ordinal, so a count past [`EXPORTS_MAX`] is a
/// damaged header and the table it describes is not read. The entry goes
/// back once the parse is done ([`Disarmed`]); the computed checksum in
/// [`Headers`](crate::headers::Headers) is taken over the zeroed bytes meanwhile, and the directory
/// list it renders lacks `export`.
///
/// # Arguments
///
/// * `bytes` - The whole file, patched in place.
///
/// # Returns
///
/// What was zeroed, or `None` when the table is plausible or absent.
pub(super) fn disarm_exports(bytes: &mut [u8]) -> Option<Disarmed> {
    let (at, _) = directory_entry(bytes, 0)?;
    let table = file_offset(&raw_sections(bytes)?, u64::from(u32_le(bytes, at)?))?;
    let count = u32_le(bytes, table + 20)?.max(u32_le(bytes, table + 24)?);
    if count <= EXPORTS_MAX {
        return None;
    }
    let slot = bytes.get_mut(at..at + DIRECTORY_ENTRY)?;
    let saved: [u8; DIRECTORY_ENTRY] = slot.try_into().ok()?;
    slot.fill(0);
    Some(Disarmed { at, saved, count })
}

/// `(start, end)` virtual addresses of the code extents an unwind table
/// states, `end` exclusive.
pub(super) type Extents = Vec<(u64, u64)>;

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
/// * `bytes` - The file goblin parsed.
/// * `base` - The image base the addresses are relative to.
/// * `sections` - borer's sections of the image, in declaration order.
///
/// # Returns
///
/// `(functions, fragments)`: `(start, end)` virtual addresses, the
/// fragments sorted. Reading the directory can panic in goblin on a
/// damaged file, so the caller runs this under [`caught`].
pub(super) fn arm64_pdata(
    pe: &goblin::pe::PE<'_>,
    bytes: &[u8],
    base: u64,
    sections: &[super::Section],
) -> (Extents, Extents) {
    use goblin::pe::exception::{
        ARM64_PDATA_PACKED_UNWIND_FRAGMENT, ARM64_PDATA_PACKED_UNWIND_FUNCTION,
        ARM64_PDATA_REF_TO_FULL_XDATA, Arm64UnwindInfo,
    };
    let mut functions = Vec::new();
    let mut fragments = Vec::new();
    let Some(ex) = &pe.exception_data else {
        return (functions, fragments);
    };
    let layout = Layout::new(pe, bytes, base, sections);
    for rf in ex.functions_arm64().flatten() {
        let (len, fragment) = match rf.flag() {
            ARM64_PDATA_PACKED_UNWIND_FUNCTION => (rf.function_length(), false),
            ARM64_PDATA_PACKED_UNWIND_FRAGMENT => (rf.function_length(), true),
            ARM64_PDATA_REF_TO_FULL_XDATA => match layout
                .map(rf.unwind_data_rva())
                .and_then(|at| Arm64UnwindInfo::parse(bytes, at.off).ok())
            {
                Some(info) => (info.header.function_length(), false),
                None => continue,
            },
            _ => continue,
        };
        let Some(start) = base.checked_add(u64::from(rf.begin_address)) else {
            continue;
        };
        let Some(end) = start.checked_add(u64::from(len)).filter(|&end| end > start) else {
            continue;
        };
        let extent = (start, end);
        if fragment {
            fragments.push(extent);
        } else {
            functions.push(extent);
        }
    }
    fragments.sort_unstable();
    (functions, fragments)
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
/// * `bytes` - The file goblin parsed.
/// * `base` - The image base the addresses are relative to.
/// * `sections` - borer's sections of the image, in declaration order.
///
/// # Returns
///
/// `(functions, handlers, chunks)`: `(start, end)` virtual addresses, the
/// chunks sorted. goblin parses each unwind info, so the caller runs this
/// under [`caught`].
pub(super) fn x64_pdata(
    pe: &goblin::pe::PE<'_>,
    bytes: &[u8],
    base: u64,
    sections: &[super::Section],
) -> (Extents, Vec<crate::headers::ExceptionHandler>, Extents) {
    use goblin::pe::exception::UnwindHandler::{ExceptionHandler, TerminationHandler};
    use goblin::pe::exception::UnwindInfo;
    let (mut functions, mut handlers, mut chunks) = (Vec::new(), Vec::new(), Vec::new());
    let Some(table) = pe
        .header
        .optional_header
        .and_then(|o| o.data_directories.get_exception_table().copied())
    else {
        return (functions, handlers, chunks);
    };
    let layout = Layout::new(pe, bytes, base, sections);
    let Some(dir) = layout
        .map(table.virtual_address)
        .zip(usize::try_from(table.size).ok())
        .map(|(at, len)| Directory {
            rva: table.virtual_address,
            off: at.off,
            len,
        })
    else {
        return (functions, handlers, chunks);
    };
    for k in 0..dir.len / RUNTIME_FUNCTION_LEN {
        let Some(rf) = k
            .checked_mul(RUNTIME_FUNCTION_LEN)
            .and_then(|rel| dir.at(bytes, rel))
        else {
            break;
        };
        let Some(extent) = rva_to_va(base, rf.begin_address)
            .zip(rva_to_va(base, rf.end_address))
            .filter(|(start, end)| start < end)
        else {
            continue;
        };
        let Some((u, at)) = unwind_rva(bytes, rf, dir)
            .and_then(|rva| layout.map(rva))
            .and_then(|at| Some((UnwindInfo::parse(bytes, at.off).ok()?, at)))
        else {
            functions.push(extent);
            continue;
        };
        if u.chained_info.is_some() {
            chunks.push(extent);
            continue;
        }
        functions.push(extent);
        let Some(ExceptionHandler(handler, data) | TerminationHandler(handler, data)) = u.handler
        else {
            continue;
        };
        let off = (data.as_ptr() as usize).wrapping_sub(bytes.as_ptr() as usize);
        if let Some(data) = off
            .checked_sub(at.off)
            .and_then(|rel| at.va.checked_add(from_usize(rel)))
            && let Some(handler) = rva_to_va(base, handler)
        {
            handlers.push(crate::headers::ExceptionHandler {
                function: extent.0,
                handler,
                data,
            });
        }
    }
    chunks.sort_unstable();
    (functions, handlers, chunks)
}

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

/// How the Windows loader places an image's unwind data in its file: borer's sections, one
/// sorted index of them, and the alignment a section's raw size rounds up to.
struct Layout<'s> {
    /// borer's sections of the image, in declaration order.
    sections: &'s [super::Section],
    /// The rows of `sections`, built from them ([`super::Program::index_sections`]).
    index: Vec<super::SectionRow>,
    /// The image base the addresses are relative to.
    base: u64,
    /// The bytes a section's raw size rounds up to: the file alignment, at most a [`PAGE`],
    /// `1` when the header's is not a power of two.
    unit: u64,
    /// The file's length in bytes.
    file_len: u64,
}

impl<'s> Layout<'s> {
    /// Returns the layout of `pe`'s sections in `bytes`, their index built once.
    ///
    /// # Arguments
    ///
    /// * `pe` - The parsed image, whose header states the file alignment.
    /// * `bytes` - The file goblin parsed.
    /// * `base` - The image base the addresses are relative to.
    /// * `sections` - borer's sections of the image, in declaration order.
    fn new(
        pe: &goblin::pe::PE<'_>,
        bytes: &[u8],
        base: u64,
        sections: &'s [super::Section],
    ) -> Self {
        let unit = pe
            .header
            .optional_header
            .map(|o| u64::from(o.windows_fields.file_alignment))
            .filter(|align| align.is_power_of_two())
            .map_or(1, |align| align.min(PAGE));
        Self {
            sections,
            index: super::Program::index_sections(sections),
            base,
            unit,
            file_len: from_usize(bytes.len()),
        }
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
/// * `patches` - Saved 4-byte patches from [`loosen_pe`], sorted by offset.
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
    patches: &[Patch],
    idx: usize,
    s: &goblin::pe::section_table::SectionTable,
    names: &mut crate::text::Names,
) -> String {
    let mut raw = s.name;
    if let Some(sig) = pe_signature(bytes)
        && let Some(table) = sig
            .checked_add(24)
            .and_then(|t| t.checked_add(usize::from(pe.header.coff_header.size_of_optional_header)))
        && let Some(row_at) = idx
            .checked_mul(SECTION_ROW)
            .and_then(|off| table.checked_add(off))
        && let Ok(k) = patches.binary_search_by_key(&row_at, |p| p.at)
    {
        raw[..4].copy_from_slice(&patches[k].saved);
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
