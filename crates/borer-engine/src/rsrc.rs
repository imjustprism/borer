//! The PE resource tree, walked from the file's bytes to each resource.
//!
//! What an installer, a script compiler or a runtime stores there is how it
//! is named, so the walk keeps each leaf's type and name. The summary's
//! facts take a shorter path: the root's entries, and the one resource the
//! loader finds by type, name and language.
//!
//! The bytes are untrusted, and every read is bounds-checked. The leaf walk
//! reads three levels and no more, at most [`ENTRIES_MAX`] entries a
//! directory and [`LEAVES_MAX`] leaves in all. The root's types are read
//! whole, eight file bytes an entry, and the loader's path reads a few
//! entries a level by binary search.

use crate::num::{from_usize, lo16, saturating_usize, u16_le, u32_le};
use crate::program::{BinaryFormat, Program};

/// Most entries one resource directory is read for.
const ENTRIES_MAX: usize = 4096;
/// Most leaves one walk keeps.
const LEAVES_MAX: usize = 4096;
/// Most directory entries one walk reads at every level together, so a
/// tree whose subdirectories all point back at one directory stays small.
const VISITS_MAX: usize = 1 << 16;
/// Most UTF-16 units of a resource name read.
const NAME_MAX: usize = 64;
/// The high bit of a directory entry's word: a name offset, or a subdirectory.
const HIGH: u32 = 0x8000_0000;
/// `RT_RCDATA`, raw data a program reads back itself.
pub const RCDATA: u16 = 10;

/// A resource type as the root directory states it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Kind {
    /// An `RT_*` id: the low 16 bits of an entry past the named ones, the
    /// bits the loader compares.
    Id(u16),
    /// The name a named entry spells.
    Named(String),
}

impl Kind {
    /// Returns the name of a named type, `None` for an id.
    #[must_use]
    pub fn name(&self) -> Option<&str> {
        match self {
            Self::Id(_) => None,
            Self::Named(name) => Some(name),
        }
    }
}

impl std::fmt::Display for Kind {
    /// Writes the id in decimal, or the name.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Id(id) => write!(f, "{id}"),
            Self::Named(name) => f.write_str(name),
        }
    }
}

/// Why the resource the loader would find is not read.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Refused {
    /// A directory or data entry on its path lies past the end of the file.
    PastFile,
    /// A data entry stands where its path needs a directory.
    Shallow,
    /// Every entry of its third level names a directory where the data
    /// entry belongs.
    Deep,
    /// Its data entry names bytes that no section maps from the file.
    Unmapped,
    /// The loader's search finds no name by this id in its type, which
    /// may still hold one out of order.
    Missing(u16),
}

impl std::fmt::Display for Refused {
    /// Writes why, as a summary note says it.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::PastFile => f.write_str("its tree runs past the end of the file"),
            Self::Shallow => f.write_str("its tree holds data where a directory belongs"),
            Self::Deep => f.write_str("its tree runs deeper than three levels"),
            Self::Unmapped => f.write_str("its bytes are not in the file"),
            Self::Missing(id) => write!(f, "the loader's search finds no name by id {id}"),
        }
    }
}

/// What a directory entry is named by. As the loader reads a directory,
/// that follows from the entry's place, not from its word's high bit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Name {
    /// Past the named entries: the low 16 bits of its word.
    Id(u16),
    /// Among the named entries: its word's low 31 bits, the offset of the
    /// name from the resource directory.
    Spelled(u32),
}

/// One resource directory: where it is and how many entries it counts.
#[derive(Debug, Clone, Copy)]
struct Dir {
    /// Its file offset.
    at: usize,
    /// How many of its entries come first and are named.
    named: usize,
    /// How many entries by id follow them.
    ids: usize,
}

impl Dir {
    /// Returns the directory at file offset `at`, `None` when its header
    /// is not in the file.
    fn read(bytes: &[u8], at: usize) -> Option<Self> {
        let count = |o: usize| u16_le(bytes, at.checked_add(o)?).map(usize::from);
        Some(Self {
            at,
            named: count(12)?,
            ids: count(14)?,
        })
    }

    /// Returns entry `i`'s two words, `None` when they are not in the file.
    fn words(self, bytes: &[u8], i: usize) -> Option<(u32, u32)> {
        let e = self.at.checked_add(16)?.checked_add(i.checked_mul(8)?)?;
        Some((u32_le(bytes, e)?, u32_le(bytes, e.checked_add(4)?)?))
    }

    /// Returns entry `i`'s name by its place, and its data word.
    fn entry(self, bytes: &[u8], i: usize) -> Option<(Name, u32)> {
        let (name, data) = self.words(bytes, i)?;
        let name = if i < self.named {
            Name::Spelled(name & !HIGH)
        } else {
            Name::Id(lo16(u64::from(name)))
        };
        Some((name, data))
    }

    /// Returns the data word of the entry by `id`, found among the entries
    /// by id with the binary search the loader runs, so a directory whose
    /// ids repeat or are out of order gives the entry the loader takes.
    ///
    /// # Errors
    ///
    /// [`Refused::PastFile`] when an entry the search reads is not in the
    /// file.
    fn find(self, bytes: &[u8], id: u16) -> Result<Option<u32>, Refused> {
        let (mut lo, mut hi) = (self.named, self.named.saturating_add(self.ids));
        while lo < hi {
            let pos = lo + (hi - 1 - lo) / 2;
            let (name, data) = self.words(bytes, pos).ok_or(Refused::PastFile)?;
            match lo16(u64::from(name)).cmp(&id) {
                std::cmp::Ordering::Equal => return Ok(Some(data)),
                std::cmp::Ordering::Greater => hi = pos,
                std::cmp::Ordering::Less => lo = pos + 1,
            }
        }
        Ok(None)
    }
}

/// One resource: its type and name as the directory spells them, and where
/// its bytes are in the file.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Resource {
    /// The type.
    pub kind: Kind,
    /// The name: `#` and a decimal id, or the name the directory spells.
    pub name: String,
    /// The file offset of its bytes.
    pub off: u64,
    /// How many bytes.
    pub len: u64,
}

/// The file offset of a PE image's resource directory, read from the
/// optional header's data directory.
///
/// # Arguments
///
/// * `p` - The loaded image.
///
/// # Returns
///
/// `None` for a file that is not PE, holds no resource directory, or whose
/// directory maps to no file bytes.
fn directory(p: &Program) -> Option<usize> {
    if p.format != BinaryFormat::Pe {
        return None;
    }
    let bytes = p.bytes.as_slice();
    let pe = saturating_usize(u64::from(u32_le(bytes, 0x3c)?));
    if bytes.get(pe..pe.checked_add(4)?)? != b"PE\0\0" {
        return None;
    }
    let opt = pe.checked_add(24)?;
    let (count_at, dirs) = match u16_le(bytes, opt)? {
        0x10b => (opt + 92, opt + 96),
        0x20b => (opt + 108, opt + 112),
        _ => return None,
    };
    if u32_le(bytes, count_at)? < 3 {
        return None;
    }
    let rva = u32_le(bytes, dirs + 16)?;
    if rva == 0 {
        return None;
    }
    let off = p.va_to_offset(p.image_base.checked_add(u64::from(rva))?)?;
    Some(saturating_usize(off))
}

/// The entries of one resource directory, each its name and its data
/// word, taken from a budget the whole walk shares.
///
/// # Arguments
///
/// * `bytes` - The file.
/// * `dir` - The directory.
/// * `budget` - Entries the walk may still read; reduced by those read here.
fn entries(bytes: &[u8], dir: Dir, budget: &mut usize) -> Vec<(Name, u32)> {
    let count = dir
        .named
        .saturating_add(dir.ids)
        .min(ENTRIES_MAX)
        .min(*budget);
    *budget -= count;
    (0..count).map_while(|i| dir.entry(bytes, i)).collect()
}

/// A name entry's label: the name it spells, or `#` and its id.
///
/// # Arguments
///
/// * `bytes` - The file.
/// * `base` - The resource directory's file offset.
/// * `name` - The entry's name.
fn label(bytes: &[u8], base: usize, name: Name) -> String {
    match name {
        Name::Id(id) => format!("#{id}"),
        Name::Spelled(off) => spelled(bytes, base, off),
    }
}

/// The name a named entry spells, cut to [`NAME_MAX`] units.
///
/// # Arguments
///
/// * `bytes` - The file.
/// * `base` - The resource directory's file offset.
/// * `off` - The name's offset from `base`.
fn spelled(bytes: &[u8], base: usize, off: u32) -> String {
    let at = base.saturating_add(saturating_usize(u64::from(off)));
    let len = u16_le(bytes, at).map_or(0, usize::from).min(NAME_MAX);
    let units: Vec<u16> = (0..len)
        .map_while(|i| u16_le(bytes, at + 2 + i * 2))
        .collect();
    String::from_utf16_lossy(&units)
}

/// Every resource of a PE image, in directory order.
///
/// # Arguments
///
/// * `p` - The loaded image.
///
/// # Returns
///
/// The resources whose bytes lie in the file; empty for an image with none
/// or a file that is not PE.
#[must_use]
pub fn resources(p: &Program) -> Vec<Resource> {
    let Some(base) = directory(p) else {
        return Vec::new();
    };
    let bytes = p.bytes.as_slice();
    let sub = |word: u32| {
        (word & HIGH != 0)
            .then(|| base.checked_add(saturating_usize(u64::from(word & !HIGH))))
            .flatten()
            .and_then(|at| Dir::read(bytes, at))
    };
    let Some(root) = Dir::read(bytes, base) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    let mut budget = VISITS_MAX;
    for (kind, word) in entries(bytes, root, &mut budget) {
        let Some(names) = sub(word) else { continue };
        let kind = match kind {
            Name::Id(id) => Kind::Id(id),
            Name::Spelled(off) => Kind::Named(spelled(bytes, base, off)),
        };
        for (name, word) in entries(bytes, names, &mut budget) {
            let Some(langs) = sub(word) else { continue };
            let name = label(bytes, base, name);
            for (_, word) in entries(bytes, langs, &mut budget) {
                if out.len() >= LEAVES_MAX {
                    return out;
                }
                if word & HIGH != 0 {
                    continue;
                }
                if let Ok((off, len)) = data_at(p, base, word) {
                    out.push(Resource {
                        kind: kind.clone(),
                        name: name.clone(),
                        off,
                        len,
                    });
                }
            }
        }
    }
    out
}

/// The file extent of the bytes a data entry names.
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `base` - The resource directory's file offset.
/// * `word` - The entry's data word: the data entry's offset from `base`.
///
/// # Returns
///
/// `(file offset, length)`.
///
/// # Errors
///
/// [`Refused::PastFile`] when the data entry is not in the file, and
/// [`Refused::Unmapped`] when the bytes it names are not.
fn data_at(p: &Program, base: usize, word: u32) -> Result<(u64, u64), Refused> {
    let bytes = p.bytes.as_slice();
    let leaf = base.checked_add(saturating_usize(u64::from(word)));
    let read = |o: usize| leaf.and_then(|l| u32_le(bytes, l.checked_add(o)?));
    let (Some(rva), Some(len)) = (read(0), read(4)) else {
        return Err(Refused::PastFile);
    };
    let off = p
        .image_base
        .checked_add(u64::from(rva))
        .and_then(|va| p.va_to_offset(va))
        .filter(|off| off.saturating_add(u64::from(len)) <= from_usize(bytes.len()))
        .ok_or(Refused::Unmapped)?;
    Ok((off, u64::from(len)))
}

/// The type of each entry of a PE image's root resource directory, in
/// directory order: its id, or `None` for a named one.
///
/// Every entry the root counts is read, up to the end of the file: at most
/// 131,070, eight file bytes each.
///
/// # Arguments
///
/// * `p` - The loaded image; any other format has none.
pub(crate) fn types(p: &Program) -> impl Iterator<Item = Option<u16>> + '_ {
    let bytes = p.bytes.as_slice();
    let root = directory(p).and_then(|at| Dir::read(bytes, at));
    let count = root.map_or(0, |r| r.named.saturating_add(r.ids));
    (0..count).map_while(move |i| match root?.entry(bytes, i)?.0 {
        Name::Id(id) => Some(Some(id)),
        Name::Spelled(_) => Some(None),
    })
}

/// The bytes of the resource the loader finds by type `kind` and name
/// `name`.
///
/// Each is found by id with the loader's search, then the first of
/// `langs` the name holds as data, or else its first language that is
/// data; a language that names a directory is passed over, as the loader
/// passes over it.
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `kind` - The `RT_*` type id.
/// * `name` - The name's id.
/// * `langs` - The language ids to try, in order.
///
/// # Returns
///
/// `None` for an image with no such type, or a name that holds no
/// language.
///
/// # Errors
///
/// The [`Refused`] that stopped the path, [`Refused::Missing`] when the
/// type holds no such name.
pub(crate) fn first<'p>(
    p: &'p Program,
    kind: u16,
    name: u16,
    langs: &[u16],
) -> Result<Option<&'p [u8]>, Refused> {
    let Some(base) = directory(p) else {
        return Ok(None);
    };
    let bytes = p.bytes.as_slice();
    let sub = |word: u32| {
        if word & HIGH == 0 {
            return Err(Refused::Shallow);
        }
        base.checked_add(saturating_usize(u64::from(word & !HIGH)))
            .and_then(|at| Dir::read(bytes, at))
            .ok_or(Refused::PastFile)
    };
    let root = Dir::read(bytes, base).ok_or(Refused::PastFile)?;
    let Some(word) = root.find(bytes, kind)? else {
        return Ok(None);
    };
    let word = sub(word)?
        .find(bytes, name)?
        .ok_or(Refused::Missing(name))?;
    let dir = sub(word)?;
    let count = dir.named.saturating_add(dir.ids);
    if count == 0 {
        return Ok(None);
    }
    let mut word = None;
    for lang in langs {
        word = dir.find(bytes, *lang)?.filter(|w| w & HIGH == 0);
        if word.is_some() {
            break;
        }
    }
    let word = match word {
        Some(word) => word,
        None => (0..count)
            .map_while(|i| dir.words(bytes, i))
            .map(|(_, data)| data)
            .find(|data| data & HIGH == 0)
            .ok_or(if dir.words(bytes, 0).is_some() {
                Refused::Deep
            } else {
                Refused::PastFile
            })?,
    };
    let (off, len) = data_at(p, base, word)?;
    let off = saturating_usize(off);
    Ok(bytes.get(off..off.saturating_add(saturating_usize(len))))
}

/// The UTF-16 units of `b` from byte `from` up to the first NUL or the end.
///
/// # Arguments
///
/// * `b` - The bytes.
/// * `from` - The byte offset of the first unit.
fn units(b: &[u8], from: usize) -> impl Iterator<Item = u16> + '_ {
    (0..)
        .map_while(move |i| u16_le(b, from.checked_add(i * 2)?))
        .take_while(|&u| u != 0)
}

/// One `VS_VERSIONINFO` record.
struct Record<'a> {
    /// The key's UTF-16 bytes, without its NUL, cut at the record's end.
    key: &'a [u8],
    /// The value: as many bytes as `wValueLength` states, twice that for
    /// any `wType` but zero, cut at the record's end.
    value: &'a [u8],
    /// Where its children lie in the block: from the four-byte boundary
    /// after the value to the record's end.
    children: std::ops::Range<usize>,
}

impl Record<'_> {
    /// Tells whether the record's key is `name`, letters matched without
    /// case, a character to its first lowercase one as `towlower` does.
    fn is(&self, name: &str) -> bool {
        let low = |c: char| c.to_lowercase().next();
        char::decode_utf16(units(self.key, 0))
            .map(|c| c.ok().and_then(low))
            .eq(name.chars().map(low))
    }
}

/// The `VS_VERSIONINFO` records that start in `within`, one after another.
///
/// As `VerQueryValue` walks them, each record is as long as its `wLength`
/// and the next starts at the following four-byte boundary, so a value
/// whose length is stated wrong does not move its siblings; a record that
/// starts in `within` is read whole even where it runs past its parent,
/// as long as it lies in the block. The walk stops at a record shorter
/// than its six-byte header, zero long included, or one past the block;
/// each record takes it at least eight bytes on.
///
/// # Arguments
///
/// * `block` - The whole `RT_VERSION` resource.
/// * `within` - Where the records may start: a parent's children.
fn records(block: &[u8], within: std::ops::Range<usize>) -> impl Iterator<Item = Record<'_>> {
    let mut at = within.start;
    std::iter::from_fn(move || {
        if at >= within.end {
            return None;
        }
        let start = at;
        let len = usize::from(u16_le(block, start)?);
        let rec = block
            .get(start..start.checked_add(len)?)
            .filter(|_| len >= 6)?;
        at = at.checked_add(len.next_multiple_of(4))?;
        let (stated, kind) = (usize::from(u16_le(rec, 2)?), u16_le(rec, 4)?);
        let key_len = 2 * units(rec, 6).count();
        let value = (8 + key_len).next_multiple_of(4).min(len);
        let end = value
            .saturating_add(if kind == 0 { stated } else { stated * 2 })
            .min(len);
        Some(Record {
            key: rec.get(6..6 + key_len)?,
            value: rec.get(value..end)?,
            children: start + end.next_multiple_of(4).min(len)..start + len,
        })
    })
}

/// What a walk of a `VS_VERSIONINFO` block read.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Strings {
    /// `(field, value)` for each field found, in the order asked.
    pub(crate) values: Vec<(&'static str, String)>,
    /// The strings the walk may read, when it read that many and stopped.
    pub(crate) cut: Option<usize>,
}

/// The values of `fields` among the strings of a `VS_VERSIONINFO` block.
///
/// The strings are read where `VerQueryValue` reads them: the children of
/// each string table under the block's `StringFileInfo`. A field takes its
/// first string, which is read up to its first NUL, a trailing odd byte
/// left out; a field whose first string is not UTF-16 has no value. Since a
/// child may run past its parent, tables can overlap and their strings be
/// read again, so the walk reads at most one string for every eight bytes
/// of the block, as many as tables that do not overlap can hold.
///
/// # Arguments
///
/// * `block` - The `RT_VERSION` resource's bytes.
/// * `fields` - The string names wanted, such as `CompanyName`.
pub(crate) fn version_strings(block: &[u8], fields: &[&'static str]) -> Strings {
    let budget = block.len() / 8 + 1;
    let mut left = budget;
    let mut visit = || {
        left = left.checked_sub(1)?;
        Some(())
    };
    let mut found: Vec<Option<Option<String>>> = vec![None; fields.len()];
    let root = records(block, 0..1).next().map_or(0..0, |r| r.children);
    let mut cut = None;
    'walk: for info in records(block, root).filter(|r| r.is("StringFileInfo")) {
        for table in records(block, info.children) {
            for s in records(block, table.children) {
                if visit().is_none() {
                    cut = Some(budget);
                    break 'walk;
                }
                let slot = fields
                    .iter()
                    .position(|f| s.is(f))
                    .and_then(|i| found.get_mut(i))
                    .filter(|slot| slot.is_none());
                if let Some(slot) = slot {
                    let chars: Vec<u16> = units(s.value, 0).collect();
                    *slot = Some(String::from_utf16(&chars).ok());
                }
            }
        }
    }
    let values = fields
        .iter()
        .zip(found)
        .filter_map(|(f, v)| Some((*f, v.flatten()?)))
        .collect();
    Strings { values, cut }
}
