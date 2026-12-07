//! The PE resource tree, walked from the file's bytes to each resource.
//!
//! What an installer, a script compiler or a runtime stores there is how it
//! is named, so the walk keeps each leaf's type and name. The summary's
//! facts take a shorter path: the root's entries, and the first resource of
//! one type, found as the loader finds it.
//!
//! The bytes are untrusted: a walk reads three levels and no more, at most
//! [`ENTRIES_MAX`] entries a directory and [`LEAVES_MAX`] leaves in all, and
//! every read is bounds-checked.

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

/// Why the first resource of a type is not read.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Refused {
    /// A directory or data entry on its path lies past the end of the file.
    PastFile,
    /// A data entry stands where its path needs a directory.
    Shallow,
    /// Its third level names a directory where the data entry belongs.
    Deep,
    /// Its data entry names bytes that no section maps from the file.
    Unmapped,
}

impl Refused {
    /// Returns why, as a summary note says it.
    pub(crate) const fn reason(self) -> &'static str {
        match self {
            Self::PastFile => "its tree runs past the end of the file",
            Self::Shallow => "its tree holds data where a directory belongs",
            Self::Deep => "its tree runs deeper than three levels",
            Self::Unmapped => "its bytes are not in the file",
        }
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

/// The entries of one resource directory, as `(name word, data word)`
/// pairs, each taken from a budget the whole walk shares.
///
/// # Arguments
///
/// * `bytes` - The file.
/// * `dir` - This directory's file offset.
/// * `budget` - Entries the walk may still read; reduced by those read here.
fn entries(bytes: &[u8], dir: usize, budget: &mut usize) -> Vec<(u32, u32)> {
    let count = [12, 14]
        .iter()
        .filter_map(|o| u16_le(bytes, dir.saturating_add(*o)))
        .map(usize::from)
        .sum::<usize>()
        .min(ENTRIES_MAX)
        .min(*budget);
    *budget -= count;
    (0..count)
        .map_while(|i| {
            let e = dir.checked_add(16 + i * 8)?;
            Some((u32_le(bytes, e)?, u32_le(bytes, e + 4)?))
        })
        .collect()
}

/// A directory entry's label: its name, or `#` and its id.
///
/// # Arguments
///
/// * `bytes` - The file.
/// * `base` - The resource directory's file offset.
/// * `name` - The entry's first word.
fn label(bytes: &[u8], base: usize, name: u32) -> String {
    if name & HIGH == 0 {
        return format!("#{name}");
    }
    spelled(bytes, base, name)
}

/// The name a named entry spells, at the offset its first word's low 31
/// bits state, cut to [`NAME_MAX`] units.
///
/// # Arguments
///
/// * `bytes` - The file.
/// * `base` - The resource directory's file offset.
/// * `name` - The entry's first word.
fn spelled(bytes: &[u8], base: usize, name: u32) -> String {
    let at = base.saturating_add(saturating_usize(u64::from(name & !HIGH)));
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
        (word & HIGH != 0).then(|| base.saturating_add(saturating_usize(u64::from(word & !HIGH))))
    };
    let named = u16_le(bytes, base.saturating_add(12)).map_or(0, usize::from);
    let mut out = Vec::new();
    let mut budget = VISITS_MAX;
    for (i, (kind, word)) in entries(bytes, base, &mut budget).into_iter().enumerate() {
        let Some(names) = sub(word) else { continue };
        let kind = if i < named {
            Kind::Named(spelled(bytes, base, kind))
        } else {
            Kind::Id(lo16(u64::from(kind)))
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

/// The root directory's entries in directory order, each as its type id
/// (`None` for a named one), its name word and its data word.
///
/// As the loader does, an entry is named by its place: the first ones the
/// root counts as named, then those by id. Every entry the root counts is
/// read, up to the end of the file.
///
/// # Arguments
///
/// * `p` - The loaded image.
fn root_entries(p: &Program) -> impl Iterator<Item = (Option<u16>, u32, u32)> + '_ {
    let bytes = p.bytes.as_slice();
    let base = directory(p);
    let count = |o: usize| base.and_then(|b| u16_le(bytes, b.checked_add(o)?));
    let (named, ids) = (
        count(12).map_or(0, usize::from),
        count(14).map_or(0, usize::from),
    );
    (0..named + ids).map_while(move |i| {
        let e = base?.checked_add(16)?.checked_add(i.checked_mul(8)?)?;
        let (name, data) = (u32_le(bytes, e)?, u32_le(bytes, e.checked_add(4)?)?);
        Some(((i >= named).then(|| lo16(u64::from(name))), name, data))
    })
}

/// The type of each entry of a PE image's root resource directory, in
/// directory order: its id, or `None` for a named one.
///
/// # Arguments
///
/// * `p` - The loaded image; any other format has none.
pub(crate) fn types(p: &Program) -> impl Iterator<Item = Option<u16>> + '_ {
    root_entries(p).map(|(id, _, _)| id)
}

/// The bytes of the first resource of type `id`: the root's first entry
/// by that id, its first name, and that name's first language.
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `id` - The `RT_*` type id.
///
/// # Returns
///
/// `None` for an image with no such type, or a directory on the path
/// that holds no entry.
///
/// # Errors
///
/// The [`Refused`] that stopped the path.
pub(crate) fn first(p: &Program, id: u16) -> Result<Option<&[u8]>, Refused> {
    let (Some(base), Some((_, _, mut word))) = (
        directory(p),
        root_entries(p).find(|(t, _, _)| *t == Some(id)),
    ) else {
        return Ok(None);
    };
    let bytes = p.bytes.as_slice();
    for _ in 0..2 {
        if word & HIGH == 0 {
            return Err(Refused::Shallow);
        }
        let dir = base.checked_add(saturating_usize(u64::from(word & !HIGH)));
        let read16 = |o: usize| dir.and_then(|d| u16_le(bytes, d.checked_add(o)?));
        let (Some(named), Some(ids)) = (read16(12), read16(14)) else {
            return Err(Refused::PastFile);
        };
        if named == 0 && ids == 0 {
            return Ok(None);
        }
        word = dir
            .and_then(|d| u32_le(bytes, d.checked_add(20)?))
            .ok_or(Refused::PastFile)?;
    }
    if word & HIGH != 0 {
        return Err(Refused::Deep);
    }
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

/// One `VS_VERSIONINFO` record, cut to its own `wLength` bytes.
struct Record<'a> {
    /// The key's UTF-16 bytes, without its NUL.
    key: &'a [u8],
    /// The value: as many bytes as `wValueLength` states (units for text),
    /// cut at the record's end.
    value: &'a [u8],
    /// The children, from the four-byte boundary after the value to the
    /// record's end.
    children: &'a [u8],
}

impl Record<'_> {
    /// Tells whether the record's key is `name`.
    fn is(&self, name: &str) -> bool {
        units(self.key, 0).eq(name.encode_utf16())
    }
}

/// The `VS_VERSIONINFO` records laid one after another in `block`.
///
/// Each record is as long as its `wLength`, and the next starts at the
/// following four-byte boundary, as `VerQueryValue` walks them, so a value
/// whose length is stated wrong does not move its siblings. The walk stops
/// at a record shorter than its six-byte header, zero long included, or
/// longer than what is left; each record takes it at least eight bytes on.
///
/// # Arguments
///
/// * `block` - The bytes the records fill.
fn records(block: &[u8]) -> impl Iterator<Item = Record<'_>> {
    let mut at = 0usize;
    std::iter::from_fn(move || {
        let rest = block.get(at..)?;
        let len = usize::from(u16_le(rest, 0)?);
        let rec = rest.get(..len).filter(|_| len >= 6)?;
        at = at.checked_add(len.next_multiple_of(4))?;
        let (stated, text) = (usize::from(u16_le(rec, 2)?), u16_le(rec, 4)? == 1);
        let key_len = 2 * units(rec, 6).count();
        let start = (8 + key_len).next_multiple_of(4).min(len);
        let end = start
            .saturating_add(if text { stated * 2 } else { stated })
            .min(len);
        Some(Record {
            key: rec.get(6..6 + key_len)?,
            value: rec.get(start..end)?,
            children: rec.get(end.next_multiple_of(4).min(len)..)?,
        })
    })
}

/// The values of `fields` among the strings of a `VS_VERSIONINFO` block.
///
/// The strings are read where `VerQueryValue` reads them: the children of
/// each string table under the block's `StringFileInfo`. A field takes its
/// first string, which is read up to its first NUL, a trailing odd byte
/// left out; a field whose first string is not UTF-16 has no value.
///
/// # Arguments
///
/// * `block` - The `RT_VERSION` resource's bytes.
/// * `fields` - The string names wanted, such as `CompanyName`.
///
/// # Returns
///
/// `(field, value)` for each field found, in the order of `fields`.
pub(crate) fn version_strings(
    block: &[u8],
    fields: &[&'static str],
) -> Vec<(&'static str, String)> {
    let mut found: Vec<Option<Option<String>>> = vec![None; fields.len()];
    let root = records(block).next().map_or(&[][..], |r| r.children);
    for info in records(root).filter(|r| r.is("StringFileInfo")) {
        for table in records(info.children) {
            for s in records(table.children) {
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
    fields
        .iter()
        .zip(found)
        .filter_map(|(f, v)| Some((*f, v.flatten()?)))
        .collect()
}
