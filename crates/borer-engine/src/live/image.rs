//! Finding the analysed image in a process.
//!
//! The image is the module with the file's name whose headers carry the
//! file's stamp; failing that, a base the agent stated whose section table
//! is the file's, or the one module or executable region holding the
//! file's first page of code ([`Rebase::of`]).

use super::{Match, Memory, Module, PAGE, Rebase};
use crate::num::{u16_le, u32_le};
use crate::program::Program;
use crate::program::pe::pe_signature;

/// The header fields that tell one build of a PE image from another.
///
/// The loader leaves them in memory as the file has them; the image base,
/// which a relocated module's header no longer holds, is not one of them.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct PeStamp {
    /// COFF `Machine`: `0x14c` for x86, `0x8664` for x64.
    machine: u16,
    /// COFF `TimeDateStamp`, the link time or a reproducible build's hash.
    timestamp: u32,
    /// Optional-header `Magic`: `0x10b` for a 32-bit image, `0x20b` for 64.
    magic: u16,
    /// Optional-header `AddressOfEntryPoint`, an RVA.
    entry: u32,
    /// Optional-header `SizeOfImage`, in bytes.
    image_size: u32,
    /// Optional-header `CheckSum`.
    checksum: u32,
}

/// Bytes of a module's first page read for its headers.
const HEADER_READ: usize = 0x1000;

impl PeStamp {
    /// Reads the stamp from the start of an image, the file's or a
    /// module's in memory.
    ///
    /// # Arguments
    ///
    /// * `bytes` - The image from its first byte.
    ///
    /// # Returns
    ///
    /// The stamp, or `None` when the bytes do not start with PE headers.
    fn of(bytes: &[u8]) -> Option<PeStamp> {
        let coff = pe_signature(bytes)?.checked_add(4)?;
        let opt = coff.checked_add(20)?;
        let u16_at = |off: usize, add: usize| u16_le(bytes, off.checked_add(add)?);
        let u32_at = |off: usize, add: usize| u32_le(bytes, off.checked_add(add)?);
        Some(PeStamp {
            machine: u16_at(coff, 0)?,
            timestamp: u32_at(coff, 4)?,
            magic: u16_at(opt, 0)?,
            entry: u32_at(opt, 16)?,
            image_size: u32_at(opt, 56)?,
            checksum: u32_at(opt, 64)?,
        })
    }

    /// Says how a module's stamp differs from the file's: its bitness alone
    /// when that differs, which makes every other field moot.
    ///
    /// # Arguments
    ///
    /// * `file` - The file's stamp.
    ///
    /// # Returns
    ///
    /// The differences, comma separated; empty when there are none.
    fn differences(&self, file: &PeStamp) -> String {
        let bits = |magic: u16| if magic == 0x20b { "64-bit" } else { "32-bit" };
        if self.magic != file.magic || self.machine != file.machine {
            return format!(
                "it is {} (machine {:#x}), the file {} (machine {:#x})",
                bits(self.magic),
                self.machine,
                bits(file.magic),
                file.machine
            );
        }
        let mut out = Vec::new();
        for (what, module, file) in [
            ("timestamp", self.timestamp, file.timestamp),
            ("image size", self.image_size, file.image_size),
            ("checksum", self.checksum, file.checksum),
            ("entry RVA", self.entry, file.entry),
        ] {
            if module != file {
                out.push(format!("{what} {module:#x}, the file's {file:#x}"));
            }
        }
        out.join(", ")
    }
}

/// Most candidate bases the search for the image by its code reads.
const CANDIDATES_MAX: usize = 512;

/// Fewest bytes of code the search for the image by its code compares.
const CODE_MIN: usize = 0x100;

/// Most sections a section table is read for, as the Windows loader
/// allows.
const SECTIONS_MAX: usize = 96;

/// What the headers at a candidate base say about it.
///
/// A loader that maps a prepared copy clears its entry point, checksum and
/// imports but keeps its link timestamp; a relinked build changes the
/// timestamp and may keep its first page of code, so only a stated base
/// takes one.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Headers {
    /// No PE headers read there: cleared, unmapped or never written.
    Gone,
    /// Its bitness, section table and link timestamp are the file's; the
    /// stamp fields that differ, comma separated, empty when none do.
    Agree(String),
    /// Its bitness and section table are the file's, its link timestamp is
    /// not; the stamp fields that differ.
    Relinked(String),
    /// Its headers are another image's; what differs.
    Differ(String),
}

/// Reads the headers at a process base and checks them against the file's.
///
/// # Arguments
///
/// * `mem` - The process.
/// * `base` - The candidate base.
/// * `want` - The file's stamp.
/// * `sections` - The file's section table ([`layout`]).
fn check_headers(mem: &dyn Memory, base: u64, want: &PeStamp, sections: &[(u32, u32)]) -> Headers {
    let Some(head) = mem.read(base, HEADER_READ) else {
        return Headers::Gone;
    };
    let (Some(stamp), Some(found)) = (PeStamp::of(&head), layout(&head)) else {
        return Headers::Gone;
    };
    if stamp.magic != want.magic || stamp.machine != want.machine {
        return Headers::Differ(stamp.differences(want));
    }
    if found.len() != sections.len() {
        return Headers::Differ(format!(
            "it has {} sections, the file {}",
            found.len(),
            sections.len()
        ));
    }
    let differs = found.iter().zip(sections).position(|(a, b)| a != b);
    match differs.and_then(|i| Some((i, found.get(i)?, sections.get(i)?))) {
        Some((i, (rva, size), (want_rva, want_size))) => Headers::Differ(format!(
            "its section {i} is {size:#x} bytes at RVA {rva:#x}, the file's {want_size:#x} at {want_rva:#x}"
        )),
        None if stamp.timestamp == want.timestamp => Headers::Agree(stamp.differences(want)),
        None => Headers::Relinked(stamp.differences(want)),
    }
}

/// Reads an image's section table: each section's RVA and size in memory.
///
/// # Arguments
///
/// * `bytes` - The image from its first byte.
///
/// # Returns
///
/// The sections in table order, at most [`SECTIONS_MAX`]; `None` when
/// the bytes do not start with PE headers or cut the table short.
fn layout(bytes: &[u8]) -> Option<Vec<(u32, u32)>> {
    let coff = pe_signature(bytes)?.checked_add(4)?;
    let count = usize::from(u16_le(bytes, coff.checked_add(2)?)?).min(SECTIONS_MAX);
    let opt_size = usize::from(u16_le(bytes, coff.checked_add(16)?)?);
    let table = coff.checked_add(20)?.checked_add(opt_size)?;
    (0..count)
        .map(|i| {
            let row = table.checked_add(i.checked_mul(40)?)?;
            Some((
                u32_le(bytes, row.checked_add(12)?)?,
                u32_le(bytes, row.checked_add(8)?)?,
            ))
        })
        .collect()
}

/// The file's first page of code as a loader maps it.
#[derive(Debug)]
struct CodePage<'p> {
    /// Where it sits from the image's base.
    rva: u64,
    /// Its bytes in the file.
    bytes: &'p [u8],
    /// For each byte, whether a base relocation rewrites it when the image
    /// loads away from its preferred base, so the compare skips it.
    fixed: Vec<bool>,
}

impl<'p> CodePage<'p> {
    /// Takes the first page of the file's first executable section that
    /// the file backs.
    ///
    /// # Arguments
    ///
    /// * `program` - The analysed image.
    ///
    /// # Returns
    ///
    /// The page, or `None` when no executable section holds [`CODE_MIN`]
    /// bytes of the file that no relocation rewrites, or they are all one
    /// byte.
    fn of(program: &'p Program) -> Option<CodePage<'p>> {
        let s = program
            .sections
            .iter()
            .find(|s| s.executable && s.file_size > 0)?;
        let len = usize::try_from(s.file_size.min(s.vsize).min(PAGE)).ok()?;
        let bytes = program.read_va(s.va.0, len)?;
        let word = if program.is_64 { 8 } else { 4 };
        let mut fixed = vec![false; len];
        for site in program.relocated_words() {
            let Some(from) = site.checked_add(word).and_then(|e| e.checked_sub(s.va.0)) else {
                continue;
            };
            let start = from.saturating_sub(word);
            for i in start..from {
                if let Some(f) = usize::try_from(i).ok().and_then(|i| fixed.get_mut(i)) {
                    *f = true;
                }
            }
        }
        let compared = fixed.iter().filter(|f| !**f).count();
        if compared < CODE_MIN || bytes.iter().all(|b| Some(b) == bytes.first()) {
            return None;
        }
        Some(CodePage {
            rva: s.va.0.checked_sub(program.image_base)?,
            bytes,
            fixed,
        })
    }

    /// Says whether an image at a process base holds the page.
    ///
    /// # Arguments
    ///
    /// * `mem` - The process.
    /// * `base` - The candidate image base.
    fn at(&self, mem: &dyn Memory, base: u64) -> bool {
        let Some(got) = base
            .checked_add(self.rva)
            .and_then(|va| mem.read(va, self.bytes.len()))
        else {
            return false;
        };
        got.len() == self.bytes.len()
            && got
                .iter()
                .zip(self.bytes)
                .zip(&self.fixed)
                .all(|((a, b), fixed)| *fixed || a == b)
    }

    /// Finds the one image in a process holding the page: among the
    /// modules' bases, then each executable region's base and that base
    /// less the page's RVA, at most [`CANDIDATES_MAX`] of them.
    ///
    /// # Arguments
    ///
    /// * `mem` - The process.
    /// * `want` - The file's stamp.
    /// * `sections` - The file's section table.
    ///
    /// # Returns
    ///
    /// The base, and a clause saying where it was found among how many
    /// candidates and whether the search stopped at its cap.
    ///
    /// # Errors
    ///
    /// When no candidate holds the page, or several do.
    fn find(
        &self,
        mem: &dyn Memory,
        want: &PeStamp,
        sections: &[(u32, u32)],
    ) -> Result<(u64, String), String> {
        let modules = mem.modules();
        let regions = mem.regions();
        let from_regions = regions
            .iter()
            .filter(|r| r.executable)
            .flat_map(|r| [r.base.checked_sub(self.rva), Some(r.base)])
            .flatten();
        let mut seen = std::collections::BTreeSet::new();
        let mut bases: Vec<u64> = modules
            .iter()
            .map(|m| m.base)
            .chain(from_regions)
            .filter(|b| seen.insert(*b))
            .collect();
        let cut = if bases.len() > CANDIDATES_MAX {
            format!(
                ", the search stopped at its cap of {CANDIDATES_MAX} of {} candidates",
                bases.len()
            )
        } else {
            String::new()
        };
        bases.truncate(CANDIDATES_MAX);
        let mut builds = Vec::new();
        let hits: Vec<u64> = bases
            .iter()
            .copied()
            .filter(|b| self.at(mem, *b))
            .filter(|b| match check_headers(mem, *b, want, sections) {
                Headers::Gone | Headers::Agree(_) => true,
                Headers::Relinked(why) | Headers::Differ(why) => {
                    builds.push(format!("{b:#x} ({why})"));
                    false
                }
            })
            .collect();
        let tried = bases.len();
        match hits.as_slice() {
            [] if builds.is_empty() => Err(format!(
                "no module or executable region holds the file's first page of code ({tried} candidates compared{cut})"
            )),
            [] => Err(format!(
                "the images holding the file's first page of code are other builds by their headers: {}",
                builds.join(", ")
            )),
            [base] => {
                let what = modules.iter().find(|m| m.base == *base).map_or_else(
                    || "an unlisted image".to_owned(),
                    |m| format!("module {}", m.name),
                );
                Ok((
                    *base,
                    format!(
                        "found as {what} by its first page of code, the one of {tried} candidates holding it{cut}"
                    ),
                ))
            }
            several => Err(format!(
                "{} candidates hold the file's first page of code (at {}); pass image=<base> to say which",
                several.len(),
                several
                    .iter()
                    .take(8)
                    .map(|b| format!("{b:#x}"))
                    .collect::<Vec<_>>()
                    .join(", ")
            )),
        }
    }
}

impl Rebase {
    /// Finds the analysed image in a process: at the base the agent stated,
    /// else as the module with the file's name whose headers are the
    /// file's, else as the one module or executable region holding the
    /// file's first page of code.
    ///
    /// A file name alone does not identify the image. A WOW64 process
    /// holds a 64-bit and a 32-bit `ntdll.dll`, and another build or an
    /// unrelated file can carry the same name; mapping one of those reads
    /// every static address at the wrong place and every pointer at the
    /// wrong width. So each module with the name is checked against the
    /// file's machine, bitness, link timestamp, image size, checksum and
    /// entry point, read from the module's first page in the process.
    ///
    /// A host that maps a prepared copy of the image (entry point cleared,
    /// imports removed, renamed, not the main module) defeats that check,
    /// so two weaker ones follow, each named in [`Rebase::how`]: a stated
    /// base is taken when its section table is the file's, or, its headers
    /// gone, when its first page of code is; without one, every module and
    /// executable region is a candidate base (at most 512,
    /// one page read each), and exactly one holding the file's first page
    /// of code, with no headers that say another build (bitness, section
    /// table or link timestamp), is the image.
    ///
    /// # Arguments
    ///
    /// * `program` - The analysed image.
    /// * `mem` - The process, with its modules and regions.
    /// * `stated` - The image's base in the process, when the agent gave it.
    ///
    /// # Returns
    ///
    /// The mapping, and a clause saying what it rests on: that the headers
    /// match, which header fields differ at a stated base, or where the
    /// code was found and among how many candidates.
    ///
    /// # Errors
    ///
    /// When the file is not a PE image, the stated base holds another
    /// image, or no module agrees by its headers and no single candidate by
    /// its code; the message says what differs in each.
    pub fn of(
        program: &Program,
        mem: &dyn Memory,
        stated: Option<u64>,
    ) -> Result<(Rebase, String), String> {
        let file = program
            .path
            .file_name()
            .map(|n| n.to_string_lossy().into_owned())
            .unwrap_or_default();
        let want = PeStamp::of(&program.bytes).ok_or_else(|| {
            format!("{file} is not a PE image, so no module can be checked to be it")
        })?;
        let sections = layout(&program.bytes).unwrap_or_default();
        let found =
            |base: u64, how: Match, why: String| (Rebase::at(program, &want, base, how), why);
        if let Some(base) = stated {
            return match check_headers(mem, base, &want, &sections) {
                Headers::Agree(differs) if differs.is_empty() => Ok(found(
                    base,
                    Match::Stated,
                    "its headers match the file".to_owned(),
                )),
                Headers::Agree(differs) | Headers::Relinked(differs) => Ok(found(
                    base,
                    Match::Stated,
                    format!("its sections match the file's, its headers differ ({differs})"),
                )),
                Headers::Differ(why) => {
                    Err(format!("the image at {base:#x} is not the file: {why}"))
                }
                Headers::Gone => match CodePage::of(program) {
                    Some(page) if page.at(mem, base) => Ok(found(
                        base,
                        Match::Stated,
                        "it has no PE headers, and its first page of code is the file's".to_owned(),
                    )),
                    Some(_) => Err(format!(
                        "{base:#x} has no PE headers, and its first page of code is not the file's"
                    )),
                    None => Err(format!(
                        "{base:#x} has no PE headers, and the file has no page of code to compare"
                    )),
                },
            };
        }
        let by_name = match Rebase::by_stamp(mem, &file, &want) {
            Ok(base) => {
                return Ok(found(
                    base,
                    Match::Stamp,
                    "its headers match the file".to_owned(),
                ));
            }
            Err(why) => why,
        };
        let Some(page) = CodePage::of(program) else {
            return Err(format!(
                "{by_name}; the file has no page of code to look for elsewhere"
            ));
        };
        let (base, why) = page
            .find(mem, &want, &sections)
            .map_err(|e| format!("{by_name}; {e}"))?;
        Ok(found(base, Match::Code, why))
    }

    /// Finds the module with a file name whose headers carry a stamp.
    ///
    /// # Arguments
    ///
    /// * `mem` - The process, with its modules.
    /// * `file` - The analysed file's name.
    /// * `want` - The file's stamp.
    ///
    /// # Returns
    ///
    /// The module's base.
    ///
    /// # Errors
    ///
    /// When no module has the name, or none of those that do has the
    /// stamp; the message says what differs in each.
    fn by_stamp(mem: &dyn Memory, file: &str, want: &PeStamp) -> Result<u64, String> {
        let modules = mem.modules();
        let named: Vec<&Module> = modules
            .iter()
            .filter(|m| m.name.eq_ignore_ascii_case(file))
            .collect();
        if named.is_empty() {
            return Err(format!("no module of the process is named {file}"));
        }
        let mut differs = Vec::with_capacity(named.len());
        for module in named {
            let found = mem
                .read(module.base, HEADER_READ)
                .and_then(|b| PeStamp::of(&b));
            match found {
                Some(stamp) if stamp == *want => return Ok(module.base),
                Some(stamp) => differs.push(format!(
                    "{} at {:#x} is another build ({})",
                    module.name,
                    module.base,
                    stamp.differences(want)
                )),
                None => differs.push(format!(
                    "{} at {:#x} has no readable PE headers",
                    module.name, module.base
                )),
            }
        }
        Err(differs.join("; "))
    }

    /// Maps the image at a process base.
    ///
    /// # Arguments
    ///
    /// * `program` - The analysed image.
    /// * `want` - The file's stamp, for its image size.
    /// * `live_base` - The image's base in the process.
    /// * `how` - What the mapping rests on.
    fn at(program: &Program, want: &PeStamp, live_base: u64, how: Match) -> Rebase {
        let size_end = program
            .image_base
            .saturating_add(u64::from(want.image_size));
        let end = program
            .sections
            .iter()
            .map(|s| s.va.0.saturating_add(s.vsize))
            .fold(size_end, u64::max);
        Rebase {
            static_base: program.image_base,
            static_end: end,
            live_base,
            how,
        }
    }
}

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests {
    use super::*;
    use crate::live::Region;
    use crate::live::tests::Fake;

    /// PE headers for a test image: `MZ`, the PE signature at `0x80`, the
    /// COFF machine and timestamp, and the optional header's magic and
    /// image size.
    fn headers(machine: u16, magic: u16, timestamp: u32, image_size: u32) -> Vec<u8> {
        let mut b = vec![0u8; 0x200];
        b[..2].copy_from_slice(b"MZ");
        b[0x3c..0x40].copy_from_slice(&0x80u32.to_le_bytes());
        b[0x80..0x84].copy_from_slice(b"PE\0\0");
        b[0x84..0x86].copy_from_slice(&machine.to_le_bytes());
        b[0x88..0x8c].copy_from_slice(&timestamp.to_le_bytes());
        b[0x98..0x9a].copy_from_slice(&magic.to_le_bytes());
        b[0xd0..0xd4].copy_from_slice(&image_size.to_le_bytes());
        b
    }

    /// The image is the module whose headers in memory are the file's.
    ///
    /// Of three modules with its name, the 64-bit one and another build are
    /// passed over, and a file no module agrees with is refused with what
    /// differs in each.
    #[test]
    fn the_image_is_matched_by_its_headers_not_its_name() {
        let file = headers(0x14c, 0x10b, 0x1234, 0x5000);
        let mut program = Program::raw(
            file.clone(),
            crate::program::Arch::X86,
            0x40_0000,
            None,
            Vec::new(),
        );
        program.path = std::path::PathBuf::from("C:/w/ntdll.dll");
        let mut data = vec![0u8; 0x3000];
        data[..0x200].copy_from_slice(&headers(0x8664, 0x20b, 0x9999, 0x8000));
        data[0x1000..0x1200].copy_from_slice(&headers(0x14c, 0x10b, 0x7777, 0x5000));
        data[0x2000..0x2200].copy_from_slice(&file);
        let module = |base, size| Module {
            name: "NTDLL.DLL".to_owned(),
            path: String::new(),
            base,
            size,
        };
        let mut mem = Fake {
            base: 0x10_0000,
            data,
            modules: vec![
                module(0x10_0000, 0x8000),
                module(0x10_1000, 0x5000),
                module(0x10_2000, 0x5000),
            ],
            exec: Vec::new(),
        };
        let (r, why) = Rebase::of(&program, &mem, None).unwrap();
        assert_eq!((r.live_base, r.how), (0x10_2000, Match::Stamp));
        assert_eq!(why, "its headers match the file");
        assert_eq!(r.to_live(0x40_1000), Some(0x10_3000));
        mem.modules.pop();
        let refused = Rebase::of(&program, &mem, None).unwrap_err();
        assert!(
            refused.contains("NTDLL.DLL at 0x100000 is another build (it is 64-bit (machine 0x8664), the file 32-bit (machine 0x14c));"),
            "{refused}"
        );
        assert!(
            refused.contains(
                "NTDLL.DLL at 0x101000 is another build (timestamp 0x7777, the file's 0x1234)"
            ),
            "{refused}"
        );
        program.path = std::path::PathBuf::from("other.dll");
        assert_eq!(
            Rebase::of(&program, &mem, None).unwrap_err(),
            "no module of the process is named other.dll; the file has no page of code to look for elsewhere"
        );
    }

    /// A PE32+ test image: a `.text` page of code at RVA `0x1000` and a
    /// `.reloc` section fixing up the word at RVA `0x1020`, with the entry
    /// point and checksum given.
    fn image(entry: u32, checksum: u32) -> Vec<u8> {
        let mut b = headers(0x8664, 0x20b, 0x1234, 0x3000);
        b.resize(0x800, 0);
        let mut put = |at: usize, v: &[u8]| b[at..at + v.len()].copy_from_slice(v);
        put(0x86, &2u16.to_le_bytes());
        put(0x94, &0xf0u16.to_le_bytes());
        put(0xa8, &entry.to_le_bytes());
        put(0xd8, &checksum.to_le_bytes());
        put(0x104, &16u32.to_le_bytes());
        put(0x130, &[0x00, 0x20, 0, 0, 0x0c, 0, 0, 0]);
        for (row, rva, size, raw) in [
            (0x188, 0x1000u32, 0x200u32, 0x400u32),
            (0x1b0, 0x2000, 0x0c, 0x600),
        ] {
            put(row + 8, &size.to_le_bytes());
            put(row + 12, &rva.to_le_bytes());
            put(row + 16, &size.to_le_bytes());
            put(row + 20, &raw.to_le_bytes());
        }
        put(0x600, &[0, 0x10, 0, 0, 0x0c, 0, 0, 0, 0x20, 0xa0, 0, 0]);
        for (i, byte) in b[0x400..0x600].iter_mut().enumerate() {
            *byte = u8::try_from(i % 251).unwrap();
        }
        b
    }

    /// The analysed title: [`image`] with entry `0x1010` and checksum
    /// `0x1111`, at its preferred base `0x1_4000_0000`.
    ///
    /// # Arguments
    ///
    /// * `pe` - Read its relocations, as a loaded PE's are; a raw image
    ///   has none.
    fn title(pe: bool) -> Program {
        use crate::program::{Arch, BinaryFormat, Section};
        let base = 0x1_4000_0000;
        let mut p = Program::raw(
            image(0x1010, 0x1111),
            Arch::X86_64,
            base,
            None,
            vec![
                Section::mapped(".text", base + 0x1000, 0x400, 0x200, false, true),
                Section::mapped(".reloc", base + 0x2000, 0x600, 0x0c, false, false),
            ],
        );
        if pe {
            p.format = BinaryFormat::Pe;
        }
        p.path = std::path::PathBuf::from("C:/w/title.exe");
        p
    }

    /// Builds a host process holding a prepared copy of the title at each
    /// offset given.
    ///
    /// The host is `host.exe` at `0x10_0000`, with other headers and no
    /// code. Each copy has its entry point and checksum cleared and its
    /// fixed-up word rebased, and is listed as `title_copy.dll` when
    /// `listed`.
    fn host(at: &[usize], listed: bool) -> Fake {
        let mut copy = image(0, 0);
        copy[0x420..0x428].copy_from_slice(&0x10_5000u64.to_le_bytes());
        let mut data = vec![0u8; 0xa000];
        data[..0x200].copy_from_slice(&headers(0x8664, 0x20b, 0x9999, 0x3000));
        let module = |name: &str, base| Module {
            name: name.to_owned(),
            path: String::new(),
            base,
            size: 0x3000,
        };
        let mut modules = vec![module("host.exe", 0x10_0000)];
        for &off in at {
            data[off..off + 0x400].copy_from_slice(&copy[..0x400]);
            data[off + 0x1000..off + 0x1200].copy_from_slice(&copy[0x400..0x600]);
            data[off + 0x2000..off + 0x200c].copy_from_slice(&copy[0x600..0x60c]);
            if listed {
                modules.push(module("title_copy.dll", 0x10_0000 + off as u64));
            }
        }
        Fake {
            base: 0x10_0000,
            data,
            modules,
            exec: Vec::new(),
        }
    }

    /// A prepared copy, renamed and its entry point cleared, maps by its code
    /// or at a stated base.
    ///
    /// The code compare skips the rebased word, and a stated base is taken
    /// by its section table, saying what header fields differ. A stated base
    /// whose sections are another image's is refused, and so is the copy
    /// when the relocations are not known to skip.
    #[test]
    fn a_prepared_copy_maps_by_its_code_or_a_stated_base() {
        let mem = host(&[0x4000], true);
        let (r, why) = Rebase::of(&title(true), &mem, None).unwrap();
        assert_eq!((r.live_base, r.how), (0x10_4000, Match::Code));
        assert_eq!(r.to_live(0x1_4000_1010), Some(0x10_5010));
        assert_eq!(
            why,
            "found as module title_copy.dll by its first page of code, the one of 2 candidates holding it"
        );
        let (r, why) = Rebase::of(&title(true), &mem, Some(0x10_4000)).unwrap();
        assert_eq!((r.live_base, r.how), (0x10_4000, Match::Stated));
        assert_eq!(
            why,
            "its sections match the file's, its headers differ (checksum 0x0, the file's 0x1111, entry RVA 0x0, the file's 0x1010)"
        );
        assert_eq!(
            Rebase::of(&title(true), &mem, Some(0x10_0000)).unwrap_err(),
            "the image at 0x100000 is not the file: it has 0 sections, the file 2"
        );
        assert_eq!(
            Rebase::of(&title(false), &mem, None).unwrap_err(),
            "no module of the process is named title.exe; no module or executable region holds the file's first page of code (2 candidates compared)"
        );
        let top = Rebase {
            live_base: u64::MAX - 0xfff,
            ..r
        };
        assert_eq!(top.to_live(0x1_4000_2000), None, "past the top");
        assert_eq!(top.to_static(u64::MAX - 1), Some(0x1_4000_0ffe));
    }

    /// A copy whose code differs stays unmapped, and a relinked one maps
    /// only at a stated base.
    ///
    /// Code that differs is not mapped by the search, nor at a stated base
    /// whose headers are gone; a relinked copy (another link timestamp) is
    /// refused by the search. With its headers gone and its code the
    /// file's, a stated base maps.
    #[test]
    fn a_copy_whose_code_differs_stays_unmapped() {
        let mut mem = host(&[0x4000], true);
        mem.data[0x5100] ^= 0xff;
        assert_eq!(
            Rebase::of(&title(true), &mem, None).unwrap_err(),
            "no module of the process is named title.exe; no module or executable region holds the file's first page of code (2 candidates compared)"
        );
        mem.data[0x4000..0x4200].fill(0);
        assert_eq!(
            Rebase::of(&title(true), &mem, Some(0x10_4000)).unwrap_err(),
            "0x104000 has no PE headers, and its first page of code is not the file's"
        );
        mem.data[0x5100] ^= 0xff;
        let mut relinked = host(&[0x4000], true);
        relinked.data[0x4088] ^= 0xff;
        assert_eq!(
            Rebase::of(&title(true), &relinked, None).unwrap_err(),
            "no module of the process is named title.exe; the images holding the file's first page of code are other builds by their headers: 0x104000 (timestamp 0x12cb, the file's 0x1234, checksum 0x0, the file's 0x1111, entry RVA 0x0, the file's 0x1010)"
        );
        let (r, _) = Rebase::of(&title(true), &relinked, Some(0x10_4000)).unwrap();
        assert_eq!(r.how, Match::Stated);
        let (r, why) = Rebase::of(&title(true), &mem, Some(0x10_4000)).unwrap();
        assert_eq!((r.live_base, r.how), (0x10_4000, Match::Stated));
        assert_eq!(
            why,
            "it has no PE headers, and its first page of code is the file's"
        );
    }

    /// An image no module lists is found by its executable region; two
    /// copies are refused as ambiguous; a search past its cap of candidates
    /// says it stopped.
    #[test]
    fn the_code_search_finds_one_unlisted_image_and_says_when_it_stopped() {
        let code = |base| Region {
            base,
            size: 0x1000,
            writable: false,
            executable: true,
            image: true,
        };
        let mut mem = host(&[0x4000], false);
        mem.exec = vec![code(0x10_5000)];
        let (r, why) = Rebase::of(&title(true), &mem, None).unwrap();
        assert_eq!((r.live_base, r.how), (0x10_4000, Match::Code));
        assert_eq!(
            why,
            "found as an unlisted image by its first page of code, the one of 3 candidates holding it"
        );
        let two = host(&[0x4000, 0x7000], true);
        assert_eq!(
            Rebase::of(&title(true), &two, None).unwrap_err(),
            "no module of the process is named title.exe; 2 candidates hold the file's first page of code (at 0x104000, 0x107000); pass image=<base> to say which"
        );
        let mut many = host(&[0x4000], true);
        many.exec = (0..600u64)
            .map(|i| code(0x100_0000 + i * 0x1_0000))
            .collect();
        let (r, why) = Rebase::of(&title(true), &many, None).unwrap();
        assert_eq!(r.live_base, 0x10_4000);
        assert_eq!(
            why,
            "found as module title_copy.dll by its first page of code, the one of 512 candidates holding it, the search stopped at its cap of 512 of 1202 candidates"
        );
    }
}
