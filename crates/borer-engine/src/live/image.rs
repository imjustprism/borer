//! Finding the analysed image in a process.
//!
//! The image is the module with the file's name whose headers carry the
//! file's stamp; failing that, a base the agent stated whose headers or code
//! are the file's, or the one module or executable region holding the
//! file's code ([`Rebase::of`]).

use super::{Evidence, Match, Memory, Module, PAGE, Rebase};
use crate::num::{from_usize, u16_le, u32_le};
use crate::program::Program;
use crate::program::pe::{pe_signature, raw_rows, section_count, section_table};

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

/// Most refused candidates a search's answer lists.
const BUILDS_SHOWN: usize = 4;

/// Fewest bytes of a page of code, past those relocations rewrite, a
/// compare takes.
const CODE_MIN: usize = 0x100;

/// Most header bytes read for a section table that runs past the first
/// page: the loader allows 65535 sections, of which this covers about
/// 1600.
const HEADERS_MAX: usize = 0x1_0000;

/// Most pages of code a candidate is compared by, whatever the number of
/// executable sections.
const PAGES_MAX: usize = 16;

/// What the headers at a candidate base say about it.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Headers {
    /// Nothing at the base reads as PE headers.
    Gone,
    /// PE headers of another bitness or machine, or of another link
    /// timestamp and a section table not the file's or not read; what
    /// differs.
    Other(String),
    /// The file's bitness and link timestamp, not its section RVAs and
    /// sizes; what differs.
    Table(String),
    /// The file's bitness and link timestamp, a section table that does
    /// not read whole; why.
    Unread(String),
    /// The file's stamp and section table.
    Same,
    /// The file's bitness, section table and link timestamp; the stamp
    /// fields that differ, as a loader that prepared a copy leaves them.
    Prepared(String),
    /// The file's bitness and section table, another link timestamp; the
    /// stamp fields that differ.
    Relinked(String),
}

/// Reads the headers at a process base and checks them against the file's.
///
/// A section table that runs past the first page is read whole, up to
/// [`HEADERS_MAX`] bytes.
///
/// # Arguments
///
/// * `mem` - The process.
/// * `base` - The candidate base.
/// * `want` - The file's stamp.
/// * `sections` - The file's section table ([`layout`]).
fn check_headers(mem: &dyn Memory, base: u64, want: &PeStamp, sections: &[(u32, u32)]) -> Headers {
    let Some(mut head) = mem.read(base, HEADER_READ) else {
        return Headers::Gone;
    };
    let Some(stamp) = PeStamp::of(&head) else {
        return Headers::Gone;
    };
    if stamp.magic != want.magic || stamp.machine != want.machine {
        return Headers::Other(stamp.differences(want));
    }
    let table = |verdict: fn(String) -> Headers, why: String| {
        if stamp.timestamp == want.timestamp {
            verdict(why)
        } else {
            Headers::Other(format!("{}, and {why}", stamp.differences(want)))
        }
    };
    let need = section_count(&head)
        .zip(section_table(&head))
        .and_then(|(n, at)| n.checked_mul(40)?.checked_add(at));
    match need {
        Some(need) if need > HEADERS_MAX => {
            return table(
                Headers::Unread,
                format!("its section table runs past the {HEADERS_MAX:#x} bytes of headers read"),
            );
        }
        Some(need) if need > head.len() => {
            if let Some(more) = mem.read(base, need) {
                head = more;
            }
        }
        Some(_) | None => {}
    }
    let found = match layout(&head) {
        Ok(found) => found,
        Err(why) => return table(Headers::Unread, why),
    };
    if found.len() != sections.len() {
        return table(
            Headers::Table,
            format!(
                "it has {} sections, the file {}",
                found.len(),
                sections.len()
            ),
        );
    }
    let differs = found.iter().zip(sections).position(|(a, b)| a != b);
    match differs.and_then(|i| Some((i, found.get(i)?, sections.get(i)?))) {
        Some((i, (rva, size), (want_rva, want_size))) => table(
            Headers::Table,
            format!(
                "its section {i} is {size:#x} bytes at RVA {rva:#x}, the file's {want_size:#x} at {want_rva:#x}"
            ),
        ),
        None if stamp == *want => Headers::Same,
        None if stamp.timestamp == want.timestamp => Headers::Prepared(stamp.differences(want)),
        None => Headers::Relinked(stamp.differences(want)),
    }
}

/// Reads an image's section table: each section's RVA and size in memory.
///
/// # Arguments
///
/// * `bytes` - The image from its first byte.
///
/// # Errors
///
/// When the bytes are not PE headers or end inside the table; the
/// message says which.
fn layout(bytes: &[u8]) -> Result<Vec<(u32, u32)>, String> {
    let count = section_count(bytes).ok_or_else(|| "it has no PE headers".to_owned())?;
    let rows: Vec<(u32, u32)> = raw_rows(bytes).map(|r| (r.rva, r.vsize)).collect();
    if rows.len() < count {
        return Err(format!(
            "its section table is cut short after {} of {count} rows",
            rows.len()
        ));
    }
    Ok(rows)
}

/// A page of the file's code as a loader maps it.
#[derive(Debug)]
struct Page<'p> {
    /// Where it sits from the image's base.
    rva: u64,
    /// Its bytes in the file.
    bytes: &'p [u8],
    /// For each byte, whether a base relocation rewrites it when the image
    /// loads away from its preferred base, so the compare skips it.
    fixed: Vec<bool>,
}

impl<'p> Page<'p> {
    /// Takes a page of the file's code, marking the bytes relocations
    /// rewrite.
    ///
    /// # Arguments
    ///
    /// * `program` - The analysed image.
    /// * `va` - The page's first address.
    /// * `len` - Its length in bytes.
    /// * `sites` - The relocated words' addresses, in address order.
    /// * `word` - Their width in bytes.
    ///
    /// # Returns
    ///
    /// The page, or `None` when the file does not hold it, or fewer than
    /// [`CODE_MIN`] of its bytes are left to compare or they are all one
    /// byte.
    fn of(program: &'p Program, va: u64, len: usize, sites: &[u64], word: u64) -> Option<Page<'p>> {
        let bytes = program.read_va(va, len)?;
        let end = va.checked_add(from_usize(len))?;
        let from = sites.partition_point(|s| s.saturating_add(word) <= va);
        let mut fixed = vec![false; len];
        for site in sites
            .get(from..)
            .unwrap_or_default()
            .iter()
            .take_while(|s| **s < end)
        {
            for at in *site..site.saturating_add(word) {
                let i = at.checked_sub(va).and_then(|i| usize::try_from(i).ok());
                if let Some(f) = i.and_then(|i| fixed.get_mut(i)) {
                    *f = true;
                }
            }
        }
        let mut kept = bytes
            .iter()
            .zip(&fixed)
            .filter(|(_, f)| !**f)
            .map(|(b, _)| *b);
        let first = kept.next()?;
        let (count, varied) = kept.fold((1usize, false), |(n, v), b| (n + 1, v || b != first));
        (count >= CODE_MIN && varied).then_some(Page {
            rva: va.checked_sub(program.image_base)?,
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
}

/// The pages of the file's code a search compares.
#[derive(Debug)]
struct Code<'p> {
    /// The page every candidate is screened by.
    first: Page<'p>,
    /// The other pages: each executable section's first, and the first
    /// section's last; an image without headers must hold them too.
    rest: Vec<Page<'p>>,
}

impl<'p> Code<'p> {
    /// Takes the first page of each executable section the file backs, and
    /// the last page of the first, at most [`PAGES_MAX`] in all.
    ///
    /// # Arguments
    ///
    /// * `program` - The analysed image.
    ///
    /// # Returns
    ///
    /// The pages, or `None` when no page qualifies ([`Page::of`]).
    fn of(program: &'p Program) -> Option<Code<'p>> {
        let mut sites = program.relocated_words();
        sites.sort_unstable();
        let word = if program.is_64 { 8 } else { 4 };
        let mut pages = Vec::new();
        let code = program
            .sections
            .iter()
            .filter(|s| s.executable && s.file_size > 0);
        for (k, s) in code.enumerate() {
            let size = s.file_size.min(s.vsize);
            let mut spans = vec![(s.va.0, size.min(PAGE))];
            if k == 0 && size > PAGE {
                let off = (size - 1) / PAGE * PAGE;
                spans.push((s.va.0.saturating_add(off), size - off));
            }
            for (va, len) in spans {
                let page = usize::try_from(len)
                    .ok()
                    .and_then(|len| Page::of(program, va, len, &sites, word));
                pages.extend(page);
            }
            if pages.len() >= PAGES_MAX {
                break;
            }
        }
        pages.truncate(PAGES_MAX);
        let mut pages = pages.into_iter();
        Some(Code {
            first: pages.next()?,
            rest: pages.collect(),
        })
    }

    /// Checks that an image at a process base holds every page, as one
    /// without headers must.
    ///
    /// # Arguments
    ///
    /// * `mem` - The process.
    /// * `base` - The candidate image base.
    ///
    /// # Returns
    ///
    /// The number of pages compared.
    ///
    /// # Errors
    ///
    /// When the file has only one page to compare, or a page differs; the
    /// message says which.
    fn check(&self, mem: &dyn Memory, base: u64) -> Result<usize, String> {
        if self.rest.is_empty() {
            return Err("the file has only one page of code to compare".to_owned());
        }
        match std::iter::once(&self.first)
            .chain(&self.rest)
            .find(|p| !p.at(mem, base))
        {
            Some(p) => Err(format!("its code at RVA {:#x} is not the file's", p.rva)),
            None => Ok(self.rest.len().saturating_add(1)),
        }
    }

    /// Lists the candidate bases: the modules', then each executable
    /// region's base and that base less the first page's RVA, leaving out
    /// a region's that falls inside a listed module, whose own base is a
    /// candidate.
    ///
    /// # Arguments
    ///
    /// * `modules` - The process's modules.
    /// * `regions` - Its committed regions.
    ///
    /// # Returns
    ///
    /// The first [`CANDIDATES_MAX`] distinct bases, and how many there are
    /// in all, at most: the count past the cap is not deduplicated.
    fn candidates(&self, modules: &[Module], regions: &[super::Region]) -> (Vec<u64>, usize) {
        let mut spans: Vec<(u64, u64)> = modules
            .iter()
            .map(|m| (m.base, m.base.saturating_add(m.size)))
            .collect();
        spans.sort_unstable();
        let inside = |b: u64| {
            let k = spans.partition_point(|(start, _)| *start <= b);
            k.checked_sub(1)
                .and_then(|k| spans.get(k))
                .is_some_and(|(_, end)| b < *end)
        };
        let from_regions = regions
            .iter()
            .filter(|r| r.executable)
            .flat_map(|r| [r.base.checked_sub(self.first.rva), Some(r.base)])
            .flatten()
            .filter(|b| !inside(*b));
        let mut kept = std::collections::BTreeSet::new();
        let mut bases = Vec::with_capacity(CANDIDATES_MAX);
        let mut total = 0usize;
        for b in modules.iter().map(|m| m.base).chain(from_regions) {
            if kept.contains(&b) {
                continue;
            }
            total = total.saturating_add(1);
            if bases.len() < CANDIDATES_MAX {
                kept.insert(b);
                bases.push(b);
            }
        }
        (bases, total)
    }

    /// Finds the one image in a process holding the file's code, among at
    /// most [`CANDIDATES_MAX`] candidates ([`Code::candidates`]).
    ///
    /// A candidate holding the first page is the image when its headers
    /// are the file's or a prepared copy's, or when they are gone or their
    /// section table is not the file's and it holds every page compared;
    /// one whose headers say another build or bitness is refused.
    ///
    /// # Arguments
    ///
    /// * `mem` - The process.
    /// * `want` - The file's stamp.
    /// * `sections` - The file's section table.
    ///
    /// # Returns
    ///
    /// The base, what it shows, and a clause saying where it was found.
    ///
    /// # Errors
    ///
    /// When no candidate is the image, or several are.
    fn find(
        &self,
        mem: &dyn Memory,
        want: &PeStamp,
        sections: &[(u32, u32)],
    ) -> Result<(u64, Evidence, String), String> {
        let modules = mem.modules();
        let (bases, total) = self.candidates(&modules, &mem.regions());
        let tried = bases.len();
        let (among, cut) = if total > tried {
            (
                format!("the first {tried} candidates"),
                format!(
                    "; the search stopped at its cap of {tried} of up to {total} candidates, so another image may hold the code too"
                ),
            )
        } else {
            (format!("{tried} candidates"), String::new())
        };
        let mut hits = Vec::new();
        let mut builds = Vec::new();
        for &b in bases.iter().filter(|b| self.first.at(mem, **b)) {
            match check_headers(mem, b, want, sections) {
                Headers::Same => hits.push((b, Evidence::Headers, String::new())),
                Headers::Prepared(d) => hits.push((b, Evidence::Fields, d)),
                Headers::Gone => match self.check(mem, b) {
                    Ok(pages) => hits.push((b, Evidence::NoHeaders { pages }, String::new())),
                    Err(why) => builds.push(format!("{b:#x} (no PE headers, and {why})")),
                },
                Headers::Table(why) => match self.check(mem, b) {
                    Ok(pages) => hits.push((b, Evidence::Table { pages }, why)),
                    Err(e) => builds.push(format!("{b:#x} ({why}, and {e})")),
                },
                Headers::Unread(why) => match self.check(mem, b) {
                    Ok(pages) => hits.push((b, Evidence::Unread { pages }, why)),
                    Err(e) => builds.push(format!("{b:#x} ({why}, and {e})")),
                },
                Headers::Relinked(why) | Headers::Other(why) => {
                    builds.push(format!("{b:#x} ({why})"));
                }
            }
        }
        let shown = if builds.len() > BUILDS_SHOWN {
            format!(" (showing {BUILDS_SHOWN} of {})", builds.len())
        } else {
            String::new()
        };
        let refused = builds.len();
        builds.truncate(BUILDS_SHOWN);
        match hits.as_slice() {
            [] if refused == 0 => Err(format!(
                "no module or executable region holds the file's first page of code ({among} compared{cut})"
            )),
            [] => Err(format!(
                "the images holding the file's first page of code are not the file by their headers or code{shown}: {}{cut}",
                builds.join(", ")
            )),
            [(base, evidence, differs)] => {
                let what = modules.iter().find(|m| m.base == *base).map_or_else(
                    || "an unlisted image".to_owned(),
                    |m| format!("module {}", m.name),
                );
                let others = if refused == 0 {
                    String::new()
                } else {
                    format!(
                        "; {refused} other(s) holding its first page are not the file by their headers or code"
                    )
                };
                Ok((
                    *base,
                    *evidence,
                    format!(
                        "found as {what}, {}{}, the one of {among} holding it{others}{cut}",
                        Match::Code(*evidence).basis().unwrap_or_default(),
                        detail(differs)
                    ),
                ))
            }
            several => Err(format!(
                "{} candidates hold the file's code (at {}); pass image=<base> to say which",
                several.len(),
                several
                    .iter()
                    .take(8)
                    .map(|(b, _, _)| format!("{b:#x}"))
                    .collect::<Vec<_>>()
                    .join(", ")
            )),
        }
    }
}

/// Spells the stamp fields that differ as a parenthesis after a clause.
///
/// # Arguments
///
/// * `differs` - The fields, comma separated; empty when none differ.
fn detail(differs: &str) -> String {
    if differs.is_empty() {
        String::new()
    } else {
        format!(" ({differs})")
    }
}

impl Rebase {
    /// Finds the analysed image in a process: at the base the agent stated,
    /// else as the module with the file's name whose headers are the
    /// file's, else as the one module or executable region holding the
    /// file's code.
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
    /// so weaker ones follow, each named in [`Rebase::how`]. A stated base
    /// is taken by its headers when its bitness and section table are the
    /// file's, else, when its headers are gone or carry the file's link
    /// timestamp, by every page of code [`Code`] compares. Without one,
    /// every module and executable region is a candidate base (at most
    /// 512, one page read each), and exactly one holding the file's first
    /// page of code is the image: its headers the file's or a prepared
    /// copy's (same link timestamp), or gone or of the file's link
    /// timestamp with another section table, and every other page compared
    /// the file's.
    ///
    /// # Arguments
    ///
    /// * `program` - The analysed image.
    /// * `mem` - The process, with its modules and regions.
    /// * `stated` - The image's base in the process, when the agent gave it.
    ///
    /// # Returns
    ///
    /// The mapping, and a clause saying what it rests on and, when the
    /// image was found by its code, why the name did not find it.
    ///
    /// # Errors
    ///
    /// When the file is not a PE image or its section table does not read,
    /// the stated base holds another image, or no module agrees by its
    /// headers and no single candidate by its code; the message says what
    /// differs in each.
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
        let found =
            |base: u64, how: Match, why: String| (Rebase::at(program, &want, base, how), why);
        let table = || {
            layout(&program.bytes).map_err(|why| {
                format!("{file}'s own section table does not read ({why}), so no other image can be checked against it")
            })
        };
        if let Some(base) = stated {
            let (how, why) = Rebase::stated(program, mem, &want, &table()?, base)?;
            return Ok(found(base, how, why));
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
        let sections = table().map_err(|e| format!("{by_name}; {e}"))?;
        let Some(code) = Code::of(program) else {
            return Err(format!(
                "{by_name}; the file has no page of code to look for elsewhere"
            ));
        };
        let (base, evidence, why) = code
            .find(mem, &want, &sections)
            .map_err(|e| format!("{by_name}; {e}"))?;
        Ok(found(
            base,
            Match::Code(evidence),
            format!("{why}; by name, {by_name}"),
        ))
    }

    /// Checks the image at a base the agent stated.
    ///
    /// Headers with the file's stamp and section table are a match as good
    /// as the module's name; the file's bitness and section table with
    /// other fields map as stated, saying which differ; a section table not
    /// the file's, or no headers at all, map only when every page of code
    /// [`Code`] compares is the file's.
    ///
    /// # Arguments
    ///
    /// * `program` - The analysed image.
    /// * `mem` - The process.
    /// * `want` - The file's stamp.
    /// * `sections` - The file's section table.
    /// * `base` - The stated base.
    ///
    /// # Returns
    ///
    /// What the mapping rests on, and the clause saying so.
    ///
    /// # Errors
    ///
    /// When the base holds another bitness, or neither headers nor code
    /// that are the file's; the message says what differs.
    fn stated(
        program: &Program,
        mem: &dyn Memory,
        want: &PeStamp,
        sections: &[(u32, u32)],
        base: u64,
    ) -> Result<(Match, String), String> {
        let code = || {
            Code::of(program)
                .ok_or_else(|| "the file has no page of code to compare".to_owned())?
                .check(mem, base)
        };
        let with = |e: Evidence, differs: &str| {
            let how = Match::Stated(e);
            (
                how,
                format!("{}{}", how.basis().unwrap_or_default(), detail(differs)),
            )
        };
        let by_code = |evidence: fn(usize) -> Evidence, why: &str| {
            code()
                .map(|pages| with(evidence(pages), why))
                .map_err(|e| format!("the image at {base:#x} is not the file: {why}, and {e}"))
        };
        match check_headers(mem, base, want, sections) {
            Headers::Same => Ok((Match::Stamp, "its headers match the file".to_owned())),
            Headers::Prepared(d) => Ok(with(Evidence::Fields, &d)),
            Headers::Relinked(d) => Ok(with(Evidence::Timestamp, &d)),
            Headers::Table(why) => by_code(|pages| Evidence::Table { pages }, &why),
            Headers::Unread(why) => by_code(|pages| Evidence::Unread { pages }, &why),
            Headers::Gone => code()
                .map(|pages| with(Evidence::NoHeaders { pages }, ""))
                .map_err(|e| format!("{base:#x} has no PE headers, and {e}")),
            Headers::Other(why) => Err(format!("the image at {base:#x} is not the file: {why}")),
        }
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
                Some(stamp) => {
                    let what = if stamp.timestamp == want.timestamp
                        && stamp.magic == want.magic
                        && stamp.machine == want.machine
                    {
                        "has other headers"
                    } else {
                        "is another build"
                    };
                    differs.push(format!(
                        "{} at {:#x} {what} ({})",
                        module.name,
                        module.base,
                        stamp.differences(want)
                    ));
                }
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

    /// The test title's code: `0x200` bytes, no two neighbours alike.
    const CODE: [u8; 0x200] = {
        let mut c = [0u8; 0x200];
        let (mut i, mut v) = (0, 0u8);
        while i < 0x200 {
            c[i] = v;
            v = if v == 250 { 0 } else { v + 1 };
            i += 1;
        }
        c
    };

    /// A PE32+ test image: `.text` holding `code` at RVA `0x1000`, `.init`
    /// at `0x2000` and a `.reloc` section at `0x3000` fixing up the word at
    /// RVA `0x1020`, with the entry point and checksum given.
    fn image(entry: u32, checksum: u32, code: &[u8]) -> Vec<u8> {
        let mut b = headers(0x8664, 0x20b, 0x1234, 0x4000);
        b.resize(0x800, 0);
        let mut put = |at: usize, v: &[u8]| b[at..at + v.len()].copy_from_slice(v);
        put(0x86, &3u16.to_le_bytes());
        put(0x94, &0xf0u16.to_le_bytes());
        put(0xa8, &entry.to_le_bytes());
        put(0xd8, &checksum.to_le_bytes());
        put(0x104, &16u32.to_le_bytes());
        put(0x130, &[0x00, 0x30, 0, 0, 0x0c, 0, 0, 0]);
        let len = u32::try_from(code.len()).unwrap();
        for (row, rva, size, raw) in [
            (0x188, 0x1000u32, len, 0x400u32),
            (0x1b0, 0x2000, 0x100, 0x600),
            (0x1d8, 0x3000, 0x0c, 0x700),
        ] {
            put(row + 8, &size.to_le_bytes());
            put(row + 12, &rva.to_le_bytes());
            put(row + 16, &size.to_le_bytes());
            put(row + 20, &raw.to_le_bytes());
        }
        put(0x400, code);
        put(0x700, &[0, 0x10, 0, 0, 0x0c, 0, 0, 0, 0x20, 0xa0, 0, 0]);
        for (i, byte) in b[0x600..0x700].iter_mut().enumerate() {
            *byte = u8::try_from(i * 7 % 253).unwrap();
        }
        b
    }

    /// An analysed image at preferred base `0x1_4000_0000`: [`image`] with
    /// entry `0x1010`, checksum `0x1111` and the code given.
    ///
    /// # Arguments
    ///
    /// * `pe` - Read its relocations, as a loaded PE's are; a raw image
    ///   has none.
    /// * `init` - Map `.init` executable, a second section of code.
    /// * `code` - The bytes of `.text`.
    fn program(pe: bool, init: bool, code: &[u8]) -> Program {
        use crate::program::{Arch, BinaryFormat, Section};
        let base = 0x1_4000_0000;
        let len = code.len() as u64;
        let mut p = Program::raw(
            image(0x1010, 0x1111, code),
            Arch::X86_64,
            base,
            None,
            vec![
                Section::mapped(".text", base + 0x1000, 0x400, len, false, true),
                Section::mapped(".init", base + 0x2000, 0x600, 0x100, false, init),
                Section::mapped(".reloc", base + 0x3000, 0x700, 0x0c, false, false),
            ],
        );
        if pe {
            p.format = BinaryFormat::Pe;
        }
        p.path = std::path::PathBuf::from("C:/w/title.exe");
        p
    }

    /// The analysed title: [`program`] with both sections of code and
    /// [`CODE`].
    fn title(pe: bool) -> Program {
        program(pe, true, &CODE)
    }

    /// Builds a host process holding a prepared copy of the title at each
    /// offset given.
    ///
    /// The host is `host.exe` at `0x10_0000`, `0x4000` bytes with other
    /// headers and no code. Each copy has its entry point and checksum
    /// cleared and its fixed-up word rebased, and is listed as
    /// `title_copy.dll` when `listed`.
    fn host(at: &[usize], listed: bool) -> Fake {
        let mut copy = image(0, 0, &CODE);
        copy[0x420..0x428].copy_from_slice(&0x10_5000u64.to_le_bytes());
        let end = at.iter().max().map_or(0, |m| m + 0x4000);
        let mut data = vec![0u8; end.max(0xc000)];
        data[..0x200].copy_from_slice(&headers(0x8664, 0x20b, 0x9999, 0x4000));
        let module = |name: &str, base| Module {
            name: name.to_owned(),
            path: String::new(),
            base,
            size: 0x4000,
        };
        let mut modules = vec![module("host.exe", 0x10_0000)];
        for &off in at {
            data[off..off + 0x400].copy_from_slice(&copy[..0x400]);
            data[off + 0x1000..off + 0x1200].copy_from_slice(&copy[0x400..0x600]);
            data[off + 0x2000..off + 0x2100].copy_from_slice(&copy[0x600..0x700]);
            data[off + 0x3000..off + 0x300c].copy_from_slice(&copy[0x700..0x70c]);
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

    /// The stamp fields a prepared copy in [`host`] differs in.
    const PREPARED: &str = "checksum 0x0, the file's 0x1111, entry RVA 0x0, the file's 0x1010";

    /// Why the name found no image in [`host`].
    const BY_NAME: &str = "no module of the process is named title.exe";

    /// A prepared copy, renamed and its entry point cleared, maps by its code
    /// or at a stated base.
    ///
    /// The code compare skips the rebased word, and the stated base says
    /// what header fields differ. A stated base whose sections and code are
    /// another image's is refused, and so is the copy when the relocations
    /// are not known to skip.
    #[test]
    fn a_prepared_copy_maps_by_its_code_or_a_stated_base() {
        let mem = host(&[0x4000], true);
        let (r, why) = Rebase::of(&title(true), &mem, None).unwrap();
        assert_eq!(
            (r.live_base, r.how),
            (0x10_4000, Match::Code(Evidence::Fields))
        );
        assert_eq!(r.to_live(0x1_4000_1010), Some(0x10_5010));
        assert_eq!(
            why,
            format!(
                "found as module title_copy.dll, code found in the process: its first page of code is the file's, its link timestamp and section RVAs and sizes are the file's, other header fields are not ({PREPARED}), the one of 2 candidates holding it; by name, {BY_NAME}"
            )
        );
        let mut named = host(&[0x4000], true);
        named.modules[1].name = "title.exe".to_owned();
        let (_, why) = Rebase::of(&title(true), &named, None).unwrap();
        assert_eq!(
            why,
            format!(
                "found as module title.exe, code found in the process: its first page of code is the file's, its link timestamp and section RVAs and sizes are the file's, other header fields are not ({PREPARED}), the one of 2 candidates holding it; by name, title.exe at 0x104000 has other headers ({PREPARED})"
            )
        );
        let (r, why) = Rebase::of(&title(true), &mem, Some(0x10_4000)).unwrap();
        assert_eq!(
            (r.live_base, r.how),
            (0x10_4000, Match::Stated(Evidence::Fields))
        );
        assert_eq!(
            why,
            format!(
                "the base stated at attach: its link timestamp and section RVAs and sizes are the file's, other header fields are not; no code was compared ({PREPARED})"
            )
        );
        assert_eq!(
            Rebase::of(&title(true), &mem, Some(0x10_0000)).unwrap_err(),
            "the image at 0x100000 is not the file: timestamp 0x9999, the file's 0x1234, checksum 0x0, the file's 0x1111, entry RVA 0x0, the file's 0x1010, and it has 0 sections, the file 3"
        );
        assert_eq!(
            Rebase::of(&title(false), &mem, None).unwrap_err(),
            format!(
                "{BY_NAME}; no module or executable region holds the file's first page of code (2 candidates compared)"
            )
        );
        let top = Rebase {
            live_base: u64::MAX - 0xfff,
            ..r
        };
        assert_eq!(top.to_live(0x1_4000_2000), None, "past the top");
        assert_eq!(top.to_static(u64::MAX - 1), Some(0x1_4000_0ffe));
    }

    /// A stated base says what it rests on.
    ///
    /// Headers that match map as a stamp; another link timestamp, a
    /// tampered section table or no headers at all each say so; headers
    /// gone with code that differs are refused.
    #[test]
    fn a_stated_base_says_what_it_rests_on() {
        let at = |mem: &Fake| Rebase::of(&title(true), mem, Some(0x10_4000));
        let mut same = host(&[0x4000], true);
        same.data[0x4000..0x4400].copy_from_slice(&image(0x1010, 0x1111, &CODE)[..0x400]);
        let (r, why) = at(&same).unwrap();
        assert_eq!(
            (r.how, why.as_str()),
            (Match::Stamp, "its headers match the file")
        );
        let mut relinked = host(&[0x4000], true);
        relinked.data[0x4088] ^= 0xff;
        let (r, why) = at(&relinked).unwrap();
        assert_eq!(r.how, Match::Stated(Evidence::Timestamp));
        assert_eq!(
            why,
            format!(
                "the base stated at attach: its section RVAs and sizes are the file's, its link timestamp is not; no code was compared (timestamp 0x12cb, the file's 0x1234, {PREPARED})"
            )
        );
        let mut tampered = host(&[0x4000], true);
        tampered.data[0x4086] = 0;
        let (r, why) = at(&tampered).unwrap();
        assert_eq!(r.how, Match::Stated(Evidence::Table { pages: 2 }));
        assert_eq!(
            why,
            "the base stated at attach: its section RVAs and sizes are not the file's, the 2 pages of code compared are (it has 0 sections, the file 3)"
        );
        let mut unread = host(&[0x4000], true);
        unread.data[0x4086..0x4088].copy_from_slice(&1700u16.to_le_bytes());
        let (r, why) = at(&unread).unwrap();
        assert_eq!(r.how, Match::Stated(Evidence::Unread { pages: 2 }));
        assert_eq!(
            why,
            "the base stated at attach: its section table was not read, the 2 pages of code compared are the file's (its section table runs past the 0x10000 bytes of headers read)"
        );
        let mut gone = host(&[0x4000], true);
        gone.data[0x4000..0x4400].fill(0);
        let (r, why) = at(&gone).unwrap();
        assert_eq!(r.how, Match::Stated(Evidence::NoHeaders { pages: 2 }));
        assert_eq!(
            why,
            "the base stated at attach: it has no PE headers, the 2 pages of code compared are the file's"
        );
        gone.data[0x6010] ^= 0xff;
        assert_eq!(
            at(&gone).unwrap_err(),
            "0x104000 has no PE headers, and its code at RVA 0x2000 is not the file's"
        );
    }

    /// The search refuses a copy its headers deny, and maps one without
    /// headers, or with another section table, only when every page is the
    /// file's.
    ///
    /// Refused: other code, another link timestamp with or without another
    /// section table, another section table with a page that differs, or no
    /// headers with a page that differs or only one page to compare.
    #[test]
    fn the_code_search_refuses_what_the_headers_deny() {
        let refused = |mem: &Fake, p: &Program| Rebase::of(p, mem, None).unwrap_err();
        let not_the_file = "the images holding the file's first page of code are not the file by their headers or code";
        let mut other = host(&[0x4000], true);
        other.data[0x5100] ^= 0xff;
        assert_eq!(
            refused(&other, &title(true)),
            format!(
                "{BY_NAME}; no module or executable region holds the file's first page of code (2 candidates compared)"
            )
        );
        let mut relinked = host(&[0x4000], true);
        relinked.data[0x4088] ^= 0xff;
        assert_eq!(
            refused(&relinked, &title(true)),
            format!(
                "{BY_NAME}; {not_the_file}: 0x104000 (timestamp 0x12cb, the file's 0x1234, {PREPARED})"
            )
        );
        let mut tampered = host(&[0x4000], true);
        tampered.data[0x4086] = 0;
        let (r, why) = Rebase::of(&title(true), &tampered, None).unwrap();
        assert_eq!(r.how, Match::Code(Evidence::Table { pages: 2 }));
        assert_eq!(
            why,
            format!(
                "found as module title_copy.dll, code found in the process: its section RVAs and sizes are not the file's, the 2 pages of code compared are (it has 0 sections, the file 3), the one of 2 candidates holding it; by name, {BY_NAME}"
            )
        );
        tampered.data[0x6010] ^= 0xff;
        assert_eq!(
            refused(&tampered, &title(true)),
            format!(
                "{BY_NAME}; {not_the_file}: 0x104000 (it has 0 sections, the file 3, and its code at RVA 0x2000 is not the file's)"
            )
        );
        let mut rebuilt = host(&[0x4000], true);
        rebuilt.data[0x4088] ^= 0xff;
        rebuilt.data[0x4086] = 0;
        assert_eq!(
            refused(&rebuilt, &title(true)),
            format!(
                "{BY_NAME}; {not_the_file}: 0x104000 (timestamp 0x12cb, the file's 0x1234, {PREPARED}, and it has 0 sections, the file 3)"
            )
        );
        let mut gone = host(&[0x4000], true);
        gone.data[0x4000..0x4400].fill(0);
        let (r, why) = Rebase::of(&title(true), &gone, None).unwrap();
        assert_eq!(
            (r.live_base, r.how),
            (0x10_4000, Match::Code(Evidence::NoHeaders { pages: 2 }))
        );
        assert_eq!(
            why,
            format!(
                "found as module title_copy.dll, code found in the process: it has no PE headers, the 2 pages of code compared are the file's, the one of 2 candidates holding it; by name, {BY_NAME}"
            )
        );
        assert_eq!(
            refused(&gone, &program(true, false, &CODE)),
            format!(
                "{BY_NAME}; {not_the_file}: 0x104000 (no PE headers, and the file has only one page of code to compare)"
            )
        );
        gone.data[0x6010] ^= 0xff;
        assert_eq!(
            refused(&gone, &title(true)),
            format!(
                "{BY_NAME}; {not_the_file}: 0x104000 (no PE headers, and its code at RVA 0x2000 is not the file's)"
            )
        );
    }

    /// A page compares only when it leaves at least `CODE_MIN` bytes no
    /// relocation rewrites, and not all of them one byte.
    #[test]
    fn a_page_needs_enough_varied_unrelocated_bytes() {
        let first =
            |pe: bool, code: &[u8]| Code::of(&program(pe, false, code)).map(|c| c.first.rva);
        assert_eq!(first(false, &CODE[..0x100]), Some(0x1000));
        assert_eq!(first(false, &CODE[..0xff]), None, "below CODE_MIN");
        assert_eq!(first(false, &CODE[..0x104]), Some(0x1000));
        assert_eq!(
            first(true, &CODE[..0x104]),
            None,
            "the relocated word does not count"
        );
        let mut flat = [0xccu8; 0x200];
        assert_eq!(first(false, &flat), None, "one byte");
        flat[0x20..0x28].fill(0x90);
        assert_eq!(first(false, &flat), Some(0x1000));
        assert_eq!(first(true, &flat), None, "only relocated bytes vary");
    }

    /// An image no module lists is found by its executable region.
    ///
    /// A region inside a listed module adds no candidate, two copies are
    /// refused as ambiguous, and a search past its cap of candidates says
    /// it stopped.
    #[test]
    fn the_code_search_finds_one_unlisted_image_and_says_when_it_stopped() {
        let code = |base| Region {
            base,
            size: 0x1000,
            writable: false,
            executable: true,
            image: true,
        };
        let found = |what: &str, of: &str| {
            format!(
                "found as {what}, code found in the process: its first page of code is the file's, its link timestamp and section RVAs and sizes are the file's, other header fields are not ({PREPARED}), the one of {of}; by name, {BY_NAME}"
            )
        };
        let mut mem = host(&[0x4000], false);
        mem.exec = vec![code(0x10_5000)];
        let (r, why) = Rebase::of(&title(true), &mem, None).unwrap();
        assert_eq!(
            (r.live_base, r.how),
            (0x10_4000, Match::Code(Evidence::Fields))
        );
        assert_eq!(why, found("an unlisted image", "3 candidates holding it"));
        mem.data[0x4000..0x4400].copy_from_slice(&image(0x1010, 0x1111, &CODE)[..0x400]);
        let (r, why) = Rebase::of(&title(true), &mem, None).unwrap();
        assert_eq!(r.how, Match::Code(Evidence::Headers));
        assert_eq!(
            why,
            format!(
                "found as an unlisted image, code found in the process: its first page of code is the file's, its stamp (machine, bitness, link timestamp, image size, checksum, entry point) and section RVAs and sizes are the file's, the one of 3 candidates holding it; by name, {BY_NAME}"
            )
        );
        let mut listed = host(&[0x4000], true);
        listed.exec = vec![code(0x10_5000)];
        let (_, why) = Rebase::of(&title(true), &listed, None).unwrap();
        assert_eq!(
            why,
            found("module title_copy.dll", "2 candidates holding it")
        );
        let two = host(&[0x4000, 0x8000], true);
        assert_eq!(
            Rebase::of(&title(true), &two, None).unwrap_err(),
            format!(
                "{BY_NAME}; 2 candidates hold the file's code (at 0x104000, 0x108000); pass image=<base> to say which"
            )
        );
        let mut many = host(&[0x4000], true);
        many.exec = (0..600u64)
            .map(|i| code(0x100_0000 + i * 0x1_0000))
            .collect();
        let (r, why) = Rebase::of(&title(true), &many, None).unwrap();
        assert_eq!(r.live_base, 0x10_4000);
        assert_eq!(
            why,
            found(
                "module title_copy.dll",
                "the first 512 candidates holding it; the search stopped at its cap of 512 of up to 1202 candidates, so another image may hold the code too"
            )
        );
    }

    /// A search says how many other images hold the first page when it
    /// maps one, and lists at most four it refused.
    #[test]
    fn the_code_search_counts_and_caps_what_it_refuses() {
        let relinked = "(timestamp 0x12cb, the file's 0x1234, checksum 0x0, the file's 0x1111, entry RVA 0x0, the file's 0x1010)";
        let mut beside = host(&[0x4000, 0x8000], true);
        beside.data[0x8088] ^= 0xff;
        let (r, why) = Rebase::of(&title(true), &beside, None).unwrap();
        assert_eq!(r.live_base, 0x10_4000);
        assert_eq!(
            why,
            format!(
                "found as module title_copy.dll, code found in the process: its first page of code is the file's, its link timestamp and section RVAs and sizes are the file's, other header fields are not ({PREPARED}), the one of 3 candidates holding it; 1 other(s) holding its first page are not the file by their headers or code; by name, {BY_NAME}"
            )
        );
        let offsets = [0x4000, 0x8000, 0xc000, 0x1_0000, 0x1_4000];
        let mut five = host(&offsets, true);
        for off in offsets {
            five.data[off + 0x88] ^= 0xff;
        }
        assert_eq!(
            Rebase::of(&title(true), &five, None).unwrap_err(),
            format!(
                "{BY_NAME}; the images holding the file's first page of code are not the file by their headers or code (showing 4 of 5): 0x104000 {relinked}, 0x108000 {relinked}, 0x10c000 {relinked}, 0x110000 {relinked}"
            )
        );
    }

    /// PE32+ headers at `e_lfanew` stating `count` sections, the `i`th
    /// `0x10` bytes at RVA `0x1000 * (i + 1)`.
    fn many(lfanew: usize, count: u16) -> Vec<u8> {
        let table = lfanew + 24 + 0xf0;
        let mut b = vec![0u8; (table + usize::from(count) * 40).max(0x1000)];
        let mut put = |at: usize, v: &[u8]| b[at..at + v.len()].copy_from_slice(v);
        put(0, b"MZ");
        put(0x3c, &u32::try_from(lfanew).unwrap().to_le_bytes());
        put(lfanew, b"PE\0\0");
        put(lfanew + 4, &0x8664u16.to_le_bytes());
        put(lfanew + 6, &count.to_le_bytes());
        put(lfanew + 8, &0x1234u32.to_le_bytes());
        put(lfanew + 20, &0xf0u16.to_le_bytes());
        put(lfanew + 24, &0x20bu16.to_le_bytes());
        put(lfanew + 24 + 56, &0x4000u32.to_le_bytes());
        for i in 0..usize::from(count) {
            let row = table + i * 40;
            put(row + 8, &0x10u32.to_le_bytes());
            put(
                row + 12,
                &u32::try_from(0x1000 * (i + 1)).unwrap().to_le_bytes(),
            );
        }
        b
    }

    /// Maps `file`, an image of headers alone named `title.exe`, at the
    /// stated base `0x10_0000` of a process holding `process` there.
    ///
    /// # Errors
    ///
    /// As [`Rebase::of`] refuses.
    fn stated_headers(file: Vec<u8>, process: Vec<u8>) -> Result<(Rebase, String), String> {
        let mut program = Program::raw(
            file,
            crate::program::Arch::X86_64,
            0x1_4000_0000,
            None,
            Vec::new(),
        );
        program.path = std::path::PathBuf::from("C:/w/title.exe");
        let mem = Fake {
            base: 0x10_0000,
            data: process,
            modules: Vec::new(),
            exec: Vec::new(),
        };
        Rebase::of(&program, &mem, Some(0x10_0000))
    }

    /// A stated base whose headers state more sections than the 96 an old
    /// loader allowed, all of them the file's, maps as a stamp.
    #[test]
    fn a_table_of_a_hundred_sections_maps() {
        let headers = many(0x80, 100);
        let (r, why) = stated_headers(headers.clone(), headers).unwrap();
        assert_eq!(
            (r.how, why.as_str()),
            (Match::Stamp, "its headers match the file")
        );
    }

    /// The code compare takes at most `PAGES_MAX` pages, however many
    /// executable sections the file has.
    #[test]
    fn the_pages_compared_are_capped() {
        use crate::program::{Arch, Section};
        let bytes: Vec<u8> = (0..20 * 0x100)
            .map(|i| u8::try_from(i % 251).unwrap())
            .collect();
        let sections = (0..20u64)
            .map(|i| Section::mapped(".text", 0x1000 * (i + 1), i * 0x100, 0x100, false, true))
            .collect();
        let program = Program::raw(bytes, Arch::X86_64, 0, None, sections);
        let code = Code::of(&program).unwrap();
        assert_eq!((code.first.rva, code.rest.len()), (0x1000, 15));
    }

    /// A section table past the first page of headers is read whole, so 90
    /// sections after `e_lfanew = 0x200` match as a stamp.
    #[test]
    fn a_table_past_the_first_page_is_read_whole() {
        let headers = many(0x200, 90);
        assert!(headers.len() > 0x1000);
        let (r, _) = stated_headers(headers.clone(), headers).unwrap();
        assert_eq!(r.how, Match::Stamp);
    }

    /// A section table whose second page does not read is cut short, and
    /// says so.
    #[test]
    fn a_table_that_does_not_read_whole_is_cut_short() {
        let headers = many(0x200, 90);
        assert_eq!(
            stated_headers(headers.clone(), headers[..0x1000].to_vec()).unwrap_err(),
            "the image at 0x100000 is not the file: its section table is cut short after 83 of 90 rows, and the file has no page of code to compare"
        );
    }

    /// A section table past `HEADERS_MAX` bytes of headers is not read.
    #[test]
    fn a_table_past_the_header_limit_is_refused() {
        let headers = many(0x80, 1700);
        assert_eq!(
            stated_headers(headers.clone(), headers).unwrap_err(),
            "the image at 0x100000 is not the file: its section table runs past the 0x10000 bytes of headers read, and the file has no page of code to compare"
        );
    }

    /// A first section of code longer than a page is compared by its last
    /// page too.
    #[test]
    fn a_long_first_section_adds_its_last_page() {
        use crate::program::{Arch, Section};
        let bytes: Vec<u8> = (0..0x1100)
            .map(|i| u8::try_from(i % 251).unwrap())
            .collect();
        let text = Section::mapped(".text", 0x1000, 0, 0x1100, false, true);
        let program = Program::raw(bytes, Arch::X86_64, 0, None, vec![text]);
        let code = Code::of(&program).unwrap();
        let pages: Vec<(u64, usize)> = std::iter::once(&code.first)
            .chain(&code.rest)
            .map(|p| (p.rva, p.bytes.len()))
            .collect();
        assert_eq!(pages, vec![(0x1000, 0x1000), (0x2000, 0x100)]);
    }
}
