//! Addresses as an agent types them: hex, decimal or a name, resolved to
//! a virtual address or a function entry, with the nearest names offered
//! when nothing matches.

use super::*;

/// Parses an address as typed by an agent.
///
/// Bare digits are decimal: `140001064` is `0x8583f28`, and hex takes its
/// `0x`. Text with a hex letter and no `0x` (`14000106a`) can only be hex,
/// so it reads as hex. A name that spells a number (`cafe`, `1234`) is
/// [`resolve`]'s to find before this reading applies.
///
/// # Arguments
///
/// * `s` - `0x`-prefixed hex, plain decimal, or bare hex; surrounding whitespace is ignored.
///
/// # Returns
///
/// The address, or `None` when `s` is not a number in any of those forms.
pub fn parse_addr(s: &str) -> Option<u64> {
    let t = s.trim();
    if let Some(h) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
        return u64::from_str_radix(h, 16).ok();
    }
    t.parse::<u64>()
        .ok()
        .or_else(|| u64::from_str_radix(t, 16).ok())
}

/// Tells whether address text carries a `0x` prefix, the one spelling that
/// is an address whatever names exist.
///
/// # Arguments
///
/// * `s` - The text as typed; surrounding whitespace is ignored.
#[must_use]
pub fn hex_prefixed(s: &str) -> bool {
    let t = s.trim();
    t.starts_with("0x") || t.starts_with("0X")
}

/// Parses a file offset as typed by an agent: `off:` or `off=`, in any
/// case, before a number.
///
/// Bytes no section maps (an overlay, the headers, a file with no
/// sections) have no virtual address, so a read names them by where they
/// sit in the file. `off=` is how `strings` and `search` print such a
/// place, so a row can be read back as it was printed.
///
/// # Arguments
///
/// * `s` - The text; the number after the prefix takes any form
///   [`parse_addr`] accepts.
///
/// # Returns
///
/// The offset, or `None` when `s` is not an offset in that form.
pub fn parse_off(s: &str) -> Option<u64> {
    parse_addr(after_prefix(s.trim(), "off")?)
}

/// Returns the text after a prefix word and `:` or `=`, the word in any
/// case (`rva:`, `RVA=`, `off:`).
///
/// # Arguments
///
/// * `text` - The text as typed.
/// * `word` - The prefix word, lowercase ASCII.
///
/// # Returns
///
/// `None` when the text does not start with the prefix.
pub(crate) fn after_prefix<'t>(text: &'t str, word: &str) -> Option<&'t str> {
    text.get(..word.len())
        .filter(|head| head.eq_ignore_ascii_case(word))?;
    text.get(word.len()..)?.strip_prefix([':', '='])
}

/// Returns the virtual address of a relative address inside the loaded
/// image.
///
/// The image ends where its last section that maps any byte ends: an
/// empty section (a `.tbss` past the rest) does not extend it.
///
/// # Arguments
///
/// * `program` - Supplies the image base and the sections.
/// * `rva` - The address relative to the image base.
///
/// # Errors
///
/// When the address is at or past the image's end, naming the image's
/// range.
pub fn rva_va(program: &Program, rva: u64) -> Result<u64, String> {
    let base = program.image_base;
    let size = program
        .sections
        .iter()
        .map(crate::program::Section::span)
        .filter(|span| !span.is_empty())
        .map(|span| span.end)
        .fold(base, u64::max)
        .saturating_sub(base);
    (rva < size)
        .then(|| base.checked_add(rva))
        .flatten()
        .ok_or_else(|| {
            format!(
                "rva {rva:#x} is past the image, which spans rva 0x0..{size:#x} ({base:#x}..{:#x})",
                base.saturating_add(size)
            )
        })
}

/// Returns the virtual address of a place written relative to the image
/// or the file: `rva:<n>`, `off:<n>`, or `<module>+<n>` where the module
/// is the loaded file's name.
///
/// Every number reads as [`parse_addr`] reads it: hex with `0x` or a hex
/// letter, decimal otherwise, so `game.dll+0x1040` and `MyApp + 4160`
/// are one offset. A prefix takes `:` or `=` and any case. The module
/// matches the file's name with any number of its extensions stripped, in
/// any case; a module that is not the loaded file is not this form
/// ([`image_miss`] says so).
///
/// # Arguments
///
/// * `program` - Supplies the image base, the sections and the file's name.
/// * `text` - The place as typed.
///
/// # Returns
///
/// `None` when the text is in none of the forms; else the address, or
/// why it is none: an offset past the image ([`rva_va`]) or a file offset
/// no section maps.
#[must_use]
pub fn relative_va(program: &Program, text: &str) -> Option<Result<u64, String>> {
    let t = text.trim();
    if let Some(off) = parse_off(t) {
        return Some(
            program
                .offset_to_va(off)
                .ok_or_else(|| format!("file offset {off:#x} is in no mapped section")),
        );
    }
    if let Some(rva) = after_prefix(t, "rva").and_then(parse_addr) {
        return Some(rva_va(program, rva));
    }
    let (module, off) = module_offset(t)?;
    let rva = parse_addr(off)?;
    names_file(program, module).then(|| rva_va(program, rva))
}

/// Returns what a miss adds when its text is written in a relative form
/// that names no place: a prefix with no number, an offset past 64 bits,
/// or a head that is not the loaded file's name.
///
/// # Arguments
///
/// * `program` - Supplies the file's name.
/// * `text` - The text that matched nothing.
///
/// # Returns
///
/// The clause, starting `; `, or nothing.
#[must_use]
pub fn image_miss(program: &Program, text: &str) -> String {
    let t = text.trim();
    if let Some(word) = ["rva", "off"]
        .into_iter()
        .find(|word| after_prefix(t, word).is_some())
    {
        return format!("; {word}: takes a number, 0x-hex or decimal");
    }
    let Some((head, off)) = module_offset(t) else {
        return String::new();
    };
    let digits = off
        .strip_prefix("0x")
        .or_else(|| off.strip_prefix("0X"))
        .unwrap_or(off);
    let number = !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_hexdigit());
    match (number, parse_addr(off)) {
        (true, None) => format!("; the offset {off} does not fit 64 bits"),
        (true, Some(_)) if !head.is_empty() && !names_file(program, head) => format!(
            "; if {head} names a module, it is not the loaded file ({}): load it to read its addresses",
            file_name(program)
        ),
        (true, Some(_)) | (false, _) => String::new(),
    }
}

/// Splits `<module>+<n>` at its last `+` into the module and the
/// offset's text, each trimmed.
///
/// # Arguments
///
/// * `t` - The trimmed text.
///
/// # Returns
///
/// `None` when the text holds no `+`.
fn module_offset(t: &str) -> Option<(&str, &str)> {
    let (module, off) = t.rsplit_once('+')?;
    Some((module.trim(), off.trim()))
}

/// Returns the loaded file's name, empty when it has none.
///
/// # Arguments
///
/// * `program` - Supplies the path.
fn file_name(program: &Program) -> String {
    program
        .path
        .file_name()
        .map_or_else(String::new, |n| n.to_string_lossy().into_owned())
}

/// Tells whether a module name is the loaded file's with any number of
/// its trailing extensions stripped (`libfoo.so.1`, `libfoo.so` or
/// `libfoo`), in any case.
///
/// # Arguments
///
/// * `program` - Supplies the path.
/// * `module` - The name as typed.
fn names_file(program: &Program, module: &str) -> bool {
    let file = file_name(program);
    std::iter::successors(Some(file.as_str()), |name| {
        name.rsplit_once('.').map(|(stem, _)| stem)
    })
    .any(|name| !name.is_empty() && name.eq_ignore_ascii_case(module))
}

/// Returns the entry of the discovered function containing an address.
///
/// An import's slot holds a pointer to code in another module, so asking
/// for the function there (`decompile GetLastError` where no thunk wraps
/// it) is answered with what the slot is, not as a function not found.
/// The start of a .NET method's IL body is refused the same way: it is not
/// x86 code, and a function a sweep made of its bytes would be noise.
///
/// # Arguments
///
/// * `program` - Supplies the symbol table.
/// * `analysis` - Supplies the functions.
/// * `va` - The address.
///
/// # Returns
///
/// The function's entry.
///
/// # Errors
///
/// Says the address is an import's slot or an IL body, or that no
/// discovered function contains it ([`no_function_at`]).
pub fn function_entry(program: &Program, analysis: &Analysis, va: u64) -> Result<u64, String> {
    if let Some(m) = program
        .clr()
        .and_then(|c| c.method_at(program.image_base, va))
        .filter(|m| m.body == crate::clr::Body::Il)
    {
        return Err(format!(
            "{va:#x} is the IL body of .NET method {:#010x} {}: borer does not decompile IL; disassemble_function, function, function_strings and xrefs on it read its CIL; borer://clr lists the methods",
            m.token, m.name
        ));
    }
    if let Some(f) = analysis.function_at(va) {
        return Ok(f.entry);
    }
    match program
        .symbols
        .iter()
        .find(|s| s.kind == SymbolKind::Import && s.addr == va && va != 0)
    {
        Some(s) => Err(format!(
            "{va:#x} is the import slot of {}: its code is in another module, so no function here; xrefs {va:#x} lists its callers",
            s.name
        )),
        None => Err(no_function_at(program, analysis, va)),
    }
}

/// Says that no discovered function contains `va`, and what to try.
///
/// An address in a section the file holds no bytes for names that
/// section and why it holds none there. One no section declares names the
/// image's span, says whether it lies between sections or outside them
/// and, when the image base plus it is mapped, that address, since an RVA
/// passed for a virtual address is the usual slip; one inside names the
/// nearest function before it.
///
/// # Arguments
///
/// * `program` - Supplies the sections and the image base.
/// * `analysis` - Supplies the functions.
/// * `va` - The address no function contains.
///
/// # Returns
///
/// The sentence a tool answers with.
#[must_use]
pub fn no_function_at(program: &Program, analysis: &Analysis, va: u64) -> String {
    let span = program
        .sections
        .iter()
        .map(|s| (s.span().start, s.span().end))
        .reduce(|(lo, hi), (a, b)| (lo.min(a), hi.max(b)));
    match span {
        Some((lo, hi)) if program.section_at(va).is_none() => {
            if let Some(why) = program.unbacked_at(va) {
                return format!("no discovered function contains {va:#x}: it is {why}");
            }
            let rva = program
                .image_base
                .checked_add(va)
                .filter(|&at| at != va && program.declared_at(at).is_some())
                .map_or_else(String::new, |at| {
                    format!("; as an RVA it is {at:#x}, which is mapped")
                });
            let place = if (lo..hi).contains(&va) {
                "in no section, between the image's sections"
            } else {
                "outside the image"
            };
            format!(
                "no discovered function contains {va:#x}: it is {place} ({lo:#x}..{hi:#x}){rva}"
            )
        }
        Some(_) | None => {
            let before = analysis
                .functions
                .iter()
                .take_while(|f| f.entry <= va)
                .last()
                .map_or_else(String::new, |f| {
                    format!(
                        "; the nearest function before it is {} at {:#x}",
                        f.name
                            .as_deref()
                            .map_or_else(|| format!("sub_{:x}", f.entry), str::to_owned),
                        f.entry
                    )
                });
            format!("no discovered function contains {va:#x}{before}")
        }
    }
}

/// Resolves an address or a name to a virtual address.
///
/// Names match case-insensitively against overlay names, discovered function
/// names, `sub_<hex>`, and symbols (imports and exports, with or without
/// their `dll!` prefix, mangled or demangled). The names the decompiler
/// writes for a class's singleton global (`Class::instance`) and its vtable
/// (`Class::vftable`) resolve too, so a live read can start from either. An
/// import named by both its IAT slot and a thunk function resolves to the
/// function, the thing tools decompile, graph and cross-reference.
///
/// `0x`-prefixed text is always an address. Any other text is looked up as
/// a name first and read as a number ([`parse_addr`]) only when no name
/// matches: a function named `add`, `cafe` or `1234` was unreachable by
/// name while the number reading came first. Text no name matches that is
/// written relative to the image or the file, `rva:<n>`, `off:<n>` or
/// `<module>+<n>`, is read through the image base ([`relative_va`]).
///
/// # Arguments
///
/// * `program` - Supplies the symbol table.
/// * `analysis` - Supplies function names and entries.
/// * `overlay` - Supplies user names.
/// * `text` - An address in any form [`parse_addr`] or [`relative_va`]
///   accepts, or a name.
///
/// # Returns
///
/// The unique address the text denotes.
///
/// # Errors
///
/// Returns a message when nothing matches (with the tools to try next),
/// when several addresses match (listing up to six candidates), or when
/// a relative place lies past the image or in no section. A miss written as an
/// `rva:` or as another module's offset says so ([`image_miss`]).
pub fn resolve(
    program: &Program,
    analysis: &Analysis,
    overlay: &Overlay,
    text: &str,
) -> Result<u64, String> {
    resolve_noting(program, analysis, overlay, text, String::new)
}

/// Resolves an address or a name as [`resolve`] does, and a name nothing
/// matches is answered with the names nearest it ([`nearest_names`]).
///
/// For an agent's argument, where the right name one edit away saves a
/// listing; [`resolve`] stays without the search for callers that try
/// many names and use only the hits.
///
/// # Arguments
///
/// * `program` - Supplies the symbol table.
/// * `analysis` - Supplies function names and entries.
/// * `overlay` - Supplies user names.
/// * `text` - An address in any form [`parse_addr`] accepts, or a name.
///
/// # Returns
///
/// The unique address the text denotes.
///
/// # Errors
///
/// As [`resolve`], a miss naming up to [`NEAREST_NAMES`] names.
pub fn resolve_suggesting(
    program: &Program,
    analysis: &Analysis,
    overlay: &Overlay,
    text: &str,
) -> Result<u64, String> {
    resolve_noting(program, analysis, overlay, text, || {
        let near = nearest_names(program, analysis, overlay, text);
        if near.is_empty() {
            String::new()
        } else {
            format!("; nearest: {}", near.join(", "))
        }
    })
}

/// What a name nothing matches ends with: the tools that list the names,
/// in the MCP tools' syntax. A caller speaking another syntax (the CLI)
/// replaces it with its own.
pub const LIST_HINT: &str = "; try functions(filter=...) or symbols(filter=...)";

/// Most names a miss suggests ([`resolve_suggesting`]).
pub const NEAREST_NAMES: usize = 3;

/// Returns the names nearest one that names nothing.
///
/// The candidates are the overlay's names, and the functions' and mapped
/// symbols' names without their `dll!` prefix, as [`resolve`] matches
/// them, ranked by [`crate::text::nearest`].
///
/// # Arguments
///
/// * `program` - Supplies the symbol table.
/// * `analysis` - Supplies function names.
/// * `overlay` - Supplies user names.
/// * `text` - The name that matched nothing.
///
/// # Returns
///
/// At most [`NEAREST_NAMES`] names, nearest first, each escaped to one line.
#[must_use]
pub fn nearest_names(
    program: &Program,
    analysis: &Analysis,
    overlay: &Overlay,
    text: &str,
) -> Vec<String> {
    let names = overlay
        .names
        .values()
        .map(String::as_str)
        .chain(
            analysis
                .functions
                .iter()
                .filter_map(|f| f.name.as_deref().map(bare_name)),
        )
        .chain(
            program
                .symbols
                .iter()
                .filter(|s| s.addr != 0)
                .map(|s| bare_name(&s.name)),
        );
    crate::text::nearest(text, names, NEAREST_NAMES)
        .into_iter()
        .map(crate::text::one_line)
        .collect()
}

/// What [`resolve`] finds a name by besides the overlay: a function, by its
/// entry, or a mapped symbol, by its place in [`Program::symbols`].
#[derive(Debug, Clone, Copy)]
enum Named {
    /// The function with this entry.
    Function(u64),
    /// The symbol at this index.
    Symbol(usize),
}

/// Returns every function and mapped symbol by each lowercased name
/// [`resolve`] matches it by, built once per analysis.
///
/// A function goes under its name and bare name, a symbol under its name,
/// bare name and demangled form. A lookup walked every function and
/// symbol, demangling each, per name: most of a millisecond on a DLL of a
/// few thousand functions, in every tool given a name.
///
/// # Arguments
///
/// * `program` - Supplies the symbol table.
/// * `analysis` - Supplies function names and entries, and holds the index.
fn name_index(program: &Program, analysis: &Analysis) -> Arc<FxHashMap<String, Vec<Named>>> {
    analysis.derived.get_or_build("name_index", (), || {
        let mut ix: FxHashMap<String, Vec<Named>> = FxHashMap::default();
        for f in &analysis.functions {
            if let Some(n) = &f.name {
                for key in [n.to_lowercase(), bare_name(n).to_lowercase()] {
                    ix.entry(key).or_default().push(Named::Function(f.entry));
                }
            }
        }
        for (i, s) in program
            .symbols
            .iter()
            .enumerate()
            .filter(|(_, s)| s.addr != 0)
        {
            let demangled = crate::search::demangled_or_raw(&s.name).to_lowercase();
            for key in [
                s.name.to_lowercase(),
                bare_name(&s.name).to_lowercase(),
                demangled,
            ] {
                ix.entry(key).or_default().push(Named::Symbol(i));
            }
        }
        ix
    })
}

/// Tells whether `name` lowercases to `lower`, a text already lowercased,
/// allocating only when either holds a character past ASCII.
///
/// # Arguments
///
/// * `name` - The name as stored.
/// * `lower` - The lowercased text it is matched against.
fn lower_eq(name: &str, lower: &str) -> bool {
    if name.is_ascii() && lower.is_ascii() {
        name.eq_ignore_ascii_case(lower)
    } else {
        name.to_lowercase() == lower
    }
}

/// [`resolve`], with `miss` saying more about a name nothing matches.
///
/// # Arguments
///
/// * `program` - Supplies the symbol table.
/// * `analysis` - Supplies function names and entries.
/// * `overlay` - Supplies user names.
/// * `text` - An address or a name.
/// * `miss` - Builds what a miss says after its first clause; called only
///   on a miss.
///
/// # Returns
///
/// The unique address the text denotes.
///
/// # Errors
///
/// As [`resolve`].
fn resolve_noting(
    program: &Program,
    analysis: &Analysis,
    overlay: &Overlay,
    text: &str,
    miss: impl FnOnce() -> String,
) -> Result<u64, String> {
    if hex_prefixed(text)
        && let Some(va) = parse_addr(text)
    {
        return Ok(va);
    }
    if let Some(va) = resolve_name(program, analysis, overlay, text)? {
        return Ok(va);
    }
    relative_va(program, text).unwrap_or_else(|| {
        parse_addr(text).ok_or_else(|| {
            format!(
                "{} is neither an address nor a known name{}{}{LIST_HINT}",
                crate::text::quoted(text),
                image_miss(program, text),
                miss()
            )
        })
    })
}

/// Returns the address a name denotes, the text read as nothing but a
/// name: `sub_<hex>`, an overlay name, a function, a symbol, or a class's
/// `::instance` or `::vftable`.
///
/// # Arguments
///
/// * `program` - Supplies the symbol table.
/// * `analysis` - Supplies function names and entries.
/// * `overlay` - Supplies user names.
/// * `text` - The name, matched case-insensitively.
///
/// # Returns
///
/// The address, or `None` when no name matches.
///
/// # Errors
///
/// When several addresses match, listing up to six.
pub fn resolve_name(
    program: &Program,
    analysis: &Analysis,
    overlay: &Overlay,
    text: &str,
) -> Result<Option<u64>, String> {
    let want = text.trim().to_lowercase();
    if let Some(hex) = want.strip_prefix("sub_")
        && let Ok(va) = u64::from_str_radix(hex, 16)
    {
        return Ok(Some(va));
    }
    let mut hits: Vec<(u64, String)> = Vec::new();
    for (va, n) in &overlay.names {
        if lower_eq(n, &want) {
            hits.push((*va, n.clone()));
        }
    }
    let index = name_index(program, analysis);
    let named = index.get(&want).map_or(&[][..], Vec::as_slice);
    let symbols = || {
        named.iter().filter_map(|n| match *n {
            Named::Symbol(i) => program.symbols.get(i),
            Named::Function(_) => None,
        })
    };
    hits.extend(named.iter().filter_map(|n| match *n {
        Named::Function(entry) => analysis.function(entry)?.name.clone().map(|n| (entry, n)),
        Named::Symbol(_) => None,
    }));
    if let Some(class) = want.strip_suffix("::instance") {
        for (addr, c) in &analysis.classes.global_hints {
            if c.to_lowercase() == class {
                hits.push((*addr, format!("{c}::instance")));
            }
        }
    }
    if let Some(class) = want.strip_suffix("::vftable") {
        for (va, c) in &analysis.classes.vtables {
            if c.to_lowercase() == class {
                hits.push((*va, format!("{c}::vftable")));
            }
        }
    }
    hits.extend(symbols().map(|s| (s.addr, format!("{} {}", s.kind.name(), s.name))));
    hits.sort();
    hits.dedup_by_key(|h| h.0);
    if hits.iter().any(|(va, _)| analysis.function(*va).is_some()) {
        hits.retain(|(va, _)| analysis.function(*va).is_some());
    }
    let own: BTreeSet<u64> = symbols()
        .filter(|s| s.kind != SymbolKind::Import)
        .filter(|s| s.name.to_lowercase() == want || bare_name(&s.name).to_lowercase() == want)
        .map(|s| s.addr)
        .collect();
    if hits.len() > 1 && hits.iter().any(|(va, _)| own.contains(va)) {
        hits.retain(|(va, _)| own.contains(va));
    }
    match hits.len() {
        0 => Ok(None),
        1 => Ok(Some(hits[0].0)),
        _ => Err(format!(
            "{} is ambiguous: {}",
            crate::text::quoted(text),
            hits.iter()
                .take(6)
                .map(|(va, n)| format!("{va:#x} ({n})"))
                .collect::<Vec<_>>()
                .join(", ")
        )),
    }
}
