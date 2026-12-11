//! Import prototypes a pack states.
//!
//! A platform's own libraries (a console's system DLLs, a vendor's
//! runtime) export functions no header the type library holds declares.
//! A pack's `[imports]` lines state them:
//!
//! ```text
//! [imports]
//! proto fake.dll!Foo int Foo(const BAR *b, uint32_t n)
//! ```
//!
//! A `proto` line is read by the prototype reader `set_type` uses
//! ([`Proto::parse`]) and applies to the import whose symbol is
//! `<module>!<name>`, the module in any case and the name exactly. It sets
//! what a call to the import passes, who pops, what it returns, the
//! `borer://calls` rows and the unit's `extern` line, as a prototype
//! stated at the import does ([`crate::analysis::decompile`]). Who pops
//! changes only when the line states a convention: `void Sleep(uint32_t
//! ms)` keeps the library's `__stdcall`, and a row no library knows
//! leaves it to the code after each call. Types inferred from a callee's
//! parameters, field names, the view's hover and the emulator's stubs
//! still read the built-in library by the import's bare name.
//!
//! Precedence, strongest first: a prototype the project states
//! (`set_type`) at the import's thunk or slot; a pack's row for the
//! import; the built-in tables (a mangled name's own prototype, the SDK
//! arity table, the type library). A row replaces the library's row
//! whole, its constant groups and GUID typing with it. Of two rows for
//! one import the first in pack load order stands and the later one is
//! refused, naming both lines.
//!
//! Imports of ELF and Mach-O files name no module, so no row applies to
//! them.
//!
//! A pack is text a user or a third party writes, so its lines are
//! bounded: a line longer than [`LINE_MAX`] bytes is refused before it is
//! read, at most [`ROWS_MAX`] rows are read across the packs, and each
//! refused line keeps its reason ([`Refusal`]), the first
//! [`REFUSED_KEPT`] of them listed.

use std::collections::BTreeMap;
use std::fmt;
use std::fmt::Write as _;

use super::protos::{CallConv, Proto};
use super::split_module;
use super::utypes::is_ident;
use crate::pack::{Entry, Packs};
use crate::program::{BinaryFormat, Program, SymbolKind};

/// Most rows of one kind read across the packs.
pub const ROWS_MAX: usize = 1 << 14;

/// Longest `[imports]` line read, in bytes.
pub const LINE_MAX: usize = 1024;

/// Most refused lines kept with their reasons; the rest are counted.
pub const REFUSED_KEPT: usize = 16;

/// An import as a pack row or the symbol table names it: its module,
/// ASCII-lowercased once, and its name.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct ImportKey {
    /// The module, lowercased: `kernel32.dll`.
    module: Box<str>,
    /// What the module exports it as.
    item: ImportItem,
}

/// What a module exports an import as.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum ImportItem {
    /// A name, a C identifier, in its own case.
    Name(Box<str>),
}

impl ImportKey {
    /// Builds a key from a module and what it exports.
    ///
    /// # Arguments
    ///
    /// * `module` - The module, in any case.
    /// * `item` - The name in it.
    ///
    /// # Errors
    ///
    /// [`Refusal::ModuleForm`] for a module [`split_module`] would not
    /// split at, [`Refusal::NameTooLong`] for a name longer than
    /// [`crate::text::OUTSIDE_MAX`], [`Refusal::NameForm`] for one that is
    /// no C identifier.
    pub fn new(module: &str, item: ImportItem) -> Result<Self, Refusal> {
        if module.is_empty() || module.contains("::") || module.contains(['!', '(', ' ', '<']) {
            return Err(Refusal::ModuleForm);
        }
        match &item {
            ImportItem::Name(n) if n.len() > crate::text::OUTSIDE_MAX => {
                return Err(Refusal::NameTooLong);
            }
            ImportItem::Name(n) if !is_ident(n) => return Err(Refusal::NameForm),
            ImportItem::Name(_) => {}
        }
        Ok(Self {
            module: module.to_ascii_lowercase().into(),
            item,
        })
    }

    /// Builds the key of an import symbol, `KERNEL32.dll!Sleep`.
    ///
    /// # Arguments
    ///
    /// * `raw` - The symbol's name.
    ///
    /// # Errors
    ///
    /// [`Refusal::NoModule`] for a name with no module, else as
    /// [`ImportKey::new`].
    pub fn of_symbol(raw: &str) -> Result<Self, Refusal> {
        let (module, name) = split_module(raw).ok_or(Refusal::NoModule)?;
        Self::new(module, ImportItem::Name(name.into()))
    }
}

/// Why an `[imports]` line was refused.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Refusal {
    /// The line is longer than [`LINE_MAX`] bytes.
    LineTooLong,
    /// [`ROWS_MAX`] rows of its kind were read before it.
    PastRowCap,
    /// The line names no `<module>!<name>` before its prototype.
    NoModule,
    /// The line names an import and no prototype after it.
    NoPrototype,
    /// The module is empty or holds a character a module name does not.
    ModuleForm,
    /// The name is no C identifier.
    NameForm,
    /// The name is longer than [`crate::text::OUTSIDE_MAX`] bytes.
    NameTooLong,
    /// The prototype reader refused the prototype.
    Prototype {
        /// The reader's message.
        why: String,
    },
    /// The prototype states a convention that passes in registers, which
    /// a stated prototype does not describe.
    Convention(CallConv),
    /// An earlier row names the same import.
    Duplicate {
        /// The earlier row's pack, by load order from 0, and its line.
        first: (usize, usize),
    },
}

impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::LineTooLong => write!(f, "longer than {LINE_MAX} bytes"),
            Self::PastRowCap => write!(f, "past the {ROWS_MAX} rows read"),
            Self::NoModule => f.write_str("no <module>!<name> before the prototype"),
            Self::NoPrototype => f.write_str("no prototype after the import"),
            Self::ModuleForm => f.write_str("the module is empty or not a module name"),
            Self::NameForm => f.write_str("the name is no C identifier"),
            Self::NameTooLong => write!(
                f,
                "the name is longer than {} bytes",
                crate::text::OUTSIDE_MAX
            ),
            Self::Prototype { why } => f.write_str(why),
            Self::Convention(c) => write!(
                f,
                "{} passes in registers, which a pack row does not state",
                c.keyword()
            ),
            Self::Duplicate {
                first: (pack, line),
            } => {
                write!(f, "pack {pack} line {line} names the same import first")
            }
        }
    }
}

/// One refused `[imports]` line.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Refused {
    /// The pack file it is in.
    pub source: String,
    /// Its line number, from 1.
    pub line: usize,
    /// Why it was refused.
    pub why: Refusal,
}

/// The refused lines: the first [`REFUSED_KEPT`], and how many in all.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct Refusals {
    /// The first refused lines, in pack and line order.
    pub kept: Vec<Refused>,
    /// How many lines were refused in all.
    pub total: usize,
}

impl Refusals {
    /// Records a refused line.
    ///
    /// # Arguments
    ///
    /// * `source` - The pack file.
    /// * `line` - The line number, from 1.
    /// * `why` - The reason.
    fn push(&mut self, source: &str, line: usize, why: Refusal) {
        self.total = self.total.saturating_add(1);
        if self.kept.len() < REFUSED_KEPT {
            self.kept.push(Refused {
                source: source.to_owned(),
                line,
                why,
            });
        }
    }
}

/// What the packs' `[imports]` lines state for one program.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct PackImports {
    /// Each import symbol a row applies to, by its raw name, with the
    /// row's prototype.
    by_raw: BTreeMap<String, Proto>,
    /// How many `proto` rows were read and kept.
    pub rows: usize,
    /// The refused lines.
    pub refused: Refusals,
}

impl PackImports {
    /// Reads the packs' `proto` rows and fits them to a program's imports.
    ///
    /// # Arguments
    ///
    /// * `program` - The program, whose import symbols the rows match.
    /// * `packs` - The packs, in load order.
    #[must_use]
    pub fn fit(program: &Program, packs: &Packs) -> Self {
        let mut refused = Refusals::default();
        let mut stated: BTreeMap<ImportKey, (Proto, (usize, usize))> = BTreeMap::new();
        for (pack, e, bounded) in rows(packs, "proto") {
            let source = packs.packs.get(pack).map_or("", |p| p.source.as_str());
            let read = bounded
                .and_then(|()| proto_row(&e.value))
                .and_then(|(key, proto)| match stated.get(&key) {
                    Some((_, first)) => Err(Refusal::Duplicate { first: *first }),
                    None => Ok((key, proto)),
                });
            match read {
                Ok((key, proto)) => {
                    stated.insert(key, (proto, (pack, e.line)));
                }
                Err(why) => refused.push(source, e.line, why),
            }
        }
        if stated.is_empty() {
            return Self {
                by_raw: BTreeMap::new(),
                rows: 0,
                refused,
            };
        }
        let by_raw = program
            .symbols
            .iter()
            .filter(|s| s.kind == SymbolKind::Import)
            .filter_map(|s| {
                let key = ImportKey::of_symbol(&s.name).ok()?;
                stated
                    .get(&key)
                    .map(|(proto, _)| (s.name.clone(), proto.clone()))
            })
            .collect();
        Self {
            by_raw,
            rows: stated.len(),
            refused,
        }
    }

    /// Returns the prototype a pack row states for an import.
    ///
    /// # Arguments
    ///
    /// * `raw` - The import symbol's name, `KERNEL32.dll!Sleep`.
    ///
    /// # Returns
    ///
    /// The prototype, or `None` when no row applies to the import.
    #[must_use]
    pub fn proto(&self, raw: &str) -> Option<&Proto> {
        self.by_raw.get(raw)
    }
}

/// Returns the packs' `[imports]` lines of one kind in load order, each
/// with its pack's place and whether it passes the bounds.
///
/// A line longer than [`LINE_MAX`] is refused before it is read, and
/// one past the first [`ROWS_MAX`] of its kind is refused unread.
///
/// # Arguments
///
/// * `packs` - The packs, in load order.
/// * `key` - The kind of row, `proto`.
fn rows<'p>(packs: &'p Packs, key: &str) -> Vec<(usize, &'p Entry, Result<(), Refusal>)> {
    let mut out = Vec::new();
    let mut read = 0usize;
    for (i, pack) in packs.packs.iter().enumerate() {
        for e in pack
            .entries
            .iter()
            .filter(|e| e.section == "imports" && e.key == key)
        {
            let bounded = if e.value.len() > LINE_MAX {
                Err(Refusal::LineTooLong)
            } else if read >= ROWS_MAX {
                Err(Refusal::PastRowCap)
            } else {
                read += 1;
                Ok(())
            };
            out.push((i, e, bounded));
        }
    }
    out
}

/// Reads one `proto` row: `<module>!<name> <prototype>`.
///
/// # Arguments
///
/// * `value` - The line after its key.
///
/// # Errors
///
/// The [`Refusal`] for an import or a prototype that does not read, or a
/// convention that passes in registers.
fn proto_row(value: &str) -> Result<(ImportKey, Proto), Refusal> {
    let (import, text) = value.split_once(char::is_whitespace).unwrap_or((value, ""));
    if !import.contains('!') {
        return Err(Refusal::NoModule);
    }
    let (module, name) = split_module(import).ok_or(Refusal::ModuleForm)?;
    let key = ImportKey::new(module, ImportItem::Name(name.into()))?;
    if text.trim().is_empty() {
        return Err(Refusal::NoPrototype);
    }
    let proto = Proto::parse(text).map_err(|e| Refusal::Prototype {
        why: format!("{e:#}"),
    })?;
    match proto.conv {
        Some(c @ (CallConv::Thiscall | CallConv::Fastcall)) => Err(Refusal::Convention(c)),
        Some(CallConv::Cdecl | CallConv::Stdcall) | None => Ok((key, proto)),
    }
}

/// What the packs' `[imports]` lines did for a program, as a `#` summary
/// and a row per refused line kept; empty when no pack has such lines.
///
/// # Arguments
///
/// * `imports` - What the packs state ([`PackImports::fit`]).
/// * `program` - The program.
/// * `packs` - The packs, whose sources name a duplicate's first line.
#[must_use]
pub fn pack_imports_tsv(imports: &PackImports, program: &Program, packs: &Packs) -> String {
    if imports.rows == 0 && imports.refused.total == 0 {
        return String::new();
    }
    let mut out = format!(
        "# pack imports: {} proto rows, {} match an import of this program; {} refused\n",
        imports.rows,
        imports.by_raw.len(),
        imports.refused.total
    );
    if program.format != BinaryFormat::Pe {
        out.push_str("# imports of this format name no module, so no [imports] row applies\n");
    }
    if imports.refused.kept.is_empty() {
        return out;
    }
    out.push_str("line\trefused\n");
    for r in &imports.refused.kept {
        let _ = match &r.why {
            Refusal::Duplicate {
                first: (pack, line),
            } => writeln!(
                out,
                "{}:{}\t{}:{line} names the same import first",
                r.source,
                r.line,
                packs.packs.get(*pack).map_or("", |p| p.source.as_str())
            ),
            Refusal::LineTooLong
            | Refusal::PastRowCap
            | Refusal::NoModule
            | Refusal::NoPrototype
            | Refusal::ModuleForm
            | Refusal::NameForm
            | Refusal::NameTooLong
            | Refusal::Prototype { .. }
            | Refusal::Convention(_) => writeln!(out, "{}:{}\t{}", r.source, r.line, r.why),
        };
    }
    let _ = writeln!(
        out,
        "# showing {} of {}",
        imports.refused.kept.len(),
        imports.refused.total
    );
    out
}
