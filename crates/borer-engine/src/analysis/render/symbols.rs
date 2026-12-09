//! The symbol table as rows: imports under their modules, exports and
//! forwards, with whether anything references an import's slot.

use super::*;
use crate::analysis::Analyzed;
use crate::program::Symbol;
use crate::search::demangled_or_raw;

/// Longest forwarding text a forwarded export's row reads.
const FORWARD_MAX: usize = 256;

/// One row of the symbol table: the facts its line spells.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SymbolRow {
    /// What the symbol is.
    pub kind: SymbolKind,
    /// Its address, an import's slot; `None` for an import the file gives
    /// no slot.
    pub addr: Option<u64>,
    /// The name without its module, demangled ([`demangled_or_raw`]).
    pub name: String,
    /// The module a PE import's `module!name` names; `None` for a symbol
    /// without one.
    pub module: Option<String>,
    /// Whether anything references the slot of an import.
    pub slot: SlotUse,
    /// The export a forwarded export forwards to (`NTDLL.RtlFoo`), read at
    /// its address; `None` for every other symbol, or one whose text is
    /// empty.
    pub forward: Option<String>,
}

/// Whether anything references an import's slot.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SlotUse {
    /// Not an import with a slot, so there is nothing to reference.
    NoSlot,
    /// Something references the slot, directly or through a thunk something
    /// calls.
    Referenced,
    /// Nothing does: a redirected or leftover slot, the shape a patched
    /// binary leaves behind.
    Unreferenced,
    /// Not known: no analysis is held to find what references the slot.
    Unchecked,
}

/// One page of the symbol table, with what its header counts.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SymbolRows {
    /// The one kind asked for, which the rows leave unsaid; `None` for
    /// every kind.
    pub kind: Option<SymbolKind>,
    /// Matches skipped before the page.
    pub offset: usize,
    /// Symbols the kind and filter matched, on every page.
    pub total: usize,
    /// The page's rows, in symbol-table order.
    pub rows: Vec<SymbolRow>,
    /// Why no slot was checked for references, `None` where the analysis
    /// was held ([`Analyzed::missing`]).
    pub unchecked: Option<String>,
}

impl SymbolRows {
    /// Returns the page as the `symbols` tool and the CLI print it.
    ///
    /// A PE import is `module!name`, and a page of three hundred imports
    /// from a dozen modules spelled the module on every row: a `# module: X`
    /// line opens each run of imports from one module and the rows carry
    /// the bare name; a `# module: -` line closes the run when rows without
    /// a module follow, so an export is not read as one more import of the
    /// module above it. The `kind` column is left out when one kind was
    /// asked for, since every row would say it.
    ///
    /// # Returns
    ///
    /// A `# showing N of M symbols` line (and the next page's offset when
    /// more follow) and a column header, then one `kind addr name` row per
    /// symbol (`addr name` under one kind), each run of one module's
    /// imports under its `# module:` line; an unreferenced import's row
    /// ends `  unreferenced`, a forward's ` -> MODULE.name`. A page with an
    /// import no analysis checked says why in one line under the first.
    #[must_use]
    pub fn spell(&self) -> String {
        let (shown, total) = (self.rows.len(), self.total);
        let mut out = format!("# showing {shown} of {total} symbols");
        let next = self.offset.saturating_add(shown);
        if next < total {
            let _ = write!(out, "; offset={next} for the next page");
        }
        out.push('\n');
        if let Some(why) = &self.unchecked
            && self.rows.iter().any(|r| r.slot == SlotUse::Unchecked)
        {
            let _ = writeln!(out, "# no import is marked unreferenced: {why}");
        }
        out.push_str(if self.kind.is_some() {
            "# addr name\n"
        } else {
            "# kind addr name\n"
        });
        let mut module: Option<&str> = None;
        for r in &self.rows {
            let owner = r.module.as_deref();
            if owner != module {
                let _ = writeln!(out, "# module: {}", owner.unwrap_or("-"));
            }
            module = owner;
            if self.kind.is_none() {
                let _ = write!(out, "{} ", r.kind.name());
            }
            let _ = write!(out, "{:#x} {}", r.addr.unwrap_or_default(), r.name);
            if let Some(to) = &r.forward {
                let _ = write!(out, " -> {to}");
            }
            match r.slot {
                SlotUse::Unreferenced => out.push_str("  unreferenced"),
                SlotUse::NoSlot | SlotUse::Referenced | SlotUse::Unchecked => {}
            }
            out.push('\n');
        }
        out
    }

    /// Returns the `count_only` answer: `# M symbols`.
    #[must_use]
    pub fn counted(&self) -> String {
        format!("# {} symbols\n", self.total)
    }
}

/// Returns one page of the symbol table as rows.
///
/// An import nothing references is a redirected or leftover slot, the
/// shape a patched binary leaves behind, so its row says so. A forwarded
/// export's address holds the name of the export it forwards to, not
/// code, so its row carries that name.
///
/// A raised [`crate::cancel::Cancel`] in force stops the scan at the next
/// symbol: the page and the total then count only the symbols before it,
/// for a caller that drops the answer.
///
/// # Arguments
///
/// * `p` - The loaded image, for its symbol table.
/// * `a` - What is known of the code: the analysis held says which
///   import slots are referenced, directly or through a thunk something
///   calls; without one every slot is [`SlotUse::Unchecked`].
/// * `kind` - One kind of symbol, or every kind.
/// * `filter` - Case-insensitive substring of the full name, module
///   included, or of the demangled name a row shows.
/// * `offset` - Matches to skip first (paging).
/// * `limit` - Maximum rows.
///
/// # Returns
///
/// The page's rows with the total the kind and filter matched.
#[must_use]
pub fn symbol_rows(
    p: &Program,
    a: &Analyzed<'_>,
    kind: Option<SymbolKind>,
    filter: Option<&str>,
    offset: usize,
    limit: usize,
) -> SymbolRows {
    let q = filter.map(str::to_lowercase);
    let matched: Vec<&Symbol> = p
        .symbols
        .iter()
        .take_while(|_| !crate::cancel::Cancel::raised())
        .filter(|s| {
            kind.is_none_or(|k| s.kind == k)
                && q.as_ref().is_none_or(|q| {
                    s.name.to_lowercase().contains(q.as_str())
                        || demangled_or_raw(bare_name(&s.name))
                            .to_lowercase()
                            .contains(q.as_str())
                })
        })
        .collect();
    let held = a.held();
    let called_slots: BTreeSet<u64> = held.map_or_else(BTreeSet::new, |a| {
        a.functions
            .iter()
            .filter(|f| a.xrefs.get(&f.entry).is_some_and(|v| !v.is_empty()))
            .filter_map(|f| f.thunk)
            .collect()
    });
    let rows = matched
        .iter()
        .skip(offset)
        .take(limit)
        .map(|s| {
            let bare = bare_name(&s.name);
            let module = symbol_module(&s.name);
            let slot = match held {
                _ if s.kind != SymbolKind::Import || s.addr == 0 => SlotUse::NoSlot,
                None => SlotUse::Unchecked,
                Some(a)
                    if a.xrefs.get(&s.addr).is_some_and(|v| !v.is_empty())
                        || called_slots.contains(&s.addr) =>
                {
                    SlotUse::Referenced
                }
                Some(_) => SlotUse::Unreferenced,
            };
            let forward = (s.kind == SymbolKind::Forwarder)
                .then(|| p.read_va_upto(s.addr, FORWARD_MAX))
                .flatten()
                .map(|b| b.split(|&c| c == 0).next().unwrap_or_default())
                .filter(|b| !b.is_empty())
                .map(|b| crate::text::one_line(&String::from_utf8_lossy(b)));
            SymbolRow {
                kind: s.kind,
                addr: symbol_addr(s),
                name: demangled_or_raw(bare),
                module: module.map(str::to_owned),
                slot,
                forward,
            }
        })
        .collect();
    SymbolRows {
        kind,
        offset,
        total: matched.len(),
        rows,
        unchecked: a.missing().map(str::to_owned),
    }
}

/// Returns the module a symbol's name says it comes from: the `dll` of a
/// `dll!name` import.
///
/// # Arguments
///
/// * `name` - The symbol's whole name.
///
/// # Returns
///
/// The module, `None` for a name without one ([`bare_name`]).
#[must_use]
pub fn symbol_module(name: &str) -> Option<&str> {
    name.strip_suffix(bare_name(name))
        .and_then(|m| m.strip_suffix('!'))
}

/// Returns where a symbol is: `None` for an import the file gives no slot.
///
/// # Arguments
///
/// * `s` - The symbol.
#[must_use]
pub fn symbol_addr(s: &Symbol) -> Option<u64> {
    (s.kind != SymbolKind::Import || s.addr != 0).then_some(s.addr)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::analysis::NOT_YET;
    use crate::analysis::render::listing::tests::bare;

    /// The symbol table closes a module's run of imports before the rows that
    /// have no module.
    ///
    /// It also names what a forwarded export forwards to, and filters on the demangled
    /// name a row shows as well as the raw one.
    #[test]
    #[expect(
        clippy::missing_panics_doc,
        reason = "assertions are the point of a test"
    )]
    fn symbols_close_modules_name_forwards_and_filter_demangled() {
        use crate::program::{Arch, Section, Symbol};
        let mut bytes = vec![0u8; 0x100];
        bytes[0x40..0x4d].copy_from_slice(b"NTDLL.RtlFoo\0");
        let mut p = Program::raw(
            bytes,
            Arch::X86_64,
            0x1000,
            None,
            vec![Section::mapped(".rdata", 0x1000, 0, 0x100, false, false)],
        );
        let symbol = |name: &str, addr: u64, kind: SymbolKind| Symbol {
            name: name.to_owned(),
            addr,
            kind,
        };
        p.symbols = vec![
            symbol("KERNEL32.dll!GetTickCount", 0, SymbolKind::Import),
            symbol("AcquireLock", 0x1040, SymbolKind::Forwarder),
            symbol("_ZN3foo3barEv", 0x1080, SymbolKind::Export),
        ];
        let a = Analysis::default();
        let all = symbol_rows(&p, &Analyzed::Held(&a), None, None, 0, 50).spell();
        assert!(
            all.contains(
                "# module: KERNEL32.dll\nimport 0x0 GetTickCount\n# module: -\nforward 0x1040 AcquireLock -> NTDLL.RtlFoo\n"
            ),
            "{all}"
        );
        let rows = symbol_rows(&p, &Analyzed::Held(&a), None, Some("foo::bar"), 0, 50);
        let (shown, total, found) = (rows.rows.len(), rows.total, rows.spell());
        assert_eq!((shown, total), (1, 1), "{found}");
        assert!(found.contains("export 0x1080 foo::bar()"), "{found}");
        let forwards = symbol_rows(
            &p,
            &Analyzed::Held(&a),
            Some(SymbolKind::Forwarder),
            None,
            0,
            50,
        )
        .total;
        assert_eq!(forwards, 1);
        let summary = p.summary();
        assert!(summary.contains("exports: 2 (1 forwarded)"), "{summary}");
    }

    /// A raised cancel in force stops the scan: the page and the total
    /// count nothing, while the same page outside it counts the symbol.
    ///
    /// # Panics
    ///
    /// When the cancelled page counts a symbol.
    #[test]
    fn a_raised_cancel_stops_the_symbol_scan() {
        use crate::program::{Arch, Symbol};
        let mut p = Program::raw(Vec::new(), Arch::X86_64, 0, None, Vec::new());
        p.symbols = vec![Symbol {
            name: "start".to_owned(),
            addr: 0x1000,
            kind: SymbolKind::Export,
        }];
        let a = Analysis::default();
        assert_eq!(
            symbol_rows(&p, &Analyzed::Held(&a), None, None, 0, 50).total,
            1
        );
        let cancel = crate::cancel::Cancel::new();
        cancel.raise();
        let stopped = cancel.within(|| symbol_rows(&p, &Analyzed::Held(&a), None, None, 0, 50));
        assert_eq!((stopped.total, stopped.rows.len()), (0, 0));
    }

    /// An import the file gives no slot has no address and no slot to
    /// reference, and its line still reads `0x0`; an export has its address
    /// and no slot either, and a local placed at 0 keeps that address.
    ///
    /// # Panics
    ///
    /// When the address, the slot or the line differs.
    #[test]
    fn a_symbol_without_a_slot_has_no_address() {
        use crate::program::{Arch, Symbol};
        let mut p = Program::raw(Vec::new(), Arch::X86_64, 0, None, Vec::new());
        p.symbols = vec![
            Symbol {
                name: "KERNEL32.dll!Sleep".to_owned(),
                addr: 0,
                kind: SymbolKind::Import,
            },
            Symbol {
                name: "start".to_owned(),
                addr: 0x1000,
                kind: SymbolKind::Export,
            },
            Symbol {
                name: "image".to_owned(),
                addr: 0,
                kind: SymbolKind::Local,
            },
        ];
        let rows = symbol_rows(&p, &Analyzed::Held(&Analysis::default()), None, None, 0, 50);
        let facts: Vec<(Option<u64>, SlotUse)> =
            rows.rows.iter().map(|r| (r.addr, r.slot)).collect();
        assert_eq!(
            facts,
            [
                (None, SlotUse::NoSlot),
                (Some(0x1000), SlotUse::NoSlot),
                (Some(0), SlotUse::NoSlot)
            ]
        );
        assert!(rows.spell().contains("import 0x0 Sleep\n"), "{rows:?}");
    }

    /// Builds the symbol table's fixture: three imports of one module, a
    /// forward and a mangled export, over an `.rdata` holding the forward's
    /// text.
    fn tabled() -> Program {
        use crate::program::{Arch, Section, Symbol};
        let mut bytes = vec![0u8; 0x100];
        bytes[0x40..0x4d].copy_from_slice(b"NTDLL.RtlFoo\0");
        let rdata = Section::mapped(".rdata", 0x1000, 0, 0x100, false, false);
        let mut p = Program::raw(bytes, Arch::X86_64, 0x1000, None, vec![rdata]);
        p.symbols = [
            ("KERNEL32.dll!GetTickCount", 0x2000, SymbolKind::Import),
            ("KERNEL32.dll!Sleep", 0x2008, SymbolKind::Import),
            ("KERNEL32.dll!ExitProcess", 0x2010, SymbolKind::Import),
            ("AcquireLock", 0x1040, SymbolKind::Forwarder),
            ("_ZN3foo3barEv", 0x1080, SymbolKind::Export),
        ]
        .into_iter()
        .map(|(name, addr, kind)| Symbol {
            name: name.to_owned(),
            addr,
            kind,
        })
        .collect();
        p
    }

    /// Pages read with no analysis say why no import is marked
    /// unreferenced, only where they show an import, and a page of an
    /// architecture never analyzed marks none even with an empty analysis.
    ///
    /// # Panics
    ///
    /// When a page differs.
    #[test]
    fn pages_without_an_analysis_say_why_nothing_is_unreferenced() {
        use crate::program::Arch;
        let p = tabled();
        assert_eq!(
            symbol_rows(&p, &Analyzed::NotYet(NOT_YET), None, None, 1, 3).spell(),
            "# showing 3 of 5 symbols; offset=4 for the next page
# no import is marked unreferenced: not yet analyzed; a tool that reads code analyzes the binary first
# kind addr name
# module: KERNEL32.dll
import 0x2008 Sleep
import 0x2010 ExitProcess
# module: -
forward 0x1040 AcquireLock -> NTDLL.RtlFoo
"
        );
        assert_eq!(
            symbol_rows(&p, &Analyzed::NotYet(NOT_YET), None, None, 3, 2).spell(),
            "# showing 2 of 5 symbols
# kind addr name
forward 0x1040 AcquireLock -> NTDLL.RtlFoo
export 0x1080 foo::bar()
"
        );
        let mut none = Program::raw(vec![0; 0x100], Arch::Unknown, 0x1000, None, Vec::new());
        none.symbols.clone_from(&p.symbols);
        let empty = Analysis::default();
        let never = Analyzed::of(&none, Some(&empty), NOT_YET);
        assert_eq!(
            symbol_rows(&none, &never, Some(SymbolKind::Import), None, 2, 1).spell(),
            "# showing 1 of 3 symbols\n# no import is marked unreferenced: raw file, arch 'unknown': borer decodes only x86, x86-64, arm64, 32-bit arm and risc-v code, so no code analysis applies; triage, entropy and strings read any file; if this is raw code or a memory dump, load it again with arch=x86|x64|arm64 (CLI: --arch)\n# addr name\n# module: KERNEL32.dll\n0x2010 ExitProcess\n"
        );
    }

    /// Symbol rows carry each line's facts and spell the text the symbol
    /// table printed before it had rows.
    ///
    /// The fixture has module runs, a slot referenced through a thunk, an
    /// unreferenced import, a forward, a page with a next page under one
    /// kind, and a page past the end.
    ///
    /// # Panics
    ///
    /// When a fact, the total or the spelled text differs.
    #[test]
    fn symbol_rows_spell_the_table_the_text_printed() {
        let p = tabled();
        let site = |va: u64, kind: RefKind| RefSite {
            va,
            kind,
            from_entry: None,
        };
        let mut thunk = bare(0x1100, None);
        thunk.thunk = Some(0x2008);
        let mut a = Analysis {
            functions: vec![thunk],
            ..Analysis::default()
        };
        a.xrefs.insert(0x2000, vec![site(0x1050, RefKind::Data)]);
        a.xrefs.insert(0x1100, vec![site(0x1060, RefKind::Call)]);
        let all = symbol_rows(&p, &Analyzed::Held(&a), None, None, 0, 50);
        assert_eq!(all.total, 5);
        let slots: Vec<SlotUse> = all.rows.iter().map(|r| r.slot).collect();
        assert_eq!(
            slots,
            [
                SlotUse::Referenced,
                SlotUse::Referenced,
                SlotUse::Unreferenced,
                SlotUse::NoSlot,
                SlotUse::NoSlot
            ]
        );
        assert_eq!(all.rows[0].module.as_deref(), Some("KERNEL32.dll"));
        assert_eq!(all.rows[3].module, None);
        assert_eq!(all.rows[3].forward.as_deref(), Some("NTDLL.RtlFoo"));
        assert_eq!(all.rows[4].name, "foo::bar()");
        assert_eq!(
            all.spell(),
            "# showing 5 of 5 symbols
# kind addr name
# module: KERNEL32.dll
import 0x2000 GetTickCount
import 0x2008 Sleep
import 0x2010 ExitProcess  unreferenced
# module: -
forward 0x1040 AcquireLock -> NTDLL.RtlFoo
export 0x1080 foo::bar()
"
        );
        assert_eq!(all.counted(), "# 5 symbols\n");
        assert_eq!(
            symbol_rows(
                &p,
                &Analyzed::Held(&a),
                Some(SymbolKind::Import),
                None,
                0,
                2
            )
            .spell(),
            "# showing 2 of 3 symbols; offset=2 for the next page
# addr name
# module: KERNEL32.dll
0x2000 GetTickCount
0x2008 Sleep
"
        );
        let past = symbol_rows(&p, &Analyzed::Held(&a), None, Some("kernel32"), 9, 50);
        assert_eq!((past.rows.len(), past.total), (0, 3));
        assert_eq!(past.spell(), "# showing 0 of 3 symbols\n# kind addr name\n");
    }
}
