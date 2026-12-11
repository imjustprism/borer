//! The tools that read code: function summaries and listings,
//! cross-references, the call graph, the CFG, disassembly and decompilation.

use borer_engine::analysis::{
    Analysis, Overlay, decompile, parse_addr, render, resolve, resolve_name,
};
use borer_engine::answer::Need;
use borer_engine::program::{Feature, Program};

use super::params::{
    CallgraphParams, CfgParams, DecompileParams, DisassembleFunctionParams, FunctionDetailParams,
    FunctionParams, FunctionsParams, Page, ReachesParams, XrefsParams, count_param, to_usize,
};
use super::{Failure, Held, run};

/// Returns the one-call triage of a function.
///
/// # Arguments
///
/// * `h` - What the front end holds.
/// * `p` - The tool's parameters.
///
/// # Errors
///
/// When no binary is loaded or the address is not inside a discovered function.
pub fn function_summary(h: &dyn Held, p: &FunctionParams) -> Result<String, Failure> {
    run(h, Need::Code(Feature::Discover), |s| {
        let entry = s.entry(&p.address)?;
        render::function_summary(s.program(), s.analysis(), s.overlay(), entry)
            .ok_or_else(|| format!("no function at {entry:#x}"))
    })
}

/// Lists the string literals a function references.
///
/// # Arguments
///
/// * `h` - What the front end holds.
/// * `p` - The tool's parameters.
///
/// # Errors
///
/// When no binary is loaded or the address is not inside a discovered function.
pub fn function_strings(h: &dyn Held, p: &FunctionParams) -> Result<String, Failure> {
    run(h, Need::Best(Feature::Discover), |s| {
        if let Some(token) = s.il_method(&p.address) {
            return borer_engine::clr::managed::strings_tsv(s.program(), s.analysis(), token);
        }
        let a = s.code(Feature::Discover)?;
        let entry = s.entry(&p.address)?;
        render::function_strings_tsv(s.program(), a, s.overlay(), entry)
            .ok_or_else(|| format!("no function at {entry:#x}"))
    })
}

/// Lists discovered functions with filtering and paging.
///
/// The count alone is the table's header without its page: `filter=thunk`
/// counts import thunks and says so, where a bare `functions` read as
/// though it counted every function.
///
/// # Arguments
///
/// * `h` - What the front end holds.
/// * `p` - The tool's parameters.
///
/// # Errors
///
/// When no binary is loaded or the analysis is unavailable.
pub fn functions(h: &dyn Held, p: &FunctionsParams) -> Result<String, Failure> {
    let page = Page::new(p.offset, p.limit, p.count_only, 50, 300)?;
    let order = p.sort.unwrap_or_default().into();
    run(h, Need::Code(Feature::Discover), |s| {
        let (a, o) = (s.analysis(), s.overlay());
        let rows =
            render::function_rows(a, o, p.filter.as_deref(), order, page.offset, page.limit.n);
        Ok(if page.count_only {
            rows.counted()
        } else {
            rows.spell()
        })
    })
    .map(|text| page.limit.noted(text))
}

/// Returns one function's detail and one page of its basic-block table.
///
/// # Arguments
///
/// * `h` - What the front end holds.
/// * `p` - The tool's parameters.
///
/// # Errors
///
/// When no binary is loaded or the address is not inside a discovered function.
pub fn function(h: &dyn Held, p: &FunctionDetailParams) -> Result<String, Failure> {
    let offset = to_usize(p.offset.unwrap_or(0));
    run(h, Need::Best(Feature::Discover), |s| {
        if let Some(token) = s.il_method(&p.address) {
            return borer_engine::clr::managed::detail(s.program(), s.analysis(), token, offset);
        }
        let a = s.code(Feature::Discover)?;
        let entry = s.entry(&p.address)?;
        render::function_detail(a, s.overlay(), entry, offset)
            .ok_or_else(|| format!("no function at {entry:#x}"))
    })
}

/// Lists cross-references to an address or name, or the functions using a
/// class's field.
///
/// A name ([`resolve_name`]) is read first; then `Class+offset` naming a
/// class is that class's field ([`class_field`]), before any other
/// address form (`Game+0x10` is not an offset into a file named
/// `Game.exe` when a class is `Game`): the readers and writers of that
/// field through pointers typed as the class
/// ([`borer_engine::analysis::classes::typed_field_uses`]), one row per
/// function: a byte search by offset finds every object's field at that
/// offset, and a filter on function names misses the unnamed writers.
///
/// # Arguments
///
/// * `h` - What the front end holds.
/// * `p` - The tool's parameters.
///
/// # Errors
///
/// When no binary is loaded or the target resolves to neither an address
/// nor a class field.
pub fn xrefs(h: &dyn Held, p: &XrefsParams) -> Result<String, Failure> {
    let page = Page::new(
        p.offset,
        p.limit,
        p.count_only,
        render::XREF_ROWS_DEFAULT,
        render::XREF_ROWS_MAX,
    )?;
    let address = &p.address;
    run(h, Need::Best(Feature::Discover), |s| {
        let (prog, o) = (s.program(), s.overlay());
        if let Some(targets) = s.managed(address) {
            return borer_engine::clr::managed::xrefs_tsv(
                prog,
                s.analysis(),
                &targets,
                page.offset,
                page.limit.n,
                page.count_only,
            );
        }
        let a = s.code(Feature::Discover)?;
        let field = match resolve_name(prog, a, o, address)? {
            Some(_) => None,
            None => class_field(prog, a, o, address),
        };
        if let Some(field) = field {
            return field_xrefs(prog, (a, o), field, page);
        }
        let va = s.addr(address).map_err(|unknown| {
            format!(
                "{unknown}; nor is it Class+offset, a field of a class with methods or a vtable"
            )
        })?;
        Ok(render::xrefs_tsv(
            prog,
            a,
            o,
            va,
            page.offset,
            page.limit.n,
            page.count_only,
        ))
    })
    .map(|text| page.limit.noted(text))
}

/// Lists the functions using a class's field, for an `xrefs` target
/// written `Class+offset`.
///
/// # Arguments
///
/// * `p` - The program held.
/// * `(a, o)` - Its analysis and the names in force.
/// * `(class, offset)` - The field, as [`class_field`] read it.
/// * `page` - The page asked.
///
/// # Errors
///
/// When the program does not decompile or knows no such class.
fn field_xrefs(
    p: &Program,
    (a, o): (&Analysis, &Overlay),
    (class, offset): (String, u64),
    page: Page,
) -> Result<String, String> {
    if let Some(why) = p.refuses(Feature::Decompile) {
        return Err(format!(
            "{class}+{offset:#x} is a field, read from decompiled methods: {why}"
        ));
    }
    let uses = borer_engine::analysis::classes::typed_field_uses(p, a, o, &class, offset)
        .ok_or_else(|| format!("no class {class}"))?;
    Ok(borer_engine::analysis::classes::typed_field_uses_tsv(
        &uses,
        a,
        o,
        offset,
        page.offset,
        page.limit.n,
        page.count_only,
    ))
}

/// Reads a `Class+offset` target: a class's field.
///
/// The class is a class name as
/// [`borer_engine::analysis::classes::resolve_class`] reads it, a class
/// known by its vtable alone, or the address or name of a class's vtable
/// (`0x140123450`, `Net::Client::vftable`); the offset is hex or decimal.
///
/// # Arguments
///
/// * `p` - The program held.
/// * `a` - Its analysis, with the classes and their vtables.
/// * `o` - Names in force.
/// * `text` - The target as the caller passed it.
///
/// # Returns
///
/// The qualified class and the offset, or `None` when the text is not of
/// that form or names no class.
#[must_use]
pub fn class_field(p: &Program, a: &Analysis, o: &Overlay, text: &str) -> Option<(String, u64)> {
    let (head, off) = text.rsplit_once('+')?;
    let offset = parse_addr(off)?;
    let head = head.trim();
    let class = borer_engine::analysis::classes::resolve_class(a, o, head)
        .or_else(|| {
            a.classes
                .by_name
                .contains_key(head)
                .then(|| head.to_owned())
        })
        .or_else(|| {
            resolve(p, a, o, head)
                .ok()
                .and_then(|va| a.classes.vtables.get(&va).cloned())
        })?;
    Some((class, offset))
}

/// Renders the call graph from a function as mermaid.
///
/// Walking callers from an import or a data symbol answers who references
/// it; it has no body to walk callees from.
///
/// # Arguments
///
/// * `h` - What the front end holds.
/// * `p` - The tool's parameters.
///
/// # Errors
///
/// When no binary is loaded or the address is not inside a discovered function.
pub fn callgraph(h: &dyn Held, p: &CallgraphParams) -> Result<String, Failure> {
    let max = count_param(p.max_nodes, 30, 100, "max_nodes")?;
    let callers = p.callers.unwrap_or(false);
    run(h, Need::Code(Feature::Discover), |s| {
        let (prog, a, o) = (s.program(), s.analysis(), s.overlay());
        let root = match s.entry(&p.address) {
            Ok(root) => root,
            Err(e) => {
                let va = s.addr(&p.address)?;
                if callers && (a.symbol_at(prog, va).is_some() || a.xrefs.contains_key(&va)) {
                    va
                } else {
                    return Err(e);
                }
            }
        };
        Ok(render::callgraph_mermaid(prog, a, o, root, max.n, callers))
    })
    .map(|text| max.noted_with("%%", text))
}

/// Answers whether one function reaches another through calls.
///
/// The goal may be an import with no thunk, called through its slot: it
/// was refused for want of a function containing the slot.
///
/// # Arguments
///
/// * `h` - What the front end holds.
/// * `p` - The tool's parameters.
///
/// # Errors
///
/// When no binary is loaded, `from` is not inside a discovered function,
/// or `to` is neither inside one nor an import.
pub fn reaches(h: &dyn Held, p: &ReachesParams) -> Result<String, Failure> {
    let deep = count_param(p.depth, 24, 64, "depth")?;
    run(h, Need::Code(Feature::Discover), |s| {
        let (prog, a, o) = (s.program(), s.analysis(), s.overlay());
        let start = s.entry(&p.from)?;
        let goal = match s.entry(&p.to) {
            Ok(goal) => goal,
            Err(e) => {
                let va = s.addr(&p.to)?;
                if a.symbol_at(prog, va)
                    .is_some_and(|s| s.kind == borer_engine::program::SymbolKind::Import)
                {
                    va
                } else {
                    return Err(e);
                }
            }
        };
        Ok(render::call_path(prog, a, o, start, goal, deep.n))
    })
    .map(|text| deep.noted(text))
}

/// Renders a function's control-flow graph as mermaid.
///
/// # Arguments
///
/// * `h` - What the front end holds.
/// * `p` - The tool's parameters.
///
/// # Errors
///
/// When no binary is loaded or the address is not inside a discovered function.
pub fn cfg(h: &dyn Held, p: &CfgParams) -> Result<String, Failure> {
    let offset = to_usize(p.offset.unwrap_or(0));
    run(h, Need::Code(Feature::Discover), |s| {
        let entry = s.entry(&p.address)?;
        render::cfg_mermaid(s.program(), s.analysis(), s.overlay(), entry, offset)
            .ok_or_else(|| format!("no function at {entry:#x}"))
    })
}

/// Disassembles a whole function block by block, or a `.NET` method's CIL
/// ([`borer_engine::answer::disasm_function`]).
///
/// # Arguments
///
/// * `h` - What the front end holds.
/// * `p` - The tool's parameters.
///
/// # Errors
///
/// When no binary is loaded or the address is not inside a discovered function.
pub fn disassemble_function(
    h: &dyn Held,
    p: &DisassembleFunctionParams,
) -> Result<String, Failure> {
    use borer_engine::answer::{FUNCTION_INSTRS_DEFAULT, disasm_function};
    let max = count_param(p.max_instrs, FUNCTION_INSTRS_DEFAULT, 2000, "max_instrs")?;
    run(h, Need::Best(Feature::Discover), |s| {
        disasm_function(
            s.program(),
            s.analysis(),
            s.overlay(),
            &p.address,
            max.n,
            p.bytes.unwrap_or(false),
        )
    })
    .map(|text| max.noted(text))
}

/// Returns the pseudo-C of one function.
///
/// `detail` is an enum: anything but `skeleton` used to fall through to the
/// whole function, so a caller who misspelled it read a complete
/// decompilation believing it was the outline and was never told
/// otherwise.
///
/// The answer is the engine's ([`decompile::answer()`]), paged
/// ([`decompile::window`]). Its second line says what of it was checked
/// against the binary ([`decompile::checked_header`]). The index stores
/// another form of it ([`decompile::decompile_shown_all`]), made without
/// the repair search and under the empty overlay: none of the session's
/// names, comments, types, prototypes or fields, and no name tables. Its
/// lines can differ from these: each comment is a line of its own, so the
/// lines after one are numbered otherwise there; a function the check
/// flags has no note and no repaired rendering there; its next steps read
/// the text with its fields named where these read the plain text, so a
/// step that reads the text (the layout step) can differ; the notes on the
/// signature strings a
/// function references (where a name and types taken from one came from)
/// are left out there, so the lines after them are numbered lower; and what
/// the session named or typed, or a constant a name table spells, reads as
/// the binary alone gives it.
///
/// # Arguments
///
/// * `h` - What the front end holds.
/// * `p` - The tool's parameters.
///
/// # Errors
///
/// When no binary is loaded, the address is not inside a discovered
/// function, or the decompiler produces nothing.
pub fn decompile(h: &dyn Held, p: &DecompileParams) -> Result<String, Failure> {
    if p.limit == Some(0) {
        return Err(Failure::asked(decompile::LIMIT_ZERO));
    }
    run(h, Need::Code(Feature::Decompile), |s| {
        let (a, entry) = s.decompile_entry(&p.address)?;
        let detail = p.detail.unwrap_or_default().into();
        let text = decompile::answer(s.program(), &a, s.overlay(), entry, detail)
            .ok_or_else(|| format!("decompilation failed at {entry:#x}"))?;
        Ok(decompile::window(
            &text,
            p.filter.as_deref(),
            p.offset,
            p.limit,
        ))
    })
}
