//! Scripts: a user's own rules over what borer recovered, in a sandbox.
//!
//! borer's analyses are general. What a user knows about one program (that
//! every function passing a string to one logger is named by that string,
//! that a table at one address lists handlers) is a few lines of script. A
//! script is Rhai, a small language embedded in pure Rust: it reads the
//! program through the functions below and proposes names and comments,
//! which a front end prints, saves as a project or applies. It cannot touch
//! a file, the network, a process or the clock (`import` and `eval` are
//! gone, `sleep` throws, and there is no such function to call), it runs
//! under an operation budget, and what it prints and proposes is kept only
//! up to fixed caps, so a pack's script from anyone is safe to run.
//!
//! What a script sees:
//!
//! * `program()`: `path`, `format`, `arch`, `bits`, `base`, `entry`.
//! * `functions()`, `functions(filter)`: a `List` of every function as a map (`entry`,
//!   `name`, `size` (the code bytes its blocks hold, not the span),
//!   `instrs`, `blocks`, `source` (`usr` for a user name, else
//!   [`NameSource::code`](crate::analysis::NameSource::code))), the filter a
//!   case-insensitive part of the name; `function(entry or name)` adds
//!   `callers` and `callees`, and is `()` for no function; `entries()`:
//!   every function's entry, in address order, as a list.
//! * `callers(entry)`, `callees(entry)`, `name(entry)`,
//!   `strings(entry)` (`at`, `text` for each string it references),
//!   `xrefs(addr)` (`from`, `kind`, `function`).
//! * `read_u8`/`read_u16`/`read_u32`/`read_u64(addr)`, `bytes(addr, n)`,
//!   `cstr(addr)`, each `()` where nothing is mapped.
//! * `find_bytes("48 8b ?? ff")`, `find_text(text)`: addresses.
//! * `decompile(entry or name)`, `disasm(addr, count)` (`at`, `bytes`,
//!   `text`), `scenario(entry or name, "a2=5")` (the function decompiled
//!   with those parameters fixed).
//! * `imports()`, `exports()` (lists of `name`, `at`), `sections()` (`name`, `at`,
//!   `size`, `r`, `w`, `x`).
//! * `hex(n)`, `args()` (the words after the script on the command line),
//!   `help()` (this list, short, for an agent), `help("query")` (the
//!   resources `query` reads: every one with an example URI from the front
//!   end, else the ones the engine answers alone) and `help(name)` (one
//!   call's line).
//! * `query(uri)`: the text of a `borer://` resource (`borer://taint/...`,
//!   `borer://classes`): any resource the front end running the script
//!   answers ([`Query`]), else the ones the engine answers on its own
//!   ([`crate::answer`]), and a throw for the rest.
//!   `rows(uri)` reads the same text as a table ([`crate::table::records`]):
//!   a map per row, keyed by the column header, a cell that reads as a
//!   number an integer.
//! * `layout(e)`, `layout(e, reg)`: the fields a function accesses or
//!   passes on through a pointer ([`render::layout_fields`]), maps of
//!   `offset`, `size` (the widest access, 0 for a field only passed on)
//!   and `addressed`.
//! * `rename(entry, name)`, `comment(addr, text)`: proposals.
//! * `list()`: an empty list, the way to collect many values: a list's
//!   `len` costs O(1) and `push` amortized O(1) at any size, an array's
//!   grow with it.
//!   A list answers every array method and operator as an array does, but
//!   `type_of` says `List`; `to_array()` gives an array.
//!
//! Native calls do not count against the operation budget, so the costly
//! ones have budgets of their own: [`DECOMPILES_MAX`] `decompile` and
//! `scenario` calls and [`QUERIES_MAX`] `query`, `rows`, `layout` and
//! `help("query")` calls per run. A call past its budget throws, naming
//! the budget.
//!
//! A pack's `[scripts] run <file>` lines run at the end of every analysis
//! the pack takes part in ([`run_pack_scripts`]): the names a script
//! proposes go on functions borer left unnamed or named by vtable slot,
//! the same rule a pack's `[names]` lines follow, so a pack can carry a
//! program's rules as well as its data.

use std::cell::{Cell, RefCell};
use std::fmt::Write as _;
use std::rc::Rc;
use std::sync::Arc;

use rhai::{Array, Blob, Dynamic, Engine, EvalAltResult, INT, Map, Scope};

use crate::analysis::{
    Analysis, Function, NameSource, Overlay, decompile, name_of, render, resolve,
};
use crate::cancel::Cancel;
use crate::isa::Isa;
use crate::program::{Feature, Program};

mod list;

/// Why a script stopped once its request was cancelled.
const CANCELLED: &str = "the request was cancelled or passed its deadline";

/// Operations a script may run before it is stopped.
pub const OPS_MAX: u64 = 200_000_000;
/// Deepest call nesting a script may reach.
const CALLS_MAX: usize = 64;
/// Most string bytes one value may hold.
///
/// Rhai counts every string inside an array or map together, so this also
/// bounds a whole listing such as `functions()`: borer's own build has
/// about 160,000 functions whose names pass 4 MiB.
const STRING_MAX: usize = 1 << 26;
/// Most elements in one array or blob a script may build.
const ARRAY_MAX: usize = 1 << 21;
/// Most entries the maps of one value may hold together.
///
/// Rhai counts every map inside an array together, so this also bounds a
/// whole listing such as `functions()`, a map a function: at an array's
/// bound it held 349,525 functions of six entries each, which borer's own
/// build passed. Eight entries a row leave the rows the bound a listing
/// meets.
const MAP_MAX: usize = ARRAY_MAX * 8;
/// Most bytes one `bytes` call reads.
const BYTES_MAX: usize = 1 << 20;
/// Most instructions one `disasm` call decodes.
const DISASM_MAX: usize = 4096;
/// Shortest text read as a string a function references.
const STRING_MIN: usize = 4;
/// Longest text read as a string a function references.
const STRING_CAP: usize = 512;
/// Most `decompile` and `scenario` calls one run may make.
pub const DECOMPILES_MAX: u32 = 2_000;
/// Most `query`, `rows`, `layout` and `help("query")` calls one run may
/// make.
pub const QUERIES_MAX: u32 = 200;
/// Most printed lines a run keeps, and so [`run_tsv`] shows; the rest are
/// counted ([`ScriptRun::printed`]).
const PRINTED_SHOWN: usize = 500;
/// Longest printed line a run keeps, in characters; a longer one is cut.
const LINE_KEPT_MAX: usize = 4096;
/// Most proposals [`run_tsv`] lists.
const PROPOSALS_SHOWN: usize = 500;
/// Most names and comments together a run keeps; the rest are counted
/// ([`ScriptRun::dropped`]), so a script proposing in a loop cannot exhaust
/// memory before its operation budget stops it.
const PROPOSALS_MAX: usize = 100_000;
/// Longest name or comment a run keeps, in characters; no listing row shows
/// more.
const PROPOSAL_TEXT_MAX: usize = 1024;

/// Most names a refused `query` suggests.
const NEAREST_SHOWN: usize = 3;

/// Says that the engine alone does not answer a URI, with the names it
/// answers nearest the one asked.
///
/// # Arguments
///
/// * `uri` - The URI as the script wrote it.
fn unanswered(uri: &str) -> String {
    let name = crate::answer::split(uri).map_or(uri, |(n, _)| n);
    let near = crate::text::nearest(name, crate::answer::names(), NEAREST_SHOWN);
    let near = if near.is_empty() {
        "no resource it answers is near it".to_owned()
    } else {
        let uris: Vec<String> = near.iter().map(|n| format!("borer://{n}")).collect();
        format!("nearest: {}", uris.join(", "))
    };
    format!(
        "query is not available here: the engine alone does not answer {}; {near}; help(\"query\") lists what it answers",
        crate::text::one_line(uri)
    )
}

/// What `help()` returns: every function a script can call, one line each,
/// for an agent that has the tool's short description and nothing else.
const HELP: &str = "\
functions() / functions(filter): a List of maps of entry, name, size (code bytes its blocks hold), instrs, blocks, source (usr for a user name, else sym, sig, pack, lib, ...; - for none); entries(): every function's entry, a List in address order
list(): an empty List, for many values: an array's push and len cost its size, a List's len costs O(1) and push amortized O(1), but the first change after a copy (let b = a) copies it, as does a method given a closure on a copy (let gs = fs; gs.filter(...)), and rows[k] hands out a copy of the row, so rows[k].push(x) costs the row's length; a List, as functions(), entries(), imports(), exports() return, answers every array method and ==, !=, +, +=, [i] = as an array does (with an array on the left, acc += imports() pushes the List as one value, as acc += 5 does; acc.append(imports()) adds its values), takes a function as Fn(\"name\") or a closure, never its name as a string, holds no closure that captures a variable, nests at most 32 deep; the Lists of one run hold at most 134217728 cells plus one List's record (about 16 bytes of heap each: a value, a slot, a string's box, a map's box and nodes) and 64 MiB of string storage (a string counts at its capacity) together, and their text, printed alone or inside arrays and maps, comes to at most 256 MiB a run (the arrays and maps around them, and text with no List, held only by Rhai's 64 MiB string limit): past a cap, to_string, to_debug, interpolation (`${l}`) and string + cut the text to end in …[text cut: why] (the marker allowed past the 256 MiB and counted), while print, debug and to_json fail; arrays and maps print through the same writer, so past 64 MiB to_string, to_debug and interpolation cut them too where Rhai fails, and a List, array or map nested past 32 levels prints as [...] or #{...} with no marker; type_of says List, to_array() gives an array; curry is disabled
function(entry or name): one function's map plus callers, callees; () when none
callers(e), callees(e): entries; name(e): the name in force
strings(e): strings a function references, maps of at, text
xrefs(addr): references to an address, maps of from, kind, function
read_u8/read_u16/read_u32/read_u64(addr), bytes(addr, n), cstr(addr): () where unmapped
find_bytes(\"48 8b ?? ff\"), find_text(text): addresses
decompile(e), scenario(e, \"a2=5\"): pseudo-C text; 2000 calls per run
disasm(addr, n): maps of at, bytes, text
imports(), exports(): Lists of maps of name, at; sections(): name, at, size, r, w, x
program(): path, format, arch, bits, base, entry
query(uri): text of a borer:// resource help(\"query\") lists, e.g. query(\"borer://calls/CreateFileA\"); !offset=N!limit=N page a listing
rows(uri): the resource's table, a map per row keyed by its column header (else one key, text), numbers as integers
layout(e), layout(e, reg): fields through a pointer (reg, else the first argument), maps of offset, size, addressed
query, rows, layout and help(\"query\"): 200 calls per run together
hex(n), args(), print(x), help(\"query\"): the resources query reads, help(\"name\"): one call's line
rename(e, name), comment(addr, text): proposals, applied only with dry_run=false
example: for f in functions(\"crypt\") { if callers(f.entry).len > 3 { print(`${hex(f.entry)} ${f.name}`); } }";

/// Answers a script's `query(uri)` with the resource's text, or the
/// resource's error.
pub type Query = Rc<dyn Fn(&str) -> Result<String, String>>;

/// What a script printed and proposed.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ScriptRun {
    /// The first [`PRINTED_SHOWN`] lines it printed, a `print` of several
    /// lines counted as that many, each cut at [`LINE_KEPT_MAX`]
    /// characters.
    pub output: Vec<String>,
    /// Every line it printed, kept or not.
    pub printed: usize,
    /// The names it proposed, in the order it proposed them.
    pub names: Vec<(u64, String)>,
    /// The comments it proposed.
    pub comments: Vec<(u64, String)>,
    /// Names and comments it proposed past [`PROPOSALS_MAX`] or longer than
    /// [`PROPOSAL_TEXT_MAX`], counted and not kept.
    pub dropped: usize,
    /// Operations it ran.
    pub operations: u64,
    /// Its error, with the line, when it failed; what it printed and
    /// proposed before that stays above.
    pub error: Option<String>,
}

/// What one pack script did at the end of an analysis.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct PackScript {
    /// The pack that runs it.
    pub pack: String,
    /// The script's file, as the pack's reader showed it.
    pub file: String,
    /// Functions it named.
    pub named: usize,
    /// Names it proposed for functions the program or an earlier rule
    /// already names, which stay.
    pub kept: usize,
    /// Comments it proposed, which an analysis does not hold.
    pub comments: usize,
    /// What it printed.
    pub output: Vec<String>,
    /// Operations it ran.
    pub operations: u64,
    /// Its error, when it failed; names it proposed before failing stay
    /// unapplied.
    pub error: Option<String>,
}

/// What a script's functions read, shared by every registered function.
struct Host {
    /// The loaded image.
    program: Arc<Program>,
    /// What borer recovered.
    analysis: Arc<Analysis>,
    /// The names in force.
    overlay: Arc<Overlay>,
    /// What the script printed and proposed so far.
    run: RefCell<ScriptRun>,
    /// The words after the script on the command line.
    args: Vec<String>,
    /// Who answers `query`, `None` where the engine answers alone.
    query: Option<Query>,
    /// `decompile` and `scenario` calls made so far.
    decompiles: Cell<u32>,
    /// `query` calls made so far.
    queries: Cell<u32>,
    /// What every list of the run holds together ([`list`]).
    lists: Rc<list::Ledger>,
}

/// An address as a script's integer; one above `i64::MAX` wraps, and
/// [`addr`] undoes it.
///
/// # Arguments
///
/// * `v` - The address.
fn int(v: u64) -> INT {
    v.cast_signed()
}

/// A script's integer as an address.
///
/// # Arguments
///
/// * `v` - The integer.
fn addr(v: INT) -> u64 {
    v.cast_unsigned()
}

/// A count as a script's integer.
///
/// # Arguments
///
/// * `n` - The count.
fn count(n: usize) -> INT {
    INT::try_from(n).unwrap_or(INT::MAX)
}

/// A map from keys and values.
///
/// # Arguments
///
/// * `pairs` - The keys and values.
fn map(pairs: Vec<(&str, Dynamic)>) -> Dynamic {
    let m: Map = pairs.into_iter().map(|(k, v)| (k.into(), v)).collect();
    Dynamic::from_map(m)
}

/// A list of addresses as a script's array.
///
/// # Arguments
///
/// * `list` - The addresses.
fn addrs(list: impl IntoIterator<Item = u64>) -> Array {
    list.into_iter()
        .map(|v| Dynamic::from_int(int(v)))
        .collect()
}

/// A table cell as a script's value: an integer when it reads as one
/// (decimal, or hex after `0x`, either with a leading `-`), else its text.
///
/// # Arguments
///
/// * `text` - The cell.
fn cell(text: &str) -> Dynamic {
    let (negative, digits) = text
        .strip_prefix('-')
        .map_or((false, text), |rest| (true, rest));
    let value = if let Some(hex) = digits.strip_prefix("0x") {
        u64::from_str_radix(hex, 16).ok().map(int)
    } else if !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit()) {
        digits.parse::<INT>().ok()
    } else {
        None
    };
    value.map_or_else(
        || text.into(),
        |v| Dynamic::from_int(if negative { v.wrapping_neg() } else { v }),
    )
}

/// Whether a function's map carries its call edges.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Edges {
    /// Only the function's own facts, for a list.
    Omitted,
    /// `callers` and `callees` too, for one function.
    Included,
}

impl Host {
    /// A function as a script's map, with its callers and callees when
    /// asked.
    ///
    /// # Arguments
    ///
    /// * `f` - The function.
    /// * `edges` - Whether `callers` and `callees` are in the map.
    fn function_map(&self, f: &Function, edges: Edges) -> Dynamic {
        let row = render::FunctionRow::of(&self.analysis, &self.overlay, f);
        let mut pairs = vec![
            ("entry", Dynamic::from_int(int(row.entry))),
            ("name", row.name.into()),
            ("size", Dynamic::from_int(int(row.size))),
            ("instrs", Dynamic::from_int(count(row.instrs))),
            ("blocks", Dynamic::from_int(count(row.blocks))),
            ("source", row.src.code().into()),
        ];
        if edges == Edges::Included {
            pairs.push(("callers", Dynamic::from_array(addrs(f.callers.clone()))));
            pairs.push(("callees", Dynamic::from_array(addrs(f.callees.clone()))));
        }
        map(pairs)
    }

    /// The entry a script's argument names: an integer is an address, text
    /// is an address, `sub_` name or function name.
    ///
    /// # Arguments
    ///
    /// * `target` - The argument.
    fn entry_of(&self, target: &Dynamic) -> Option<u64> {
        if let Ok(v) = target.as_int() {
            return Some(addr(v));
        }
        let text = target.clone().into_immutable_string().ok()?;
        resolve(&self.program, &self.analysis, &self.overlay, &text).ok()
    }

    /// Records what one `print` printed, a line at a time: each kept, cut
    /// to [`LINE_KEPT_MAX`] characters, while fewer than [`PRINTED_SHOWN`]
    /// are kept, and counted always. A print of several lines (a table a
    /// `query` returned, `help("query")`) counts as that many, where it
    /// was one line cut short at the cap.
    ///
    /// # Arguments
    ///
    /// * `text` - What the script printed, a final newline dropped.
    fn printed(&self, text: &str) {
        let mut run = self.run.borrow_mut();
        for line in text.strip_suffix('\n').unwrap_or(text).split('\n') {
            run.printed += 1;
            if run.output.len() < PRINTED_SHOWN {
                let kept = match line.char_indices().nth(LINE_KEPT_MAX) {
                    Some((cut, _)) => {
                        format!("{} ... (cut at {LINE_KEPT_MAX} characters)", &line[..cut])
                    }
                    None => line.to_owned(),
                };
                run.output.push(kept);
            }
        }
    }

    /// Keeps a proposed name or comment, or counts it as dropped when the
    /// run already keeps [`PROPOSALS_MAX`] or the text is longer than
    /// [`PROPOSAL_TEXT_MAX`] characters.
    ///
    /// # Arguments
    ///
    /// * `at` - The address it is for.
    /// * `text` - The name or comment.
    /// * `comment` - Whether it is a comment rather than a name.
    fn propose(&self, at: u64, text: String, comment: bool) {
        let mut run = self.run.borrow_mut();
        if run.names.len() + run.comments.len() >= PROPOSALS_MAX
            || text.chars().count() > PROPOSAL_TEXT_MAX
        {
            run.dropped += 1;
        } else if comment {
            run.comments.push((at, text));
        } else {
            run.names.push((at, text));
        }
    }

    /// Counts one call against a budget, or refuses it once the budget is
    /// spent.
    ///
    /// # Arguments
    ///
    /// * `used` - The calls made so far.
    /// * `max` - The budget.
    /// * `what` - The calls the budget is for, as the error names them.
    ///
    /// # Errors
    ///
    /// When `max` calls were already made.
    fn spend(used: &Cell<u32>, max: u32, what: &str) -> Result<(), Box<EvalAltResult>> {
        if used.get() >= max {
            return Err(format!("{what} budget spent: {max} calls per run").into());
        }
        used.set(used.get() + 1);
        Ok(())
    }

    /// Asks the front end for a resource's text, against the query budget;
    /// with no front end, the engine answers the resources it answers on
    /// its own ([`crate::answer::read`]), so a script run from the CLI or
    /// the app queries those as one run from the MCP server does.
    ///
    /// # Arguments
    ///
    /// * `uri` - The resource.
    ///
    /// # Errors
    ///
    /// When the budget is spent, the front end refuses the URI, or with no
    /// front end the engine does not answer the resource or refuses it.
    fn ask(&self, uri: &str) -> Result<String, Box<EvalAltResult>> {
        Host::spend(&self.queries, QUERIES_MAX, "query")?;
        if let Some(answer) = &self.query {
            return answer(uri).map_err(Into::into);
        }
        crate::answer::ask(&self.program, &self.analysis, &self.overlay, uri)
            .unwrap_or_else(|| Err(unanswered(uri)))
            .map_err(Into::into)
    }

    /// Lists the resources `query` reads, against the query budget: the
    /// front end's `borer://help`, or with no front end the ones the engine
    /// answers alone.
    ///
    /// # Errors
    ///
    /// When the budget is spent or the front end refuses.
    fn resources(&self) -> Result<String, Box<EvalAltResult>> {
        if self.query.is_some() {
            return self.ask("borer://help");
        }
        Host::spend(&self.queries, QUERIES_MAX, "query")?;
        let uris: Vec<String> = crate::answer::names()
            .map(|n| format!("borer://{n}"))
            .collect();
        Ok(format!(
            "# {} resources a script reads with no MCP server; one that takes an argument takes it after a /, as borer://emulate/0x1000\n{}\n",
            uris.len(),
            uris.join("\n")
        ))
    }

    /// The fields a function accesses or passes on through a pointer, as a
    /// script's maps by offset, against the query budget.
    ///
    /// # Arguments
    ///
    /// * `target` - The function: an entry or a name.
    /// * `register` - The register holding the pointer; `None` for the
    ///   first argument's.
    ///
    /// # Errors
    ///
    /// When the budget is spent, the target names no function, or the
    /// layout is refused ([`render::layout_fields`]).
    fn layout(
        &self,
        target: &Dynamic,
        register: Option<&str>,
    ) -> Result<Array, Box<EvalAltResult>> {
        Host::spend(&self.queries, QUERIES_MAX, "query")?;
        let entry = self
            .entry_of(target)
            .ok_or_else(|| format!("layout: {target} names no function"))?;
        let spec = match register {
            Some(r) => format!("{entry:#x},{r}"),
            None => format!("{entry:#x}"),
        };
        let found = render::layout_fields(&self.program, &self.analysis, &self.overlay, &spec)?;
        let mut fields: Vec<(i64, u32)> = found.widths.into_iter().collect();
        fields.extend(found.addressed.into_iter().map(|at| (at, 0)));
        fields.sort_unstable();
        Ok(fields
            .into_iter()
            .map(|(offset, size)| {
                map(vec![
                    ("offset", Dynamic::from_int(offset)),
                    ("size", Dynamic::from_int(INT::from(size))),
                    ("addressed", (size == 0).into()),
                ])
            })
            .collect())
    }

    /// Reads `N` bytes at an address as a little-endian integer.
    ///
    /// # Arguments
    ///
    /// * `at` - The address.
    fn read<const N: usize>(&self, at: INT) -> Dynamic {
        let Some(raw) = self.program.read_va(addr(at), N) else {
            return Dynamic::UNIT;
        };
        let mut buf = [0u8; 8];
        for (d, s) in buf.iter_mut().zip(raw) {
            *d = *s;
        }
        Dynamic::from_int(int(u64::from_le_bytes(buf)))
    }
}

/// Runs a script over a program, with no `query`.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `analysis` - What borer recovered.
/// * `overlay` - The names in force.
/// * `code` - The script.
/// * `args` - The words after the script on the command line.
///
/// # Returns
///
/// What the script printed and proposed.
///
/// # Errors
///
/// The script's own error, with its line, when it does not parse, calls
/// what does not exist, fails, or runs past one of its budgets.
pub fn run(
    program: Arc<Program>,
    analysis: Arc<Analysis>,
    overlay: Arc<Overlay>,
    code: &str,
    args: &[String],
) -> Result<ScriptRun, String> {
    let done = run_with(program, analysis, overlay, code, args, None);
    match done.error {
        Some(e) => Err(e),
        None => Ok(done),
    }
}

/// Runs a script over a program, answering its `query` calls with `query`.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `analysis` - What borer recovered.
/// * `overlay` - The names in force.
/// * `code` - The script.
/// * `args` - The words after the script on the command line.
/// * `query` - Who answers `query(uri)`; `None` leaves it to the engine
///   ([`crate::answer::read`]).
///
/// # Returns
///
/// What the script printed and proposed, and its error when it failed
/// ([`ScriptRun::error`]).
#[must_use]
pub fn run_with(
    program: Arc<Program>,
    analysis: Arc<Analysis>,
    overlay: Arc<Overlay>,
    code: &str,
    args: &[String],
    query: Option<Query>,
) -> ScriptRun {
    let host = Rc::new(Host {
        program,
        analysis,
        overlay,
        run: RefCell::new(ScriptRun::default()),
        args: args.to_vec(),
        query,
        decompiles: Cell::new(0),
        queries: Cell::new(0),
        lists: Rc::default(),
    });
    let ops = Rc::new(Cell::new(0u64));
    let mut engine = Engine::new();
    engine
        .set_max_operations(OPS_MAX)
        .set_max_call_levels(CALLS_MAX)
        .set_max_string_size(STRING_MAX)
        .set_max_array_size(ARRAY_MAX)
        .set_max_map_size(MAP_MAX);
    engine.disable_symbol("eval");
    engine.disable_symbol("curry");
    let h = Rc::clone(&host);
    engine.on_print(move |s| h.printed(s));
    let h = Rc::clone(&host);
    engine.on_debug(move |s, _, _| h.printed(s));
    let seen = Rc::clone(&ops);
    let flag = Cancel::current();
    engine.on_progress(move |n| {
        seen.set(n);
        flag.as_ref()
            .filter(|f| f.is_raised())
            .map(|_| Dynamic::from(CANCELLED))
    });
    register(&mut engine, &host);
    let result = engine.run_with_scope(&mut Scope::new(), code);
    drop(engine);
    let mut out = host.run.borrow().clone();
    out.operations = ops.get();
    out.error = result.err().map(|e| match *e {
        EvalAltResult::ErrorTerminated(why, at) => format!("{why} ({at})"),
        other => other.to_string(),
    });
    out
}

/// Returns the addresses of a masked byte pattern's first page of hits,
/// for a script's `find_bytes`.
///
/// # Arguments
///
/// * `program` - The program.
/// * `pattern` - The pattern, as [`crate::search::parse_masked`] reads it.
///
/// # Errors
///
/// When the pattern does not read, or the request's deadline passes.
fn find_bytes(program: &Program, pattern: &str) -> Result<Array, Box<EvalAltResult>> {
    let pattern =
        crate::search::parse_masked(pattern).map_err(|why| format!("find_bytes: {why}"))?;
    let hits = crate::search::find(program, crate::search::form::Needle::Bytes(&pattern), 0)?;
    Ok(addrs(hits.hits.iter().filter_map(|hit| hit.va)))
}

/// Returns the addresses of a text's first page of hits, for a script's
/// `find_text`; none for an empty text.
///
/// # Arguments
///
/// * `program` - The program.
/// * `text` - The text, ASCII case folded, as UTF-8 and as UTF-16LE.
///
/// # Errors
///
/// When the request's deadline passes.
fn find_text(program: &Program, text: &str) -> Result<Array, Box<EvalAltResult>> {
    let Some(text) = crate::search::spec::Text::new(text) else {
        return Ok(Array::new());
    };
    let hits = crate::search::find(program, crate::search::form::Needle::Text(&text), 0)?;
    Ok(addrs(hits.hits.iter().filter_map(|hit| hit.va)))
}

/// Registers every function a script can call.
///
/// # Arguments
///
/// * `engine` - The engine.
/// * `host` - What the functions read and where proposals go.
fn register(engine: &mut Engine, host: &Rc<Host>) {
    let h = Rc::clone(host);
    engine.register_fn("program", move || {
        let p = &h.program;
        map(vec![
            ("path", p.path.display().to_string().into()),
            ("format", format!("{:?}", p.format).into()),
            ("arch", p.arch.name().into()),
            (
                "bits",
                Dynamic::from_int(INT::from(p.arch.isa().map_or(0, Isa::bits))),
            ),
            ("base", Dynamic::from_int(int(p.image_base))),
            (
                "entry",
                p.entry.map_or(Dynamic::UNIT, |e| Dynamic::from_int(int(e))),
            ),
        ])
    });
    list::register(engine, host);
    let h = Rc::clone(host);
    engine.register_fn("function", move |target: Dynamic| {
        h.entry_of(&target)
            .and_then(|e| h.analysis.function(e))
            .map_or(Dynamic::UNIT, |f| h.function_map(f, Edges::Included))
    });
    let h = Rc::clone(host);
    engine.register_fn("callers", move |entry: INT| -> Array {
        h.analysis
            .function(addr(entry))
            .map_or_else(Array::new, |f| addrs(f.callers.clone()))
    });
    let h = Rc::clone(host);
    engine.register_fn("callees", move |entry: INT| -> Array {
        h.analysis
            .function(addr(entry))
            .map_or_else(Array::new, |f| addrs(f.callees.clone()))
    });
    let h = Rc::clone(host);
    engine.register_fn("name", move |entry: INT| {
        name_of(&h.analysis, &h.overlay, addr(entry))
    });
    let h = Rc::clone(host);
    engine.register_fn("strings", move |entry: INT| -> Array {
        let Some(refs) = h.analysis.refs_by_function.get(&addr(entry)) else {
            return Array::new();
        };
        refs.iter()
            .filter_map(|&(target, _)| {
                let (_, text) =
                    crate::strings::cstr_at(&h.program, target, STRING_MIN, STRING_CAP)?;
                Some(map(vec![
                    ("at", Dynamic::from_int(int(target))),
                    ("text", text.into()),
                ]))
            })
            .collect()
    });
    let h = Rc::clone(host);
    engine.register_fn("xrefs", move |at: INT| -> Array {
        h.analysis
            .xrefs
            .get(&addr(at))
            .map_or_else(Array::new, |sites| {
                sites
                    .iter()
                    .map(|s| {
                        map(vec![
                            ("from", Dynamic::from_int(int(s.va))),
                            ("kind", s.kind.word().into()),
                            (
                                "function",
                                s.from_entry
                                    .map_or(Dynamic::UNIT, |e| Dynamic::from_int(int(e))),
                            ),
                        ])
                    })
                    .collect()
            })
    });
    let h = Rc::clone(host);
    engine.register_fn("read_u8", move |at: INT| h.read::<1>(at));
    let h = Rc::clone(host);
    engine.register_fn("read_u16", move |at: INT| h.read::<2>(at));
    let h = Rc::clone(host);
    engine.register_fn("read_u32", move |at: INT| h.read::<4>(at));
    let h = Rc::clone(host);
    engine.register_fn("read_u64", move |at: INT| h.read::<8>(at));
    let h = Rc::clone(host);
    engine.register_fn("bytes", move |at: INT, n: INT| -> Blob {
        let n = usize::try_from(n).unwrap_or(0).min(BYTES_MAX);
        h.program
            .read_va_upto(addr(at), n)
            .map_or_else(Blob::new, <[u8]>::to_vec)
    });
    let h = Rc::clone(host);
    engine.register_fn("cstr", move |at: INT| {
        crate::strings::cstr_at(&h.program, addr(at), 1, STRING_CAP)
            .map_or(Dynamic::UNIT, |(_, text)| text.into())
    });
    let h = Rc::clone(host);
    engine.register_fn("find_bytes", move |pattern: &str| {
        find_bytes(&h.program, pattern)
    });
    let h = Rc::clone(host);
    engine.register_fn("find_text", move |text: &str| find_text(&h.program, text));
    let h = Rc::clone(host);
    engine.register_fn(
        "decompile",
        move |target: Dynamic| -> Result<Dynamic, Box<EvalAltResult>> {
            Host::spend(&h.decompiles, DECOMPILES_MAX, "decompile")?;
            Ok(h.entry_of(&target)
                .and_then(|e| decompile::decompile(&h.program, &h.analysis, &h.overlay, e))
                .map_or(Dynamic::UNIT, Dynamic::from))
        },
    );
    let h = Rc::clone(host);
    engine.register_fn(
        "scenario",
        move |target: Dynamic, spec: &str| -> Result<Dynamic, Box<EvalAltResult>> {
            Host::spend(&h.decompiles, DECOMPILES_MAX, "decompile")?;
            let Ok(assume) = decompile::parse_scenario(spec) else {
                return Ok(Dynamic::UNIT);
            };
            Ok(h.entry_of(&target)
                .and_then(|e| {
                    decompile::decompile_scenario(&h.program, &h.analysis, &h.overlay, e, &assume)
                })
                .map_or(Dynamic::UNIT, Dynamic::from))
        },
    );
    let h = Rc::clone(host);
    engine.register_fn(
        "query",
        move |uri: &str| -> Result<String, Box<EvalAltResult>> { h.ask(uri) },
    );
    let h = Rc::clone(host);
    engine.register_fn(
        "rows",
        move |uri: &str| -> Result<Array, Box<EvalAltResult>> {
            Ok(crate::table::records(&h.ask(uri)?)
                .into_iter()
                .map(|record| {
                    let m: Map = record
                        .into_iter()
                        .map(|(column, text)| (column.into(), cell(&text)))
                        .collect();
                    Dynamic::from_map(m)
                })
                .collect())
        },
    );
    let h = Rc::clone(host);
    engine.register_fn(
        "layout",
        move |target: Dynamic| -> Result<Array, Box<EvalAltResult>> { h.layout(&target, None) },
    );
    let h = Rc::clone(host);
    engine.register_fn(
        "layout",
        move |target: Dynamic, register: &str| -> Result<Array, Box<EvalAltResult>> {
            h.layout(&target, Some(register))
        },
    );
    let h = Rc::clone(host);
    engine.register_fn("disasm", move |at: INT, n: INT| -> Array {
        let Ok(isa) = h.program.isa_for(Feature::Disasm) else {
            return Array::new();
        };
        let n = usize::try_from(n).unwrap_or(0).min(DISASM_MAX);
        let Some(code) = h.program.read_va_upto(addr(at), n.saturating_mul(15)) else {
            return Array::new();
        };
        crate::disasm::disassemble_program(&h.program, code, addr(at), isa, n)
            .into_iter()
            .map(|l| {
                let hex: String = l.bytes.iter().map(|b| format!("{b:02x}")).collect();
                map(vec![
                    ("at", Dynamic::from_int(int(l.va))),
                    ("bytes", hex.into()),
                    ("text", l.text.into()),
                ])
            })
            .collect()
    });
    let h = Rc::clone(host);
    engine.register_fn("sections", move || -> Array {
        h.program
            .sections
            .iter()
            .map(|s| {
                map(vec![
                    ("name", s.name.clone().into()),
                    ("at", Dynamic::from_int(int(s.va.0))),
                    ("size", Dynamic::from_int(int(s.vsize))),
                    ("r", s.readable.into()),
                    ("w", s.writable.into()),
                    ("x", s.executable.into()),
                ])
            })
            .collect()
    });
    engine.register_fn("hex", |v: INT| format!("{:#x}", addr(v)));
    engine.register_fn("help", || -> String { HELP.to_owned() });
    let h = Rc::clone(host);
    engine.register_fn(
        "help",
        move |topic: &str| -> Result<String, Box<EvalAltResult>> {
            if topic == "query" {
                return h.resources();
            }
            let call = format!("{topic}(");
            let lines: Vec<&str> = HELP.lines().filter(|l| l.contains(&call)).collect();
            Ok(if lines.is_empty() {
                format!("no call {topic}; help() lists the calls, help(\"query\") every resource")
            } else {
                lines.join("\n")
            })
        },
    );
    let h = Rc::clone(host);
    engine.register_fn("args", move || -> Array {
        h.args.iter().map(|a| a.clone().into()).collect()
    });
    let h = Rc::clone(host);
    engine.register_fn("rename", move |entry: INT, name: &str| {
        let name = name.trim();
        if !name.is_empty() && !name.contains(['\t', '\n', '\r']) {
            h.propose(addr(entry), name.to_owned(), false);
        }
    });
    let h = Rc::clone(host);
    engine.register_fn("comment", move |at: INT, text: &str| {
        let text = text.replace(['\t', '\n', '\r'], " ");
        if !text.trim().is_empty() {
            h.propose(addr(at), text, true);
        }
    });
    let no_clock = || -> Result<(), Box<EvalAltResult>> {
        Err("sleep is not available: a script has no clock".into())
    };
    engine.register_fn("sleep", move |_: INT| no_clock());
    engine.register_fn("sleep", move |_: rhai::FLOAT| no_clock());
}

/// Runs every pack script over an analysis and names what they propose.
///
/// Each script sees the analysis as it stands, pack names included, and
/// the ones before it have not yet named anything, so their order does not
/// change what any of them sees. A name goes on a function borer left
/// unnamed or named by vtable slot, the first script's first; a failing
/// script names nothing and its error is kept. When a name goes on, the
/// results the scripts built while they ran, the name index among them,
/// are let go of: they read the names from before. A pack script's
/// `query` throws: it runs inside the analysis, under no request's
/// deadline, so one that queried the costly resources could run without
/// end.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `analysis` - The analysis, with its packs.
///
/// # Returns
///
/// The analysis, named, with a [`PackScript`] per script.
#[must_use]
pub fn run_pack_scripts(program: &Program, analysis: Analysis) -> Analysis {
    let scripts: Vec<(String, String, String)> = analysis
        .packs
        .packs
        .iter()
        .flat_map(|p| {
            p.scripts
                .iter()
                .map(|(file, code)| (p.name.clone(), file.clone(), code.clone()))
        })
        .collect();
    if scripts.is_empty() {
        return analysis;
    }
    let program = Arc::new(program.clone());
    let shared = Arc::new(analysis);
    let runs: Vec<(PackScript, Vec<(u64, String)>)> = scripts
        .into_iter()
        .map(|(pack, file, code)| {
            let refuse: Query = Rc::new(|uri: &str| {
                Err(format!(
                    "query is not available in a pack script: it runs inside the analysis, before any resource answers; {} is for a script run on the loaded program",
                    crate::text::one_line(uri)
                ))
            });
            let ran = run_with(
                Arc::clone(&program),
                Arc::clone(&shared),
                Arc::default(),
                &code,
                &[],
                Some(refuse),
            );
            let result = match ran.error.clone() {
                None => Ok(ran),
                Some(e) => Err(e),
            };
            let mut report = PackScript {
                pack,
                file,
                ..PackScript::default()
            };
            match result {
                Ok(done) => {
                    report.comments = done.comments.len();
                    report.output = done.output;
                    report.operations = done.operations;
                    (report, done.names)
                }
                Err(e) => {
                    report.error = Some(e);
                    (report, Vec::new())
                }
            }
        })
        .collect();
    let Some(mut analysis) = Arc::into_inner(shared) else {
        return Analysis::default();
    };
    let mut renamed = false;
    for (mut report, names) in runs {
        for (entry, name) in names {
            let Some(f) = analysis.function_mut(entry) else {
                continue;
            };
            if matches!(
                f.name_source,
                NameSource::None | NameSource::Slot | NameSource::Constants | NameSource::Trace
            ) {
                f.name = Some(name);
                f.name_inferred = false;
                f.name_source = NameSource::Pack;
                report.named += 1;
                renamed = true;
            } else {
                report.kept += 1;
            }
        }
        analysis.pack_scripts.push(report);
    }
    if renamed {
        analysis.derived.forget_all();
    }
    analysis
}

/// What the pack scripts did, as a `#` summary and a row per script;
/// empty when no pack runs one.
///
/// # Arguments
///
/// * `scripts` - What [`run_pack_scripts`] recorded.
#[must_use]
pub fn pack_scripts_tsv(scripts: &[PackScript]) -> String {
    if scripts.is_empty() {
        return String::new();
    }
    let named: usize = scripts.iter().map(|s| s.named).sum();
    let failed = scripts.iter().filter(|s| s.error.is_some()).count();
    let mut out = format!(
        "# pack scripts: {} ran, {failed} failed, {named} functions named\n",
        scripts.len()
    );
    out.push_str("pack\tscript\tnamed\tkept\tcomments\toperations\tresult\n");
    for s in scripts {
        let result = s.error.as_deref().map_or_else(
            || s.output.last().cloned().unwrap_or_else(|| "ok".to_owned()),
            |e| format!("failed: {}", e.replace(['\t', '\n'], " ")),
        );
        let _ = writeln!(
            out,
            "{}\t{}\t{}\t{}\t{}\t{}\t{result}",
            s.pack, s.file, s.named, s.kept, s.comments, s.operations
        );
    }
    out
}

/// What a script printed, its error if it failed, then its proposals as a
/// table: a `#` summary and a row per name or comment.
///
/// The first [`PRINTED_SHOWN`] printed lines and [`PROPOSALS_SHOWN`]
/// proposals are shown, each with a `# showing N of M` line when there
/// were more, so a script that prints per function still fits an answer.
///
/// # Arguments
///
/// * `run` - The run.
#[must_use]
pub fn run_tsv(run: &ScriptRun) -> String {
    let mut out = String::new();
    for line in &run.output {
        let _ = writeln!(out, "{line}");
    }
    if run.printed > run.output.len() {
        let _ = writeln!(
            out,
            "# showing {} of {} printed lines; print less, or filter in the script",
            run.output.len(),
            run.printed
        );
    }
    if let Some(e) = &run.error {
        let _ = writeln!(out, "# script failed: {}", e.replace('\n', " "));
    }
    let _ = writeln!(
        out,
        "# script: {} names and {} comments proposed, {} operations",
        run.names.len(),
        run.comments.len(),
        run.operations
    );
    let proposals = run.names.len() + run.comments.len();
    if proposals > 0 {
        out.push_str("what\tat\ttext\n");
        let names = run.names.iter().map(|(at, t)| ("name", at, t));
        let comments = run.comments.iter().map(|(at, t)| ("comment", at, t));
        for (what, at, text) in names.chain(comments).take(PROPOSALS_SHOWN) {
            let _ = writeln!(out, "{what}\t{at:#x}\t{text}");
        }
        if proposals > PROPOSALS_SHOWN {
            let _ = writeln!(out, "# showing {PROPOSALS_SHOWN} of {proposals} proposals");
        }
    }
    if run.dropped > 0 {
        let _ = writeln!(
            out,
            "# {} proposals dropped: longer than {PROPOSAL_TEXT_MAX} characters, or past the {PROPOSALS_MAX} a run keeps",
            run.dropped
        );
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A caller at `0x1000` and the function it calls at `0x1010`, which
    /// loads the string `"Mine::Thing"` at `0x1040`.
    fn fixture() -> (Arc<Program>, Arc<Analysis>) {
        let mut code = vec![0x48, 0x83, 0xec, 0x28]; // ASM: sub rsp, 0x28
        code.extend([0xe8, 0x07, 0x00, 0x00, 0x00]); // ASM: call 0x1010
        code.extend([0x48, 0x83, 0xc4, 0x28, 0xc3]); // ASM: add rsp, 0x28; ret
        code.resize(0x10, 0xcc);
        code.extend([0x48, 0x8d, 0x05, 0x29, 0x00, 0x00, 0x00]); // ASM: lea rax, [rip+0x29] (0x1040)
        code.push(0xc3); // ASM: ret
        code.resize(0x40, 0xcc);
        code.extend(b"Mine::Thing\0");
        let p = Program::raw_x64(&code);
        let a = Analysis::compute(&p);
        (Arc::new(p), Arc::new(a))
    }

    /// Runs a script over the fixture.
    ///
    /// # Arguments
    ///
    /// * `code` - The script.
    ///
    /// # Errors
    ///
    /// The script's error.
    fn go(code: &str) -> Result<ScriptRun, String> {
        let (p, a) = fixture();
        run(p, a, Arc::default(), code, &["x".to_owned()])
    }

    /// A script stops at its next operation once its request is cancelled.
    ///
    /// # Panics
    ///
    /// When the loop runs on to its end.
    #[test]
    fn a_cancelled_script_stops() {
        let flag = Cancel::new();
        flag.raise();
        let run = flag.within(|| go("let n = 0; for i in 0..100000 { n += 1; } print(n);"));
        assert_eq!(
            run.map(|r| r.output),
            Err("the request was cancelled or passed its deadline (line 1, position 1)".to_owned())
        );
    }

    /// A script walks the functions, reads what one references and
    /// proposes a name from it.
    ///
    /// # Panics
    ///
    /// When the script's output or proposals differ.
    #[test]
    fn a_script_names_a_function_by_its_string() {
        let run = go(r#"
            for f in functions() {
                for s in strings(f.entry) {
                    if s.text.contains("::") && f.name.starts_with("sub_") {
                        rename(f.entry, s.text);
                        print(`${hex(f.entry)} ${s.text}`);
                    }
                }
            }
            let f = function("sub_1000");
            print(`callees ${f.callees.len} first ${hex(f.callees[0])}`);
            print(`arg ${args()[0]} byte ${hex(read_u8(0x1010))} text ${cstr(0x1040)}`);
            print(`${disasm(0x1010, 1)[0].text}`);
        "#)
        .expect("the script runs");
        assert_eq!(
            run.output,
            vec![
                "0x1010 Mine::Thing",
                "callees 1 first 0x1010",
                "arg x byte 0x48 text Mine::Thing",
                "lea rax,[rel 1040h]",
            ]
        );
        assert_eq!(run.names, vec![(0x1010, "Mine::Thing".to_owned())]);
        assert!(run.operations > 0);
        let text = run_tsv(&run);
        assert!(
            text.contains("# script: 1 names and 0 comments proposed"),
            "{text}"
        );
        assert!(text.contains("\nname\t0x1010\tMine::Thing\n"), "{text}");
    }

    /// A request's raised cancel flag never leaves a kept analysis without
    /// a pack script's names.
    ///
    /// [`Analysis::compute_with`] runs under a flag of its own, and
    /// [`Analysis::try_compute_with`] under the raised one hands out no
    /// analysis at all.
    ///
    /// # Panics
    ///
    /// When the kept analysis lacks the name or the cut one is handed out.
    #[test]
    fn a_cancelled_request_keeps_no_analysis_without_pack_names() {
        let (p, _) = fixture();
        let (mut pack, _) =
            crate::pack::Pack::parse("pack mine 1\n[scripts]\nrun a.rhai\n", "mine.borer")
                .expect("reads");
        pack.scripts = vec![(
            "a.rhai".to_owned(),
            "rename(0x1010, \"Mine::Thing\");".to_owned(),
        )];
        let packs = Arc::new(crate::pack::Packs { packs: vec![pack] });
        let flag = Cancel::new();
        flag.raise();
        let (kept, cut) = flag.within(|| {
            (
                Analysis::compute_with(&p, Arc::clone(&packs)),
                Analysis::try_compute_with(&p, Arc::clone(&packs)),
            )
        });
        let name = kept.function(0x1010).and_then(|f| f.name.clone());
        assert_eq!(
            (name.as_deref(), cut.is_none()),
            (Some("Mine::Thing"), true)
        );
    }

    /// A pack's script names an unnamed function at the end of the
    /// analysis, a failing one names nothing, and both are reported.
    ///
    /// # Panics
    ///
    /// When the name or the report differs.
    #[test]
    fn a_pack_script_names_at_the_end_of_the_analysis() {
        let (p, _) = fixture();
        let (mut pack, _) = crate::pack::Pack::parse(
            "pack mine 1\n[scripts]\nrun a.rhai\nrun b.rhai\n",
            "mine.borer",
        )
        .expect("reads");
        assert_eq!(pack.script_files(), vec!["a.rhai", "b.rhai"]);
        pack.scripts = vec![
            (
                "a.rhai".to_owned(),
                "rename(0x1010, \"Mine::Thing\"); rename(0x1010, \"Other\"); print(\"done\");"
                    .to_owned(),
            ),
            (
                "b.rhai".to_owned(),
                "rename(0x1000, \"x\"); oops();".to_owned(),
            ),
        ];
        let packs = Arc::new(crate::pack::Packs { packs: vec![pack] });
        let a = Analysis::compute_with(&p, packs);
        let f = a.function(0x1010).expect("the callee");
        assert_eq!(f.name.as_deref(), Some("Mine::Thing"));
        assert_eq!(f.name_source, NameSource::Pack);
        assert!(
            a.function(0x1000)
                .is_some_and(|f| f.name_source != NameSource::Pack)
        );
        assert_eq!(a.pack_scripts.len(), 2);
        assert_eq!((a.pack_scripts[0].named, a.pack_scripts[0].kept), (1, 1));
        assert!(a.pack_scripts[1].error.is_some());
        let text = pack_scripts_tsv(&a.pack_scripts);
        assert!(
            text.starts_with("# pack scripts: 2 ran, 1 failed, 1 functions named"),
            "{text}"
        );
        assert!(text.contains("\nmine\ta.rhai\t1\t1\t0\t"), "{text}");
        assert!(text.contains("\tdone\n"), "{text}");
    }

    /// A script cannot import, evaluate text or run forever, and an error
    /// names its line.
    ///
    /// # Panics
    ///
    /// When a sandboxed script runs.
    #[test]
    fn a_script_stays_in_its_sandbox() {
        assert!(go(r#"import "x" as y;"#).is_err());
        assert!(go(r#"eval("1 + 1");"#).is_err());
        let err = go("loop {}").expect_err("the budget stops it");
        assert!(err.contains("operations"), "{err}");
        let err = go("\n\nno_such_function();").expect_err("an unknown call fails");
        assert!(err.contains("line 3"), "{err}");
        for call in ["sleep(1);", "sleep(1e30);", "sleep(-1.5);"] {
            let err = go(call).expect_err("a script has no clock");
            assert!(err.contains("a script has no clock"), "{call}: {err}");
        }
    }

    /// A listing of functions is bounded by its rows, not by the entries
    /// of the maps they are.
    ///
    /// Rhai counts the entries of every map in an array together: with
    /// the maps' budget at the array's, `functions()` failed past 349,525
    /// functions (`Size of object map too large`), which borer's own build
    /// has. The widest function map, with its callers and callees, fits
    /// the budget on every row of the longest array.
    ///
    /// # Panics
    ///
    /// When a function's map has more entries than the budget leaves a row.
    #[test]
    fn a_function_listing_is_bounded_by_its_rows() {
        let run = go(r#"
            print(functions()[0].keys().len());
            print(function("sub_1000").keys().len());
        "#)
        .expect("the script runs");
        for entries in &run.output {
            let entries: usize = entries.parse().expect("a count");
            assert!(entries * ARRAY_MAX <= MAP_MAX, "{entries} entries a row");
        }
        assert_eq!(run.output, ["6", "8"]);
    }

    /// What a run keeps is bounded whatever the script does: a long line is
    /// cut, and a proposal too long for a listing row is counted, not kept.
    ///
    /// # Panics
    ///
    /// When a cap does not hold.
    #[test]
    fn a_run_keeps_bounded_text() {
        let run = go(r#"
            let s = "x";
            for i in 0..13 { s += s; }
            print(s);
            rename(0x1010, s);
            comment(0x1010, "fits");
        "#)
        .expect("the script runs");
        assert_eq!(run.printed, 1);
        assert!(
            run.output[0].ends_with("... (cut at 4096 characters)"),
            "{}",
            run.output[0].len()
        );
        assert_eq!(
            run.output[0].chars().count(),
            LINE_KEPT_MAX + " ... (cut at 4096 characters)".len()
        );
        assert!(run.names.is_empty());
        assert_eq!(run.comments, vec![(0x1010, "fits".to_owned())]);
        assert_eq!(run.dropped, 1);
        assert!(run_tsv(&run).contains("# 1 proposals dropped: longer than 1024 characters"));
    }

    /// Runs a script over the fixture with a `query` that answers
    /// `borer://echo/<text>` with the text and refuses everything else.
    ///
    /// # Arguments
    ///
    /// * `code` - The script.
    fn go_with_query(code: &str) -> ScriptRun {
        let (p, a) = fixture();
        let query: Query = Rc::new(|uri: &str| {
            if uri == "borer://help" {
                return Ok(
                    "# 1 resources\nborer://echo/{text}\tEchoes\te.g. borer://echo/hi\n".to_owned(),
                );
            }
            uri.strip_prefix("borer://echo/")
                .map(str::to_owned)
                .ok_or_else(|| format!("unknown resource {uri}"))
        });
        run_with(p, a, Arc::default(), code, &[], Some(query))
    }

    /// `query` returns the front end's answer, throws its error, and
    /// throws where no front end answers resources.
    ///
    /// # Panics
    ///
    /// When an answer or an error differs.
    #[test]
    fn a_script_queries_resources_through_its_front_end() {
        let run = go_with_query(r#"print(query("borer://echo/hello"));"#);
        assert_eq!(run.error, None);
        assert_eq!(run.output, vec!["hello"]);
        let run = go_with_query(r#"query("borer://nope");"#);
        let err = run.error.expect("an unknown resource throws");
        assert!(err.contains("unknown resource borer://nope"), "{err}");
        let err = go(r#"query("borer://echo/x");"#).expect_err("no front end");
        assert!(err.contains("query is not available here"), "{err}");
    }

    /// With no front end, `query` answers the resources the engine answers
    /// on its own with the engine's text, where it threw for every URI: a
    /// script run from the CLI could read none.
    ///
    /// # Panics
    ///
    /// When the script's text differs from the engine's answer.
    #[test]
    fn a_script_with_no_front_end_queries_the_engines_resources() {
        let uri = "borer://protection";
        let (p, a) = fixture();
        let page = crate::answer::Page::whole(uri);
        let want = crate::answer::read(&p, Some(&a), &Overlay::default(), uri, page)
            .expect("the engine answers it")
            .expect("protection answers");
        let run = go(&format!(r#"print(query("{uri}"));"#)).expect("the query answers");
        let lines: Vec<&str> = want
            .strip_suffix('\n')
            .unwrap_or(&want)
            .split('\n')
            .collect();
        assert_eq!(run.output, lines);
    }

    /// A run stops at its `query` and `decompile` budgets with an error
    /// naming the budget, and keeps what it printed before.
    ///
    /// # Panics
    ///
    /// When a budget does not stop the run or the output is lost.
    #[test]
    fn a_script_stops_at_its_call_budgets() {
        let run = go_with_query(&format!(
            r#"print("before"); for i in 0..{} {{ query("borer://echo/x"); }}"#,
            QUERIES_MAX + 1
        ));
        assert_eq!(run.output, vec!["before"]);
        let err = run.error.expect("the query budget stops it");
        assert!(
            err.contains("query budget spent: 200 calls per run"),
            "{err}"
        );
        let err = go(&format!(
            "for i in 0..{} {{ decompile(0x1010); }}",
            DECOMPILES_MAX + 1
        ))
        .expect_err("the decompile budget stops it");
        assert!(err.contains("decompile budget spent"), "{err}");
    }

    /// `rows` reads a resource's table as maps, and `help` names what to
    /// read.
    ///
    /// A row is keyed by the column header, a number is an integer, and a
    /// text with no header is one `text` key; `help("query")` is the front
    /// end's resource list and `help(name)` one call's line.
    ///
    /// # Panics
    ///
    /// When a row, a cell or a help line differs.
    #[test]
    fn rows_read_a_table_and_help_names_the_resources() {
        let run = go_with_query(
            r#"
            let t = rows("borer://echo/# 2 rows\nva\tname\n0x10\tmain\n-8\tf\n");
            print(`${t.len} ${hex(t[0].va)} ${t[0].name} ${t[1].va} ${t[1].name}`);
            print(rows("borer://echo/just text")[0].text);
            print(help("query"));
            print(help("rows"));
            print(help("nope"));
        "#,
        );
        assert_eq!(run.error, None);
        assert_eq!(run.output[0], "2 0x10 main -8 f");
        assert_eq!(run.output[1], "just text");
        assert_eq!(
            run.output[2..4],
            [
                "# 1 resources",
                "borer://echo/{text}\tEchoes\te.g. borer://echo/hi"
            ]
        );
        assert!(run.output[4].starts_with("rows(uri): "), "{:?}", run.output);
        assert!(
            run.output[5].starts_with("no call nope; "),
            "{:?}",
            run.output
        );
        assert_eq!(run.printed, 6);
        let err = go(r#"rows("borer://echo/x");"#).expect_err("no front end");
        assert!(err.contains("query is not available here"), "{err}");
    }

    /// `layout` lists the fields a function touches through a pointer as
    /// maps, and spends the query budget.
    ///
    /// # Panics
    ///
    /// When a field differs or the budget does not stop the run.
    #[test]
    fn layout_lists_fields_as_maps() {
        let mut code = vec![0x8b, 0x41, 0x08]; // ASM: mov eax, [rcx+8]
        code.extend([0x03, 0x41, 0x10]); // ASM: add eax, [rcx+0x10]
        code.extend([0x89, 0x41, 0x18]); // ASM: mov [rcx+0x18], eax
        code.push(0xc3); // ASM: ret
        let p = Arc::new(Program::raw_x64(&code));
        let a = Arc::new(Analysis::compute(&p));
        let script = r#"
            for f in layout(0x1000) { print(`${hex(f.offset)} ${f.size} ${f.addressed}`); }
            print(`${layout(0x1000, "rdx").len}`);
        "#;
        let run = run(Arc::clone(&p), Arc::clone(&a), Arc::default(), script, &[]).expect("runs");
        assert_eq!(
            run.output,
            ["0x8 4 false", "0x10 4 false", "0x18 4 false", "0"]
        );
        let spent = format!("for i in 0..{} {{ layout(0x1000); }}", QUERIES_MAX + 1);
        let err = run_with(p, a, Arc::default(), &spent, &[], None)
            .error
            .expect("the budget stops it");
        assert!(err.contains("query budget spent"), "{err}");
    }

    /// The text of a run shows its error and caps what it printed and
    /// proposed, saying how much was left out.
    ///
    /// # Panics
    ///
    /// When the error or a cap line is missing.
    #[test]
    fn a_long_run_is_capped_in_its_text() {
        let run = go_with_query(&format!(
            "for i in 0..{n} {{ print(`line ${{i}}`); rename(0x1010, `n${{i}}`); }} oops();",
            n = PRINTED_SHOWN + 5
        ));
        let text = run_tsv(&run);
        assert!(text.contains("line 499\n"), "{text}");
        assert!(!text.contains("line 500\n"), "{text}");
        assert!(
            text.contains("# showing 500 of 505 printed lines"),
            "{text}"
        );
        assert!(text.contains("# script failed: "), "{text}");
        assert!(text.contains("# showing 500 of 505 proposals"), "{text}");
    }

    /// `functions()` and `function()` build their maps from
    /// [`render::FunctionRow::of`], reporting summed block bytes as `size`
    /// and `usr` as `source` when renamed in the overlay.
    ///
    /// # Panics
    ///
    /// When `size` reports the `start..end` span or `source` ignores the overlay.
    #[test]
    fn function_maps_share_the_table_row_builder() {
        use crate::analysis::{BasicBlock, BlockTerm};
        let p = Arc::new(Program::raw_x64(&[0xc3]));
        let mut a = Analysis::compute(&p);
        let block = |start: u64, end: u64| BasicBlock {
            start,
            end,
            term: BlockTerm::Ret,
            successors: smallvec::SmallVec::new(),
        };
        let f = &mut a.functions[0];
        f.start = 0x1000;
        f.end = 0xcb006;
        f.blocks = vec![block(0x1000, 0x1006), block(0xcb000, 0xcb006)];
        f.name = Some("sym_fn".to_owned());
        f.name_source = NameSource::Symbol;
        a.finish_index(&p);
        let mut o = Overlay::default();
        o.names.insert(0x1000, "renamed".to_owned());
        let code = "
            print(`${functions()[0].size} ${functions()[0].source}`);
            print(`${function(0x1000).size} ${function(0x1000).source}`);
        ";
        let got = run(p, Arc::new(a), Arc::new(o), code, &[]).expect("runs");
        assert_eq!(got.output, ["12 usr", "12 usr"]);
    }
}
