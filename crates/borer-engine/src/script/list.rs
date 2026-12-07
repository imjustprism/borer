//! Lists: a script's collection whose size check costs the same at any
//! size.
//!
//! With its data-size limits set, Rhai measures the first argument of every
//! call that takes it `&mut` again after the call, walking the whole value:
//! an array's `push` and `len` cost the size of the array, so a loop that
//! builds or tests a list of n runs in n squared. Rhai measures a host type
//! as size 0, so a [`List`] keeps the same limits itself: one comparison per
//! `push` caps its length at [`ARRAY_MAX`], every value the lists of a run
//! hold, a copy made on a change and the storage of each list included, is
//! counted against one budget per run until the last copy of its list goes
//! ([`LIST_CELLS_MAX`] cells, each about 16 bytes of heap: values, curried
//! arguments, storage slots, and maps at their boxes and nodes;
//! [`STRING_MAX`] string bytes), a list placed in another counted at
//! every value it holds each time, as an array would be, so no walk over a
//! list reaches more than the budget, and no value a list holds nests deeper
//! than [`DEPTH_MAX`] or holds a captured variable, which could change after it
//! was measured, so lists nested in arrays and maps, where Rhai does not see
//! them, cannot hold more than that either. [`Measure::of`] is the one place a
//! value going into a list is checked. Dropping a list takes its nested lists
//! apart one by one and printing stops at [`DEPTH_MAX`], a list, array or
//! map nested deeper printing as `[...]` or `#{...}` with no marker, so
//! neither recurses past the stack; the text the lists of a run print, alone
//! or inside arrays and maps, is capped at [`TEXT_MAX`] bytes together, the
//! arrays and maps around them not counted and a cut's marker allowed past
//! it and counted, so a list held many times in an array cannot print past
//! it, while text with no list in it prints as Rhai prints it, except that
//! `to_string`, `to_debug` and interpolation of an array or a map past
//! [`STRING_MAX`] cut it with a marker where Rhai fails. A
//! list's values are shared between its copies until one changes, so a copy
//! costs nothing until then.
//!
//! `len`, `[i]`, `[i] =`, `get`, `set`, `push`, `append`, `+=`, `pop`, `shift`,
//! `remove`, `truncate`, `clear`, `contains`, `index_of`, `for` and
//! printing are a list's own, each costing what it touches; every other
//! array method in [`METHODS`] and operator in [`OPERATORS`] runs the array's
//! own over the list's values, at the cost the array pays, and keeps what it
//! changed when it fails partway, as an array does. A method given a
//! function's name instead of the function is refused, since Rhai would run
//! it on each value where the list could not measure what it wrote.

use std::cell::Cell;
use std::fmt::{self, Write as _};
use std::rc::Rc;
use std::{io, iter};

use rhai::{
    Array, Blob, Dynamic, Engine, EvalAltResult, FUNC_TO_DEBUG, FnPtr, FuncRegistration, INT,
    ImmutableString, Map, NativeCallContext, OP_EQUALS, Position,
};

use super::{ARRAY_MAX, CANCELLED, Edges, Host, STRING_MAX, count, int};
use crate::analysis::name_of;
use crate::cancel::Cancel;
use crate::program::SymbolKind;

/// Cells a list's own record costs on the heap, its counts included, in
/// values of a [`Dynamic`]'s size, rounded up.
const HELD_CELLS: usize =
    (size_of::<Held>() + 2 * size_of::<usize>()).div_ceil(size_of::<Dynamic>());

/// Most cells all the lists of one run may hold together.
///
/// About 2 GiB of heap at a [`Dynamic`]'s 16 bytes a cell: enough for a
/// `functions()` listing as long as an array may be, whose rows cost under
/// 64 cells each with their slot.
const LIST_CELLS_MAX: usize = 64 * ARRAY_MAX + HELD_CELLS;

/// Entries a B-tree node of a map holds at most.
const NODE_ENTRIES: usize = 11;

/// Entries a B-tree node other than the root holds at least, and children
/// over five an internal node has at least.
const NODE_MIN: usize = 5;

/// Cells a leaf of a map costs on the heap: [`NODE_ENTRIES`] keys and
/// values, and its header.
const NODE_CELLS: usize = (NODE_ENTRIES * (size_of::<Smart>() + size_of::<Dynamic>()) + 16)
    .div_ceil(size_of::<Dynamic>());

/// Cells an internal node of a map costs on the heap: a leaf's and its
/// children's pointers.
const INTERNAL_CELLS: usize = (NODE_CELLS * size_of::<Dynamic>()
    + (NODE_ENTRIES + 1) * size_of::<usize>())
.div_ceil(size_of::<Dynamic>());

/// Cells the box of an array or a blob costs on the heap.
const VEC_CELLS: usize = size_of::<Array>().div_ceil(size_of::<Dynamic>());

/// Cells the box of a function pointer costs on the heap.
const FN_CELLS: usize = size_of::<FnPtr>().div_ceil(size_of::<Dynamic>());

/// Cells a value of a host type, a list among them, costs on the heap: Rhai
/// boxes the box of the value, one cell, and the value, up to 32 bytes.
const VARIANT_CELLS: usize = 3;

/// Cells a map's own box costs on the heap.
const MAP_CELLS: usize = size_of::<Map>().div_ceil(size_of::<Dynamic>());

/// Cells a string's shared box costs on the heap beside its value: the
/// counts and the string's own record.
const STRING_CELLS: usize =
    (2 * size_of::<usize>() + size_of::<Smart>()).div_ceil(size_of::<Dynamic>());

/// The type of a map's keys, which also holds a string's text: named
/// through [`Map`], since Rhai does not export it, to read its capacity.
type Smart = <Map as Keyed>::Key;

/// A map's key type.
trait Keyed {
    /// The key type.
    type Key;
}

impl<K, V> Keyed for std::collections::BTreeMap<K, V> {
    type Key = K;
}

/// Returns the bytes a string holds on the heap: its capacity, or none when
/// it sits inside its record.
///
/// # Arguments
///
/// * `text` - The string.
fn heap(text: &Smart) -> usize {
    if text.is_inline() { 0 } else { text.capacity() }
}

/// Returns the cells a map of `entries` entries costs on the heap at most:
/// its box, and one leaf when they fit one, else leaves at least
/// [`NODE_MIN`] full and an internal node per [`NODE_MIN`] of them.
///
/// # Arguments
///
/// * `entries` - How many entries it holds.
fn map_cells(entries: usize) -> usize {
    let (leaves, internals) = if entries <= NODE_ENTRIES {
        (entries.min(1), 0)
    } else {
        let leaves = entries.div_ceil(NODE_MIN);
        (leaves, leaves.div_ceil(NODE_MIN))
    };
    NODE_CELLS
        .saturating_mul(leaves)
        .saturating_add(INTERNAL_CELLS.saturating_mul(internals))
        .saturating_add(MAP_CELLS)
}

/// Most bytes of text the lists of one run may print together, a list
/// printed inside another counted once, in the outermost, and the arrays
/// and maps around a list not at all.
const TEXT_MAX: usize = 4 * STRING_MAX;

/// Most levels of lists, arrays, maps and curried functions a list's value
/// may nest.
const DEPTH_MAX: usize = 32;

/// Rows a listing reads, and values a scan or a print writes, between two
/// looks at the request's cancel flag.
const CANCEL_ROWS: usize = 4096;

/// What an array method does to the values of the array it is called on.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Effect {
    /// Reads them only.
    Reads,
    /// Moves them about or takes some away, what is left known only by
    /// measuring it.
    Moves,
    /// May add to them or change one, as does any method given a function,
    /// which may change a value through `this`.
    Grows,
}

/// What an array method gives back.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Gives {
    /// A value, as the array's method does, an array among them.
    Value,
    /// A new collection of values, as a list.
    List,
}

/// The array methods a list answers by running the array's own, with what
/// each does to the values and what it gives back.
const METHODS: &[(&str, Effect, Gives)] = &[
    ("find", Effect::Reads, Gives::Value),
    ("find_map", Effect::Reads, Gives::Value),
    ("some", Effect::Reads, Gives::Value),
    ("all", Effect::Reads, Gives::Value),
    ("reduce", Effect::Reads, Gives::Value),
    ("reduce_rev", Effect::Reads, Gives::Value),
    ("map", Effect::Reads, Gives::List),
    ("filter", Effect::Reads, Gives::List),
    ("extract", Effect::Reads, Gives::List),
    ("zip", Effect::Reads, Gives::List),
    ("order", Effect::Reads, Gives::List),
    ("order_by", Effect::Reads, Gives::List),
    ("order_desc", Effect::Reads, Gives::List),
    ("chop", Effect::Moves, Gives::Value),
    ("reverse", Effect::Moves, Gives::Value),
    ("dedup", Effect::Moves, Gives::Value),
    ("sort", Effect::Moves, Gives::Value),
    ("sort_by", Effect::Moves, Gives::Value),
    ("sort_desc", Effect::Moves, Gives::Value),
    ("drain", Effect::Moves, Gives::List),
    ("retain", Effect::Moves, Gives::List),
    ("split", Effect::Moves, Gives::List),
    ("insert", Effect::Grows, Gives::Value),
    ("pad", Effect::Grows, Gives::Value),
    ("splice", Effect::Grows, Gives::Value),
    ("for_each", Effect::Grows, Gives::Value),
];

/// The array methods with an overload that takes a function's name as a
/// string, which Rhai runs on each value with `this` bound to it.
const BY_NAME: &[&str] = &[
    "map",
    "filter",
    "some",
    "all",
    "dedup",
    "reduce",
    "reduce_rev",
    "sort",
    "drain",
    "retain",
];

/// The operators a list answers against another list or an array on
/// either side, by running the array's own.
const OPERATORS: &[(&str, Gives)] = &[
    ("==", Gives::Value),
    ("!=", Gives::Value),
    ("+", Gives::List),
];

/// The methods and operators that take an array, to which a list argument
/// is passed as one; the rest take a list as the value it is.
const ARRAY_ARGS: &[&str] = &["splice", "zip", "==", "!=", "+"];

/// Returns Rhai's error for data past a limit.
///
/// # Arguments
///
/// * `what` - What is too large, as Rhai words it before " too large".
fn too_large(what: String) -> EvalAltResult {
    EvalAltResult::ErrorDataTooLarge(what, Position::NONE)
}

/// Returns the error for a request cancelled or past its deadline.
fn cancelled() -> EvalAltResult {
    EvalAltResult::ErrorTerminated(CANCELLED.into(), Position::NONE)
}

/// Returns the error for a value holding a captured variable.
fn captured() -> EvalAltResult {
    EvalAltResult::ErrorRuntime(
        "a list holds no closure that captures a variable: the variable could change after the list measured it".into(),
        Position::NONE,
    )
}

/// Returns the error for a value nested past [`DEPTH_MAX`].
fn too_deep() -> EvalAltResult {
    too_large(format!(
        "Nesting of lists, arrays, maps and curried functions (at most {DEPTH_MAX} levels)"
    ))
}

/// Returns the error for an array method given a function's name.
///
/// # Arguments
///
/// * `method` - The method.
fn by_name(method: &str) -> EvalAltResult {
    EvalAltResult::ErrorRuntime(
        format!("a list's {method} takes a function, not its name: pass Fn(\"name\")").into(),
        Position::NONE,
    )
}

/// Returns the error for text past what the lists of a run may print.
fn printed_too_much() -> EvalAltResult {
    too_large(format!(
        "Text of the lists one run prints (at most {TEXT_MAX} bytes, arrays and maps around them not counted)"
    ))
}

/// Returns Rhai's error for a string past [`STRING_MAX`].
fn string_too_long() -> EvalAltResult {
    too_large("Length of string".into())
}

/// Returns the position an index names as an array's `get`, `set` and
/// `index_of` read it: one below 0 counting from the end, clamped to the
/// first value, and the length for one past the end.
///
/// # Arguments
///
/// * `len` - The length.
/// * `index` - The index.
fn clamp(len: usize, index: INT) -> usize {
    if index < 0 {
        usize::try_from(index.unsigned_abs()).map_or(0, |back| len.saturating_sub(back))
    } else {
        usize::try_from(index).map_or(len, |at| at.min(len))
    }
}

/// What a value holds, as a list's budget counts it.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(super) struct Size {
    /// The value itself and every value and curried argument inside it, a
    /// map's box and nodes, a blob's bytes and a long key's heap included,
    /// and the storage of a list.
    cells: usize,
    /// String bytes inside it.
    bytes: usize,
}

impl Size {
    /// Returns a size of cells alone.
    ///
    /// # Arguments
    ///
    /// * `cells` - The cells.
    const fn cells(cells: usize) -> Self {
        Self { cells, bytes: 0 }
    }

    /// Returns the two sizes added, saturating.
    ///
    /// # Arguments
    ///
    /// * `other` - The size to add.
    fn plus(self, other: Self) -> Self {
        Self {
            cells: self.cells.saturating_add(other.cells),
            bytes: self.bytes.saturating_add(other.bytes),
        }
    }

    /// Returns the first size less the second, saturating.
    ///
    /// # Arguments
    ///
    /// * `other` - The size to take away.
    fn minus(self, other: Self) -> Self {
        Self {
            cells: self.cells.saturating_sub(other.cells),
            bytes: self.bytes.saturating_sub(other.bytes),
        }
    }
}

/// What the lists of one run hold and have printed together, and how many
/// are being printed one inside another.
#[derive(Debug, Default)]
pub(super) struct Ledger {
    /// What every list of the run holds together.
    held: Cell<Size>,
    /// Bytes of text the run's lists have printed, each outermost list
    /// counted once.
    printed: Cell<usize>,
    /// Whether a list's text is being written, which counts the text of
    /// the lists inside it.
    listing: Cell<bool>,
    /// Lists, arrays and maps being printed, one inside another.
    printing: Cell<usize>,
    /// The most bytes the value being printed inside another may write, and
    /// the cap they come from.
    room: Cell<(usize, Cap)>,
}

/// A charge for values copied for a while, given back when it drops.
struct Lent<'a> {
    /// Where it is counted.
    ledger: &'a Ledger,
    /// What the copy holds.
    size: Size,
}

impl Drop for Lent<'_> {
    fn drop(&mut self) {
        self.ledger.refund(self.size);
    }
}

/// The cap a text runs into.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
enum Cap {
    /// Rhai's limit on one string, [`STRING_MAX`].
    #[default]
    String,
    /// What is left of the text a run's lists print, [`TEXT_MAX`], arrays
    /// and maps around them not counted.
    Text,
}

impl Cap {
    /// Returns the error for text past this cap.
    fn error(self) -> EvalAltResult {
        match self {
            Self::String => string_too_long(),
            Self::Text => printed_too_much(),
        }
    }
}

impl Ledger {
    /// Counts what a list comes to hold, or refuses it past the budget.
    ///
    /// # Arguments
    ///
    /// * `size` - What the list comes to hold.
    ///
    /// # Errors
    ///
    /// When the run's lists would hold more than [`LIST_CELLS_MAX`] cells or
    /// [`STRING_MAX`] string bytes together.
    fn charge(&self, size: Size) -> Result<(), Box<EvalAltResult>> {
        let held = self.held.get().plus(size);
        if held.cells > LIST_CELLS_MAX || held.bytes > STRING_MAX {
            return Err(too_large(format!(
                "What the lists of one run hold together (at most {LIST_CELLS_MAX} cells of {} bytes and {STRING_MAX} string bytes) is",
                size_of::<Dynamic>()
            ))
            .into());
        }
        self.held.set(held);
        Ok(())
    }

    /// Gives back what a list no longer holds.
    ///
    /// # Arguments
    ///
    /// * `size` - What it held.
    fn refund(&self, size: Size) {
        self.held.set(self.held.get().minus(size));
    }

    /// Counts values copied for a while.
    ///
    /// # Arguments
    ///
    /// * `size` - What the copy holds.
    ///
    /// # Returns
    ///
    /// The charge, given back when it drops.
    ///
    /// # Errors
    ///
    /// As [`Ledger::charge`], before anything is copied.
    fn lend(&self, size: Size) -> Result<Lent<'_>, Box<EvalAltResult>> {
        self.charge(size)?;
        Ok(Lent { ledger: self, size })
    }

    /// Swaps what a list holds for `next`, or refuses it past the budget
    /// and keeps `old` counted.
    ///
    /// # Arguments
    ///
    /// * `old` - What it held.
    /// * `next` - What it comes to hold.
    ///
    /// # Errors
    ///
    /// As [`Ledger::charge`].
    fn swap(&self, old: Size, next: Size) -> Result<(), Box<EvalAltResult>> {
        self.refund(old);
        self.charge(next)
            .inspect_err(|_| self.held.set(self.held.get().plus(old)))
    }
}

/// What a value holds and how deep it reaches.
#[derive(Debug, Clone, Copy, Default)]
struct Measure {
    /// What it holds, a list inside counted at every value it holds.
    size: Size,
    /// The deepest level a value inside it sits at, the level it was
    /// measured at counting as its own.
    reach: usize,
}

impl Measure {
    /// Returns the measure of a value, walking its arrays, maps and curried
    /// arguments; the one check of a value going into a list.
    ///
    /// An array counts its box and spare slots, a blob its box and a cell
    /// per byte of its storage, a string its storage, a function pointer
    /// and a host type's value their boxes, so a value cleared or
    /// truncated costs what it still keeps.
    ///
    /// # Arguments
    ///
    /// * `value` - The value.
    /// * `level` - The level it sits at: 1 for a list's own value.
    ///
    /// # Errors
    ///
    /// When a value inside sits past [`DEPTH_MAX`] levels, a list inside
    /// counted at the depth it holds, or one is a captured variable.
    fn of(value: &Dynamic, level: usize) -> Result<Self, Box<EvalAltResult>> {
        if level > DEPTH_MAX {
            return Err(too_deep().into());
        }
        if value.is_shared() {
            return Err(captured().into());
        }
        let mut m = Self {
            size: Size::cells(1),
            reach: level,
        };
        let inner = |m: &mut Self, v: &Dynamic| -> Result<(), Box<EvalAltResult>> {
            let c = Self::of(v, level.saturating_add(1))?;
            m.size = m.size.plus(c.size);
            m.reach = m.reach.max(c.reach);
            Ok(())
        };
        if let Ok(text) = value.as_immutable_string_ref() {
            let text: &Smart = (*text).as_ref();
            m.size.cells = m.size.cells.saturating_add(STRING_CELLS);
            m.size.bytes = heap(text).max(text.len());
        } else if let Ok(items) = value.as_array_ref() {
            let spare = items.capacity().saturating_sub(items.len());
            m.size = m.size.plus(Size::cells(VEC_CELLS.saturating_add(spare)));
            items.iter().try_for_each(|v| inner(&mut m, v))?;
        } else if let Ok(entries) = value.as_map_ref() {
            m.size = m.size.plus(Size::cells(map_cells(entries.len())));
            for (key, v) in entries.iter() {
                let key = heap(key).div_ceil(size_of::<Dynamic>());
                m.size = m.size.plus(Size::cells(key));
                inner(&mut m, v)?;
            }
        } else if let Ok(blob) = value.as_blob_ref() {
            let storage = VEC_CELLS.saturating_add(blob.capacity());
            m.size.cells = m.size.cells.saturating_add(storage);
        } else if let Some(f) = value.read_lock::<FnPtr>() {
            m.size = m.size.plus(Size::cells(FN_CELLS));
            f.iter_curry().try_for_each(|v| inner(&mut m, v))?;
        } else if let Some(list) = value.read_lock::<List>() {
            m.size = m.size.plus(list.0.cost()).plus(Size::cells(VARIANT_CELLS));
            m.reach = level.saturating_add(list.0.tally.depth());
            if m.reach > DEPTH_MAX {
                return Err(too_deep().into());
            }
        } else if value.is_variant() {
            m.size = m.size.plus(Size::cells(VARIANT_CELLS));
        }
        Ok(m)
    }

    /// Returns the tally of a list's values.
    ///
    /// # Arguments
    ///
    /// * `items` - The values.
    ///
    /// # Errors
    ///
    /// When there are more than [`ARRAY_MAX`], or as [`Measure::of`].
    fn all(items: &Array) -> Result<Tally, Box<EvalAltResult>> {
        if items.len() > ARRAY_MAX {
            return Err(too_large("Size of array/BLOB".into()).into());
        }
        items.iter().try_fold(Tally::default(), |mut all, item| {
            all.add(Self::of(item, 1)?);
            Ok(all)
        })
    }
}

/// What a list's values hold together, and how many reach each level.
#[derive(Debug, Clone, Copy)]
struct Tally {
    /// What they hold.
    size: Size,
    /// How many values reach each level, by [`Measure::reach`].
    reaches: [usize; DEPTH_MAX + 1],
}

impl Default for Tally {
    fn default() -> Self {
        Self {
            size: Size::default(),
            reaches: [0; DEPTH_MAX + 1],
        }
    }
}

impl Tally {
    /// Counts a value in.
    ///
    /// # Arguments
    ///
    /// * `m` - Its measure.
    fn add(&mut self, m: Measure) {
        self.size = self.size.plus(m.size);
        if let Some(n) = self.reaches.get_mut(m.reach) {
            *n = n.saturating_add(1);
        }
    }

    /// Counts a value out.
    ///
    /// # Arguments
    ///
    /// * `m` - Its measure, as it was counted in.
    fn remove(&mut self, m: Measure) {
        self.size = self.size.minus(m.size);
        if let Some(n) = self.reaches.get_mut(m.reach) {
            *n = n.saturating_sub(1);
        }
    }

    /// Returns the deepest level a value reaches, 0 for none.
    fn depth(&self) -> usize {
        self.reaches.iter().rposition(|&n| n > 0).unwrap_or(0)
    }
}

/// The values a list's copies share, counted against the run's budget
/// until the last copy goes.
#[derive(Debug, Clone)]
pub(super) struct Held {
    /// The values, in order.
    items: Array,
    /// What the values hold together, as counted in `ledger`.
    tally: Tally,
    /// Cells counted in `ledger` for this record and the values' storage:
    /// [`HELD_CELLS`] and the storage's capacity when last counted.
    room: usize,
    /// What the lists of the run hold together.
    ledger: Rc<Ledger>,
}

impl Held {
    /// Returns everything the run's ledger counts for this record.
    fn cost(&self) -> Size {
        self.tally.size.plus(Size::cells(self.room))
    }

    /// Makes room for one more value, counting the storage before it grows.
    ///
    /// # Errors
    ///
    /// When the grown storage is past the run's budget ([`Ledger::charge`]).
    fn reserve(&mut self) -> Result<(), Box<EvalAltResult>> {
        let (len, cap) = (self.items.len(), self.items.capacity());
        if len < cap {
            return Ok(());
        }
        let next = cap
            .saturating_mul(2)
            .clamp(4, ARRAY_MAX)
            .max(len.saturating_add(1));
        let more = next.saturating_sub(cap);
        self.ledger.charge(Size::cells(more))?;
        self.items.reserve_exact(next.saturating_sub(len));
        self.room = self.room.saturating_add(more);
        Ok(())
    }

    /// Measures the values of a fresh copy again and gives back what the
    /// copy dropped, since a copy of an array inside keeps none of its
    /// spare storage; a measure that is not smaller keeps the old count.
    fn recount(&mut self) {
        if let Ok(tally) = Measure::all(&self.items)
            && tally.size.cells <= self.tally.size.cells
            && tally.size.bytes <= self.tally.size.bytes
        {
            self.ledger.refund(self.tally.size.minus(tally.size));
            self.tally = tally;
        }
    }

    /// Gives back storage as [`shrink`] does, and its count.
    fn trim(&mut self) {
        let freed = shrink(&mut self.items);
        self.ledger.refund(Size::cells(freed));
        self.room = self.room.saturating_sub(freed);
    }

    /// Measures the values again after a method moved or took some,
    /// counting the difference.
    ///
    /// # Errors
    ///
    /// As [`Measure::all`] and [`Ledger::swap`]; the old count stays.
    fn settle(&mut self) -> Result<(), Box<EvalAltResult>> {
        self.trim();
        let tally = Measure::all(&self.items)?;
        let room = HELD_CELLS.saturating_add(self.items.capacity());
        self.ledger
            .swap(self.cost(), tally.size.plus(Size::cells(room)))?;
        self.tally = tally;
        self.room = room;
        Ok(())
    }
}

/// Gives back an array's storage once under a quarter of it is in use,
/// down to twice its length, so pushes and pops that alternate cost
/// amortized O(1); returns the slots given back.
///
/// # Arguments
///
/// * `items` - The array.
fn shrink(items: &mut Array) -> usize {
    let cap = items.capacity();
    if items.len() < cap / 4 {
        items.shrink_to(items.len().saturating_mul(2));
    }
    cap.saturating_sub(items.capacity())
}

impl Drop for Held {
    fn drop(&mut self) {
        self.ledger.refund(self.cost());
        let mut left = std::mem::take(&mut self.items);
        while let Some(value) = left.pop() {
            if value.is_array() {
                left.extend(value.into_array().unwrap_or_default());
            } else if value.is_map() {
                left.extend(value.try_cast::<Map>().unwrap_or_default().into_values());
            } else if let Some(List(rc)) = value.try_cast::<List>()
                && let Ok(mut held) = Rc::try_unwrap(rc)
            {
                left.append(&mut held.items);
            }
        }
    }
}

/// A script's list: values shared between its copies until one changes.
#[derive(Debug, Clone)]
pub(super) struct List(Rc<Held>);

/// Returns a map's JSON as Rhai's `to_json` writes it, a list inside as an
/// array.
///
/// Rhai's own writer names a list by its type. The text stays within
/// [`STRING_MAX`], and the text of a list inside within what is left of
/// [`TEXT_MAX`], which it counts against.
///
/// # Arguments
///
/// * `map` - The map.
///
/// # Errors
///
/// When the text would pass either cap, or the request is cancelled.
fn to_json(map: &Map) -> Result<String, Box<EvalAltResult>> {
    let mut out = String::new();
    match json_map(map, &mut out, STRING_MAX, &mut 0, 1) {
        Ok(()) if out.len() <= STRING_MAX => {}
        Ok(()) | Err(Stop::Full) => return Err(string_too_long().into()),
        Err(Stop::Spent) => return Err(printed_too_much().into()),
        Err(Stop::Cancelled) => return Err(cancelled().into()),
        Err(Stop::Deep) => return Err(too_deep().into()),
        Err(Stop::Captured) => {
            return Err(EvalAltResult::ErrorRuntime(
                "to_json writes no closure that captures a variable: the variable may hold the closure".into(),
                Position::NONE,
            )
            .into());
        }
    }
    out.shrink_to_fit();
    Ok(out)
}

/// Returns the most bytes the text of a list inside no other list may
/// hold, and the cap they come from: the room its place leaves it, or
/// what is left of [`TEXT_MAX`] when less.
///
/// # Arguments
///
/// * `ledger` - What the lists of the run have printed.
/// * `room` - The most bytes its place leaves it, and their cap.
fn text_cap(ledger: &Ledger, (max, cap): (usize, Cap)) -> (usize, Cap) {
    let left = TEXT_MAX.saturating_sub(ledger.printed.get());
    if left < max {
        (left, Cap::Text)
    } else {
        (max, cap)
    }
}

/// Why a JSON write stopped.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Stop {
    /// The text passed its cap.
    Full,
    /// The text of a list passed what is left of [`TEXT_MAX`].
    Spent,
    /// The request was cancelled.
    Cancelled,
    /// A value sat past [`DEPTH_MAX`] levels.
    Deep,
    /// A value was a captured variable, which a closure inside it may hold
    /// again.
    Captured,
}

/// Counts a value written, and stops the write when the request is
/// cancelled, looked at every [`CANCEL_ROWS`] values, or the text is past
/// `max`.
///
/// # Arguments
///
/// * `out` - The text so far.
/// * `max` - The most bytes the text may hold.
/// * `seen` - Values written so far.
///
/// # Errors
///
/// Why it stopped.
fn written(out: &str, max: usize, seen: &mut usize) -> Result<(), Stop> {
    *seen = seen.saturating_add(1);
    if seen.is_multiple_of(CANCEL_ROWS) && Cancel::raised() {
        return Err(Stop::Cancelled);
    }
    if out.len() > max {
        return Err(Stop::Full);
    }
    Ok(())
}

/// Writes a value as JSON, as Rhai's `to_json` writes the values it knows,
/// a list as an array, but as JSON parsers read it: strings and
/// characters escaped as JSON escapes them.
///
/// # Arguments
///
/// * `value` - The value.
/// * `out` - The text so far.
/// * `max` - The most bytes the text may hold.
/// * `seen` - Values written so far, for the cancel flag's looks.
/// * `level` - The level it sits at: 1 for a map's own value.
///
/// # Errors
///
/// Why it stopped, as [`written`] says after each value, or
/// [`Stop::Deep`] past [`DEPTH_MAX`] levels, or [`Stop::Captured`] for a
/// captured variable, as [`Measure::of`] refuses one.
fn json(
    value: &Dynamic,
    out: &mut String,
    max: usize,
    seen: &mut usize,
    level: usize,
) -> Result<(), Stop> {
    written(out, max, seen)?;
    if level > DEPTH_MAX {
        return Err(Stop::Deep);
    }
    if value.is_shared() {
        return Err(Stop::Captured);
    }
    let next = level.saturating_add(1);
    if value.is_unit() {
        out.push_str("null");
    } else if let Ok(text) = value.as_immutable_string_ref() {
        scalar(out, max, text.as_str())?;
    } else if let Ok(c) = value.as_char() {
        scalar(out, max, &c)?;
    } else if let Ok(b) = value.as_bool() {
        scalar(out, max, &b)?;
    } else if let Ok(n) = value.as_int() {
        scalar(out, max, &n)?;
    } else if let Ok(x) = value.as_float() {
        scalar(out, max, &x)?;
    } else if let Ok(items) = value.as_array_ref() {
        json_items(items.iter(), out, max, seen, next)?;
    } else if let Ok(blob) = value.as_blob_ref() {
        out.push('[');
        for (i, b) in blob.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str(&b.to_string());
            written(out, max, seen)?;
        }
        out.push(']');
    } else if let Ok(entries) = value.as_map_ref() {
        json_map(&entries, out, max, seen, next)?;
    } else if let Some(list) = value.read_lock::<List>() {
        json_list(&list, out, max, seen, next)?;
    } else if let Some(f) = value.read_lock::<FnPtr>() {
        if f.iter_curry().next().is_none() {
            scalar(out, max, f.fn_name())?;
        } else {
            out.push('[');
            scalar(out, max, f.fn_name())?;
            for v in f.iter_curry() {
                out.push(',');
                json(v, out, max, seen, next)?;
            }
            out.push(']');
        }
    } else {
        scalar(out, max, &format!("{value:?}"))?;
    }
    if out.len() > max {
        return Err(Stop::Full);
    }
    Ok(())
}

/// Writes a key or a value that is not a collection as JSON: a string or a
/// character as a JSON string, with control characters escaped, a number
/// that is not finite as `null`.
///
/// # Arguments
///
/// * `out` - The text so far.
/// * `max` - The most bytes the text may hold; the writer stops there.
/// * `value` - The value.
///
/// # Errors
///
/// [`Stop::Full`] when the text would pass `max`.
fn scalar<T: serde::Serialize + ?Sized>(
    out: &mut String,
    max: usize,
    value: &T,
) -> Result<(), Stop> {
    serde_json::to_writer(Capped { out, max }, value).map_err(|_| Stop::Full)
}

/// Writes a map as a JSON object, as [`json`] does.
///
/// # Arguments
///
/// * `entries` - The map.
/// * `out` - The text so far.
/// * `max` - The most bytes the text may hold.
/// * `seen` - Values written so far.
/// * `level` - The level its values sit at.
///
/// # Errors
///
/// As [`json`].
fn json_map(
    entries: &Map,
    out: &mut String,
    max: usize,
    seen: &mut usize,
    level: usize,
) -> Result<(), Stop> {
    out.push('{');
    for (i, (key, v)) in entries.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        scalar(out, max, key.as_str())?;
        out.push(':');
        json(v, out, max, seen, level)?;
    }
    out.push('}');
    Ok(())
}

/// Writes a list as a JSON array, as [`json`] does, the list inside no
/// other list within what is left of [`TEXT_MAX`] too, counted against it.
///
/// # Arguments
///
/// * `list` - The list.
/// * `out` - The text so far.
/// * `max` - The most bytes the text may hold.
/// * `seen` - Values written so far.
/// * `level` - The level its values sit at.
///
/// # Errors
///
/// As [`json`], [`Stop::Spent`] past what is left of [`TEXT_MAX`].
fn json_list(
    list: &List,
    out: &mut String,
    max: usize,
    seen: &mut usize,
    level: usize,
) -> Result<(), Stop> {
    let ledger = &list.0.ledger;
    let items = list.0.items.iter();
    if ledger.listing.replace(true) {
        return json_items(items, out, max, seen, level);
    }
    let start = out.len();
    let left = TEXT_MAX.saturating_sub(ledger.printed.get());
    let within = max.min(start.saturating_add(left));
    let mut written = json_items(items, out, within, seen, level);
    if written.is_ok() && out.len() > within {
        written = Err(Stop::Full);
    }
    ledger.listing.set(false);
    match written {
        Ok(()) => {
            let printed = out.len().saturating_sub(start);
            ledger
                .printed
                .set(ledger.printed.get().saturating_add(printed));
            Ok(())
        }
        Err(Stop::Full) if within < max => Err(Stop::Spent),
        Err(e) => Err(e),
    }
}

/// Writes values as a JSON array, as [`json`] does.
///
/// # Arguments
///
/// * `items` - The values.
/// * `out` - The text so far.
/// * `max` - The most bytes the text may hold.
/// * `seen` - Values written so far.
/// * `level` - The level its values sit at.
///
/// # Errors
///
/// As [`json`].
fn json_items<'a>(
    items: impl Iterator<Item = &'a Dynamic>,
    out: &mut String,
    max: usize,
    seen: &mut usize,
    level: usize,
) -> Result<(), Stop> {
    out.push('[');
    for (i, v) in items.enumerate() {
        if i > 0 {
            out.push(',');
        }
        json(v, out, max, seen, level)?;
    }
    out.push(']');
    Ok(())
}

impl IntoIterator for List {
    type Item = Dynamic;
    type IntoIter = ListIter;

    fn into_iter(self) -> ListIter {
        match Rc::try_unwrap(self.0) {
            Ok(mut held) => ListIter::Owned {
                items: std::mem::take(&mut held.items).into_iter(),
                _held: Box::new(held),
            },
            Err(held) => ListIter::Shared { held, next: 0 },
        }
    }
}

/// A `for` loop's walk over a list.
pub(super) enum ListIter {
    /// The values of a list no other copy shares, moved out one by one.
    Owned {
        /// The values left.
        items: std::vec::IntoIter<Dynamic>,
        /// The list, emptied, keeping its values counted until the walk ends.
        _held: Box<Held>,
    },
    /// The values of a list other copies share, copied one by one.
    Shared {
        /// The values.
        held: Rc<Held>,
        /// Index of the next value.
        next: usize,
    },
}

impl Iterator for ListIter {
    type Item = Dynamic;

    fn next(&mut self) -> Option<Dynamic> {
        match self {
            Self::Owned { items, .. } => items.next(),
            Self::Shared { held, next } => {
                let item = held.items.get(*next)?.clone();
                *next += 1;
                Some(item)
            }
        }
    }
}

impl Host {
    /// Returns a list of the values `keep` makes of the rows it keeps, as the
    /// listings build one, each counted as it is added, looking at the
    /// request's cancel flag every [`CANCEL_ROWS`] rows and after the last.
    ///
    /// # Arguments
    ///
    /// * `rows` - The rows, in order.
    /// * `keep` - The value of a row kept, `None` for one left out.
    ///
    /// # Errors
    ///
    /// When the request is cancelled during the scan, handing out no
    /// partial list, or as [`List::push`].
    fn list<T>(
        &self,
        rows: impl Iterator<Item = T>,
        mut keep: impl FnMut(T) -> Option<Dynamic>,
    ) -> Result<List, Box<EvalAltResult>> {
        let mut list = List::of(&self.lists, Array::new())?;
        for (i, row) in rows.enumerate() {
            if i.is_multiple_of(CANCEL_ROWS) && Cancel::raised() {
                return Err(cancelled().into());
            }
            if let Some(value) = keep(row) {
                list.push(value)?;
            }
        }
        if Cancel::raised() {
            return Err(cancelled().into());
        }
        Ok(list)
    }

    /// Returns the functions whose name holds a text, case-insensitive, as
    /// `functions(filter)` lists them.
    ///
    /// # Arguments
    ///
    /// * `filter` - The text.
    ///
    /// # Errors
    ///
    /// As [`Host::list`].
    fn named(&self, filter: &str) -> Result<List, Box<EvalAltResult>> {
        let q = filter.to_lowercase();
        self.list(self.analysis.functions.iter(), |f| {
            name_of(&self.analysis, &self.overlay, f.entry)
                .to_lowercase()
                .contains(&q)
                .then(|| self.function_map(f, Edges::Omitted))
        })
    }
}

impl List {
    /// Returns a list of the values, measured and counted, their storage
    /// trimmed as [`shrink`] does first.
    ///
    /// # Arguments
    ///
    /// * `ledger` - What the lists of the run hold together.
    /// * `items` - The values, in order.
    ///
    /// # Returns
    ///
    /// The list.
    ///
    /// # Errors
    ///
    /// As [`Measure::all`] and [`Ledger::charge`].
    fn of(ledger: &Rc<Ledger>, mut items: Array) -> Result<Self, Box<EvalAltResult>> {
        shrink(&mut items);
        let tally = Measure::all(&items)?;
        let room = HELD_CELLS.saturating_add(items.capacity());
        ledger.charge(tally.size.plus(Size::cells(room)))?;
        Ok(Self(Rc::new(Held {
            items,
            tally,
            room,
            ledger: Rc::clone(ledger),
        })))
    }

    /// Returns what a copy of the values holds: their own count and a slot
    /// each.
    fn copied(&self) -> Size {
        self.0.tally.size.plus(Size::cells(self.0.items.len()))
    }

    /// Returns the values to change, copied first when another copy of the
    /// list shares them, the copy and its storage counted against the run's
    /// budget before it is made, and measured again once made.
    ///
    /// # Errors
    ///
    /// When the copy is past the run's budget ([`Ledger::charge`]).
    fn own(&mut self) -> Result<&mut Held, Box<EvalAltResult>> {
        if Rc::strong_count(&self.0) > 1 {
            let room = HELD_CELLS.saturating_add(self.0.items.len());
            self.0
                .ledger
                .charge(self.0.tally.size.plus(Size::cells(room)))?;
            let held = Rc::make_mut(&mut self.0);
            held.room = room;
            held.recount();
        }
        Ok(Rc::make_mut(&mut self.0))
    }

    /// Adds a value at the end.
    ///
    /// # Arguments
    ///
    /// * `item` - The value.
    ///
    /// # Errors
    ///
    /// When the list holds [`ARRAY_MAX`] values already, Rhai's own error
    /// for an array that long, as [`Measure::of`], or when the value or the
    /// storage it needs is past the run's budget.
    fn push(&mut self, item: Dynamic) -> Result<(), Box<EvalAltResult>> {
        if self.0.items.len() >= ARRAY_MAX {
            return Err(too_large("Size of array/BLOB".into()).into());
        }
        let item = item.flatten();
        let m = Measure::of(&item, 1)?;
        let held = self.own()?;
        held.reserve()?;
        held.ledger.charge(m.size)?;
        held.items.push(item);
        held.tally.add(m);
        Ok(())
    }

    /// Adds every value of a list or an array at the end.
    ///
    /// # Arguments
    ///
    /// * `other` - The list or array.
    ///
    /// # Errors
    ///
    /// When `other` is neither, or as [`List::push`]; the values before the
    /// refused one stay added.
    fn append(&mut self, other: &Dynamic) -> Result<(), Box<EvalAltResult>> {
        if let Some(list) = other.read_lock::<List>() {
            let held = Rc::clone(&list.0);
            drop(list);
            return held.items.iter().try_for_each(|v| self.push(v.clone()));
        }
        let items = other.as_array_ref().map_err(|typ| {
            EvalAltResult::ErrorMismatchDataType("array".into(), typ.into(), Position::NONE)
        })?;
        items.iter().try_for_each(|v| self.push(v.clone()))
    }

    /// Returns the position of an index, one below 0 counting from the end
    /// as an array's `[i]` does.
    ///
    /// # Arguments
    ///
    /// * `index` - The index.
    ///
    /// # Errors
    ///
    /// Rhai's own error for an index outside an array.
    fn at(&self, index: INT) -> Result<usize, Box<EvalAltResult>> {
        let len = self.0.items.len();
        let at = if index < 0 {
            usize::try_from(index.unsigned_abs())
                .ok()
                .and_then(|back| len.checked_sub(back))
        } else {
            usize::try_from(index).ok().filter(|&at| at < len)
        };
        at.ok_or_else(|| EvalAltResult::ErrorArrayBounds(len, index, Position::NONE).into())
    }

    /// Replaces the value at a position, the old value's count given back
    /// before the new one's is taken, with what the old value releases when
    /// it is itself a list no other copy shares (lists deeper inside it give
    /// theirs back as it drops, after the check); a position past the end
    /// changes nothing, and a refused value leaves the old one.
    ///
    /// # Arguments
    ///
    /// * `at` - The position.
    /// * `item` - The new value.
    ///
    /// # Errors
    ///
    /// As [`List::push`].
    fn set(&mut self, at: usize, item: Dynamic) -> Result<(), Box<EvalAltResult>> {
        if at >= self.0.items.len() {
            return Ok(());
        }
        let item = item.flatten();
        let m = Measure::of(&item, 1)?;
        let held = self.own()?;
        let Some(slot) = held.items.get_mut(at) else {
            return Ok(());
        };
        let old = Measure::of(slot, 1).unwrap_or_default();
        let freed = slot
            .write_lock::<List>()
            .and_then(|mut l| Rc::get_mut(&mut l.0).map(|h| h.cost()))
            .unwrap_or_default();
        held.ledger.swap(old.size.plus(freed), m.size)?;
        if let Some(mut l) = slot.write_lock::<List>()
            && let Some(h) = Rc::get_mut(&mut l.0)
        {
            h.tally = Tally::default();
            h.room = 0;
        }
        *slot = item;
        held.tally.remove(old);
        held.tally.add(m);
        Ok(())
    }

    /// Takes out the values in a range, counting each out, and returns the
    /// first; a list other copies share is rebuilt from the values left
    /// alone.
    ///
    /// # Arguments
    ///
    /// * `from` - The first index.
    /// * `to` - One past the last; a range outside the list takes none,
    ///   and returns `()`.
    ///
    /// # Returns
    ///
    /// The first value taken, or `()`.
    ///
    /// # Errors
    ///
    /// When the values left of a shared list are past the run's budget
    /// ([`Ledger::charge`]), counted before they are copied.
    fn take(&mut self, from: usize, to: usize) -> Result<Dynamic, Box<EvalAltResult>> {
        let items = &self.0.items;
        if from >= to || to > items.len() {
            return Ok(Dynamic::UNIT);
        }
        if Rc::strong_count(&self.0) > 1 {
            let mut tally = self.0.tally;
            for v in items.iter().take(to).skip(from) {
                tally.remove(Measure::of(v, 1).unwrap_or_default());
            }
            let mut left = Array::with_capacity(items.len().saturating_sub(to - from));
            let room = HELD_CELLS.saturating_add(left.capacity());
            self.0.ledger.charge(tally.size.plus(Size::cells(room)))?;
            left.extend(
                items
                    .iter()
                    .take(from)
                    .chain(items.iter().skip(to))
                    .cloned(),
            );
            let first = items.get(from).cloned().unwrap_or_default();
            let ledger = Rc::clone(&self.0.ledger);
            let mut held = Held {
                items: left,
                tally,
                room,
                ledger,
            };
            held.recount();
            *self = Self(Rc::new(held));
            return Ok(first);
        }
        let held = Rc::make_mut(&mut self.0);
        let mut first = None;
        for v in held.items.drain(from..to) {
            let m = Measure::of(&v, 1).unwrap_or_default();
            held.ledger.refund(m.size);
            held.tally.remove(m);
            if first.is_none() {
                first = Some(v);
            }
        }
        held.trim();
        Ok(first.unwrap_or_default())
    }

    /// Replaces every value, measured and counted afresh, what this copy
    /// alone held given back first.
    ///
    /// # Arguments
    ///
    /// * `items` - The new values.
    ///
    /// # Errors
    ///
    /// As [`List::of`]; the list is left as it was.
    fn replace(&mut self, items: Array) -> Result<(), Box<EvalAltResult>> {
        let ledger = Rc::clone(&self.0.ledger);
        let alone = Rc::strong_count(&self.0) == 1;
        let old = if alone {
            self.0.cost()
        } else {
            Size::default()
        };
        ledger.refund(old);
        let next = Self::of(&ledger, items)
            .inspect_err(|_| ledger.held.set(ledger.held.get().plus(old)))?;
        if let Some(held) = Rc::get_mut(&mut self.0) {
            held.tally = Tally::default();
            held.room = 0;
        }
        *self = next;
        Ok(())
    }

    /// Returns the index of the first value from a position on equal to
    /// `value` by Rhai's `==`, or -1, as an array's `index_of` does; values
    /// of another type are unequal. Each comparison gets its own copy of
    /// `value`, since `==` on arrays, maps, blobs and lists takes it.
    ///
    /// # Arguments
    ///
    /// * `ctx` - The call, whose engine compares.
    /// * `value` - The value to find.
    /// * `from` - The position to start at.
    ///
    /// # Errors
    ///
    /// When two values of one type have no `==`, or the request is
    /// cancelled, looked at every [`CANCEL_ROWS`] values.
    fn find(
        &mut self,
        ctx: &NativeCallContext<'_>,
        value: &Dynamic,
        from: usize,
    ) -> Result<INT, Box<EvalAltResult>> {
        let same = |item: &mut Dynamic| match ctx.call_native_fn_raw(
            OP_EQUALS,
            true,
            &mut [&mut *item, &mut value.clone()],
        ) {
            Ok(same) => Ok(same.as_bool().unwrap_or(false)),
            Err(e)
                if item.type_id() != value.type_id()
                    && matches!(*e, EvalAltResult::ErrorFunctionNotFound(..)) =>
            {
                Ok(false)
            }
            Err(e) => Err(e),
        };
        for i in from..self.0.items.len() {
            if i.is_multiple_of(CANCEL_ROWS) && Cancel::raised() {
                return Err(cancelled().into());
            }
            let found = match Rc::get_mut(&mut self.0).and_then(|h| h.items.get_mut(i)) {
                Some(item) => same(item)?,
                None => same(&mut self.0.items.get(i).cloned().unwrap_or_default())?,
            };
            if found {
                return Ok(count(i));
            }
        }
        Ok(-1)
    }

    /// Returns the values' text as an array's, `[1, "a"]`, as [`joined`]
    /// writes it.
    ///
    /// # Arguments
    ///
    /// * `ctx` - The call, whose engine writes each value.
    /// * `cut` - Whether text past a cap ends with a marker instead of an
    ///   error, as [`joined`] does.
    ///
    /// # Returns
    ///
    /// The text.
    ///
    /// # Errors
    ///
    /// As [`joined`].
    fn text(
        &self,
        ctx: &NativeCallContext<'_>,
        cut: bool,
    ) -> Result<ImmutableString, Box<EvalAltResult>> {
        let items = self.0.items.iter().map(|v| (None, v));
        joined(ctx, &self.0.ledger, ("[", "]", Whose::List), cut, items)
    }
}

/// Returns values' text between two brackets, each value written as Rhai's
/// `to_debug` writes it after its key when it has one, comma-separated, as
/// Rhai writes an array or a map.
///
/// The outermost text, printed inside no list, array or map, holds at most
/// [`STRING_MAX`]; a text inside it holds at most what is left of the
/// outer one and fails instead of cutting, so the outermost stops at the
/// first value that does not fit. A list's text inside no other list's
/// holds at most what [`text_cap`] gives too and counts what it printed
/// against the run's [`TEXT_MAX`], once, its marker included, and at least
/// the room it was given when it is cut or fails, which it may have
/// written first; an array's or a map's counts nothing. Past
/// [`DEPTH_MAX`] texts one inside another, the text is the brackets
/// around `...`, read no further, so a value nested deeper prints within
/// the stack and at no cost.
///
/// # Arguments
///
/// * `ctx` - The call, whose engine writes each value.
/// * `ledger` - What the run has printed, the texts being written around
///   this one and the room they leave it.
/// * `brackets` - The text before and after, and whose text it is.
/// * `cut` - Whether the outermost text, past its cap, a value's own error
///   or the request's cancellation, ends with a marker naming why instead
///   of an error, as Rhai's interpolation and string `+`, which hide an
///   error, need: within the cap, or its opening bracket and the marker
///   alone when the cap is too small for the marker.
/// * `items` - The values, each with its key or `None`.
///
/// # Returns
///
/// The text, holding no spare storage.
///
/// # Errors
///
/// When the text passes its cap, checked before each value is written;
/// when the request is cancelled, looked at every [`CANCEL_ROWS`] values;
/// or a value's own error; none when the text is cut instead.
fn joined<'a>(
    ctx: &NativeCallContext<'_>,
    ledger: &Ledger,
    (open, close, whose): (&str, &str, Whose),
    cut: bool,
    items: impl Iterator<Item = (Option<&'a str>, &'a Dynamic)>,
) -> Result<ImmutableString, Box<EvalAltResult>> {
    let depth = ledger.printing.get();
    if depth > DEPTH_MAX {
        return Ok(format!("{open}...{close}").into());
    }
    let room = if depth == 0 {
        (STRING_MAX, Cap::String)
    } else {
        ledger.room.get()
    };
    let counted = match whose {
        Whose::List => !ledger.listing.replace(true),
        Whose::Plain => false,
    };
    let (max, cap) = if counted {
        text_cap(ledger, room)
    } else {
        room
    };
    let mut out = String::from(open);
    ledger.printing.set(depth.saturating_add(1));
    let room = (max.saturating_sub(close.len()), cap);
    let written = write_items(ctx, ledger, &mut out, room, items);
    ledger.printing.set(depth);
    if counted {
        ledger.listing.set(false);
    }
    let mut spent = 0;
    match written {
        Ok(()) => out.push_str(close),
        Err(e) if cut && depth == 0 => {
            spent = max;
            let marker = format!("…[text cut: {e}]");
            let mut keep = max
                .saturating_sub(marker.len())
                .max(open.len())
                .min(out.len());
            while !out.is_char_boundary(keep) {
                keep = keep.saturating_sub(1);
            }
            out.truncate(keep);
            out.push_str(&marker);
        }
        Err(e) => {
            if counted {
                ledger.printed.set(ledger.printed.get().saturating_add(max));
            }
            return Err(e);
        }
    }
    out.shrink_to_fit();
    if counted {
        let charge = out.len().max(spent);
        ledger
            .printed
            .set(ledger.printed.get().saturating_add(charge));
    }
    Ok(out.into())
}

/// Whose text [`joined`] writes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Whose {
    /// A list's, counted against [`TEXT_MAX`].
    List,
    /// An array's or a map's, held by [`STRING_MAX`] alone.
    Plain,
}

/// Writes values' text after `out`'s, as [`joined`] does.
///
/// A string, a key or a blob is written here, no further than the room
/// left; any other value is written as
/// [`debug`] writes it, with the room left handed to it through `ledger`.
///
/// # Arguments
///
/// * `ctx` - The call, whose engine writes each value.
/// * `ledger` - Where the room left is handed to a value's own text.
/// * `out` - The text so far.
/// * `room` - The most bytes the text may hold, a value that would pass
///   them left out whole, and the cap they come from.
/// * `items` - The values, each with its key or `None`.
///
/// # Errors
///
/// As [`joined`] without a cut.
fn write_items<'a>(
    ctx: &NativeCallContext<'_>,
    ledger: &Ledger,
    out: &mut String,
    (max, cap): (usize, Cap),
    items: impl Iterator<Item = (Option<&'a str>, &'a Dynamic)>,
) -> Result<(), Box<EvalAltResult>> {
    if out.len() > max {
        return Err(cap.error().into());
    }
    for (i, (key, item)) in items.enumerate() {
        if i.is_multiple_of(CANCEL_ROWS) && Cancel::raised() {
            return Err(cancelled().into());
        }
        let mark = out.len();
        let mut capped = Capped {
            out: &mut *out,
            max,
        };
        let mut fits = (i == 0 || capped.write_str(", ").is_ok())
            && key.is_none_or(|k| write!(capped, "{k:?}: ").is_ok());
        if !fits {
        } else if let Ok(text) = item.as_immutable_string_ref() {
            fits = write!(capped, "{:?}", text.as_str()).is_ok();
        } else if item.is::<Blob>() {
            fits = write!(capped, "{item:?}").is_ok();
        } else {
            ledger.room.set((max.saturating_sub(capped.out.len()), cap));
            let text = debug(ctx, ledger, item).inspect_err(|_| capped.out.truncate(mark))?;
            fits = capped.write_str(&text).is_ok();
        }
        if !fits {
            out.truncate(mark);
            return Err(cap.error().into());
        }
    }
    Ok(())
}

/// Returns a value's text as Rhai's `to_debug` writes it.
///
/// A list, an array or a map is read in place by [`joined`], so a value
/// elided past [`DEPTH_MAX`] or cut at its room costs no copy and no walk;
/// any other value but a string or a blob, which [`write_items`] writes in
/// place, is copied for Rhai's `to_debug`.
///
/// # Arguments
///
/// * `ctx` - The call, whose engine writes a value that is not a
///   collection.
/// * `ledger` - What the run has printed and the room left.
/// * `item` - The value.
///
/// # Errors
///
/// As [`joined`] without a cut, or the value's own error.
fn debug(
    ctx: &NativeCallContext<'_>,
    ledger: &Ledger,
    item: &Dynamic,
) -> Result<ImmutableString, Box<EvalAltResult>> {
    if let Ok(items) = item.as_array_ref() {
        return plain(ctx, ledger, Plain::Array(&items), false);
    }
    if let Ok(entries) = item.as_map_ref() {
        return plain(ctx, ledger, Plain::Map(&entries), false);
    }
    if let Some(list) = item.read_lock::<List>() {
        return list.text(ctx, false);
    }
    let mut copy = item.clone();
    let text = ctx.call_native_fn_raw(FUNC_TO_DEBUG, true, &mut [&mut copy])?;
    Ok(text.into_immutable_string().unwrap_or_default())
}

/// An array or a map, as [`plain`] prints it.
#[derive(Debug, Clone, Copy)]
enum Plain<'a> {
    /// An array.
    Array(&'a Array),
    /// A map.
    Map(&'a Map),
}

/// Returns an array's or a map's text, as [`joined`] writes it, counted
/// against no run's list text.
///
/// # Arguments
///
/// * `ctx` - The call, whose engine writes each value.
/// * `ledger` - What the run has printed and the room left.
/// * `value` - The array or map.
/// * `cut` - As [`joined`] takes it.
///
/// # Errors
///
/// As [`joined`].
fn plain(
    ctx: &NativeCallContext<'_>,
    ledger: &Ledger,
    value: Plain<'_>,
    cut: bool,
) -> Result<ImmutableString, Box<EvalAltResult>> {
    match value {
        Plain::Array(a) => {
            let items = a.iter().map(|v| (None, v));
            joined(ctx, ledger, ("[", "]", Whose::Plain), cut, items)
        }
        Plain::Map(m) => {
            let items = m.iter().map(|(k, v)| (Some(k.as_str()), v));
            joined(ctx, ledger, ("#{", "}", Whose::Plain), cut, items)
        }
    }
}

/// A text that refuses a write past its cap, so a writer stops as soon
/// as the text is full.
struct Capped<'a> {
    /// The text.
    out: &'a mut String,
    /// The most bytes it may hold.
    max: usize,
}

impl fmt::Write for Capped<'_> {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        if self.out.len().saturating_add(s.len()) > self.max {
            return Err(fmt::Error);
        }
        self.out.push_str(s);
        Ok(())
    }
}

impl io::Write for Capped<'_> {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        let text = std::str::from_utf8(bytes).map_err(io::Error::other)?;
        fmt::Write::write_str(self, text).map_err(io::Error::other)?;
        Ok(bytes.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

/// Returns what an array method gave back, as [`Gives`] says.
///
/// # Arguments
///
/// * `gives` - What it gives back.
/// * `out` - What it returned.
/// * `ledger` - What the lists of the run hold together.
///
/// # Errors
///
/// As [`List::of`], for a new list.
fn give(gives: Gives, out: Dynamic, ledger: &Rc<Ledger>) -> Result<Dynamic, Box<EvalAltResult>> {
    match gives {
        Gives::Value => Ok(out),
        Gives::List => Ok(Dynamic::from(List::of(
            ledger,
            out.into_array().unwrap_or_default(),
        )?)),
    }
}

/// Runs an array method over a list's values, as [`METHODS`] and
/// [`OPERATORS`] register it.
///
/// A list among the arguments is passed as an array to the methods in
/// [`ARRAY_ARGS`].
///
/// # Arguments
///
/// * `ctx` - The call, whose engine runs the method.
/// * `name` - The method.
/// * `effect` - What it does to the values; a function argument makes it
///   [`Effect::Grows`].
/// * `gives` - What it gives back.
/// * `list` - The list.
/// * `rest` - The method's arguments.
///
/// # Returns
///
/// What the method gave back, a list for an array, as [`give`] makes it.
///
/// # Errors
///
/// The method's own error, a copy of the values past the run's budget,
/// counted before it is made, the refusal of a function's name where
/// [`BY_NAME`] has an overload taking one, the cancellation of the request,
/// or the list's limits on what it returns or leaves; a refused change
/// leaves the list as it was.
fn delegate(
    ctx: &NativeCallContext<'_>,
    name: &str,
    effect: Effect,
    gives: Gives,
    list: &mut List,
    mut rest: Vec<Dynamic>,
) -> Result<Dynamic, Box<EvalAltResult>> {
    if Cancel::raised() {
        return Err(cancelled().into());
    }
    let ledger = Rc::clone(&list.0.ledger);
    let arrays = ARRAY_ARGS.contains(&name);
    let lists = rest
        .iter()
        .filter_map(|a| a.read_lock::<List>().filter(|_| arrays).map(|l| l.copied()))
        .fold(Size::default(), Size::plus);
    let _lists = ledger.lend(lists)?;
    for a in &mut rest {
        let items = a
            .read_lock::<List>()
            .filter(|_| arrays)
            .map(|l| l.0.items.clone());
        *a = match items {
            Some(items) => items.into(),
            None => std::mem::take(a).flatten(),
        };
    }
    if BY_NAME.contains(&name) && rest.first().is_some_and(Dynamic::is_string) {
        return Err(by_name(name).into());
    }
    let effect = if rest.iter().any(Dynamic::is_fnptr) {
        Effect::Grows
    } else {
        effect
    };
    let mut call = |items: Array| {
        let mut array = Dynamic::from_array(items);
        let out = {
            let mut refs: Vec<&mut Dynamic> =
                iter::once(&mut array).chain(rest.iter_mut()).collect();
            ctx.call_native_fn_raw(name, true, &mut refs)
        };
        (array.into_array().unwrap_or_default(), out)
    };
    let out = match effect {
        Effect::Reads => match Rc::get_mut(&mut list.0) {
            Some(held) => {
                let (items, out) = call(std::mem::take(&mut held.items));
                held.items = items;
                out
            }
            None => {
                let _copy = ledger.lend(list.copied())?;
                call(list.0.items.clone()).1
            }
        },
        Effect::Moves => {
            let held = list.own()?;
            let (items, out) = call(std::mem::take(&mut held.items));
            held.items = items;
            held.settle()?;
            out
        }
        Effect::Grows => {
            let copy = ledger.lend(list.copied())?;
            let (items, out) = call(list.0.items.clone());
            drop(copy);
            list.replace(items)?;
            out
        }
    }?;
    give(gives, out, &list.0.ledger)
}

/// Answers a list's `index_of` as an array's does: the index of the first
/// value from `start` on equal to `value`, or that a function given as
/// `value` accepts, else -1; a string is a value to find.
///
/// # Arguments
///
/// * `ctx` - The call, whose engine compares or runs the function.
/// * `list` - The list.
/// * `value` - The value or function.
/// * `start` - The index to start at, as [`clamp`] reads it.
///
/// # Errors
///
/// As [`List::find`] and [`delegate`].
fn index_of(
    ctx: &NativeCallContext<'_>,
    list: &mut List,
    value: Dynamic,
    start: INT,
) -> Result<Dynamic, Box<EvalAltResult>> {
    if value.is_fnptr() {
        let rest = vec![value, Dynamic::from_int(start)];
        return delegate(ctx, "index_of", Effect::Reads, Gives::Value, list, rest);
    }
    let from = clamp(list.0.items.len(), start);
    list.find(ctx, &value, from).map(Dynamic::from_int)
}

/// Runs an array operator or `append` with an array on the left and a
/// list on the right, the list passed as an array.
///
/// # Arguments
///
/// * `ctx` - The call, whose engine runs the operator.
/// * `name` - The array's call: the operator, or `append`.
/// * `gives` - What it gives back.
/// * `left` - The array.
/// * `right` - The list.
///
/// # Errors
///
/// The operator's own error, or as [`List::of`] for a new list.
fn flipped(
    ctx: &NativeCallContext<'_>,
    name: &str,
    gives: Gives,
    left: &mut Array,
    right: &List,
) -> Result<Dynamic, Box<EvalAltResult>> {
    let _copy = right.0.ledger.lend(right.copied())?;
    let mut array = Dynamic::from_array(std::mem::take(left));
    let mut items = Dynamic::from_array(right.0.items.clone());
    let out = ctx.call_native_fn_raw(name, true, &mut [&mut array, &mut items]);
    *left = array.into_array().unwrap_or_default();
    give(gives, out?, &right.0.ledger)
}

/// Returns the registration of a call that changes the list or array it
/// is called on, which Rhai refuses on a constant.
///
/// # Arguments
///
/// * `name` - The call.
fn changing(name: &str) -> FuncRegistration {
    FuncRegistration::new(name).with_purity(false)
}

/// Registers the list type and its own methods.
///
/// # Arguments
///
/// * `engine` - The engine.
fn register_methods(engine: &mut Engine) {
    engine.register_type_with_name::<List>("List");
    engine.register_iterator::<List>();
    engine.register_get("len", |l: &mut List| count(l.0.items.len()));
    engine.register_fn("len", |l: &mut List| count(l.0.items.len()));
    engine.register_get("is_empty", |l: &mut List| l.0.items.is_empty());
    engine.register_fn("is_empty", |l: &mut List| l.0.items.is_empty());
    engine.register_indexer_get(|l: &mut List, i: INT| {
        Ok::<_, Box<EvalAltResult>>(l.0.items.get(l.at(i)?).cloned().unwrap_or_default())
    });
    engine.register_indexer_set(|l: &mut List, i: INT, v: Dynamic| {
        let at = l.at(i)?;
        l.set(at, v)
    });
    engine.register_fn("get", |l: &mut List, i: INT| {
        let at = clamp(l.0.items.len(), i);
        l.0.items.get(at).cloned().unwrap_or_default()
    });
    engine.register_fn("to_array", |l: &mut List| {
        let _copy = l.0.ledger.lend(l.copied())?;
        Ok::<_, Box<EvalAltResult>>(l.0.items.clone())
    });
    changing("set").register_into_engine(engine, |l: &mut List, i: INT, v: Dynamic| {
        let at = clamp(l.0.items.len(), i);
        l.set(at, v)
    });
    changing("push").register_into_engine(engine, |l: &mut List, v: Dynamic| l.push(v));
    changing("append").register_into_engine(engine, |l: &mut List, v: Dynamic| l.append(&v));
    changing("+=").register_into_engine(engine, |l: &mut List, v: Dynamic| {
        if v.is_array() || v.is::<List>() {
            l.append(&v)
        } else {
            l.push(v)
        }
    });
    changing("pop").register_into_engine(engine, |l: &mut List| {
        let len = l.0.items.len();
        l.take(len.saturating_sub(1), len)
    });
    changing("shift").register_into_engine(engine, |l: &mut List| l.take(0, 1));
    changing("remove").register_into_engine(engine, |l: &mut List, i: INT| match l.at(i) {
        Ok(at) => l.take(at, at.saturating_add(1)),
        Err(_) => Ok(Dynamic::UNIT),
    });
    changing("truncate").register_into_engine(engine, |l: &mut List, n: INT| {
        let len = l.0.items.len();
        let keep = usize::try_from(n).unwrap_or(if n < 0 { 0 } else { usize::MAX });
        l.take(keep.min(len), len).map(drop)
    });
    changing("clear").register_into_engine(engine, |l: &mut List| {
        let len = l.0.items.len();
        l.take(0, len).map(drop)
    });
    engine.register_fn(
        "contains",
        |ctx: NativeCallContext<'_>, l: &mut List, v: Dynamic| {
            Ok::<_, Box<EvalAltResult>>(l.find(&ctx, &v, 0)? >= 0)
        },
    );
    engine.register_fn(
        "index_of",
        |ctx: NativeCallContext<'_>, l: &mut List, v: Dynamic| index_of(&ctx, l, v, 0),
    );
    engine.register_fn(
        "index_of",
        |ctx: NativeCallContext<'_>, l: &mut List, v: Dynamic, start: INT| {
            index_of(&ctx, l, v, start)
        },
    );
}

/// Registers the array methods and operators a list answers by running
/// the array's own, and the bounded printing of lists, arrays and maps.
///
/// # Arguments
///
/// * `engine` - The engine.
/// * `ledger` - What the lists of the run hold and print, through which
///   the printers of arrays and maps hand a list inside them its room.
fn register_delegated(engine: &mut Engine, ledger: &Rc<Ledger>) {
    for &(name, effect, gives) in METHODS {
        let pure = match effect {
            Effect::Reads => true,
            Effect::Moves | Effect::Grows => false,
        };
        let reg = || FuncRegistration::new(name).with_purity(pure);
        reg().register_into_engine(engine, move |ctx: NativeCallContext<'_>, l: &mut List| {
            delegate(&ctx, name, effect, gives, l, Vec::new())
        });
        reg().register_into_engine(
            engine,
            move |ctx: NativeCallContext<'_>, l: &mut List, a: Dynamic| {
                delegate(&ctx, name, effect, gives, l, vec![a])
            },
        );
        reg().register_into_engine(
            engine,
            move |ctx: NativeCallContext<'_>, l: &mut List, a: Dynamic, b: Dynamic| {
                delegate(&ctx, name, effect, gives, l, vec![a, b])
            },
        );
        reg().register_into_engine(
            engine,
            move |ctx: NativeCallContext<'_>, l: &mut List, a: Dynamic, b: Dynamic, c: Dynamic| {
                delegate(&ctx, name, effect, gives, l, vec![a, b, c])
            },
        );
    }
    for &(name, gives) in OPERATORS {
        engine.register_fn(
            name,
            move |ctx: NativeCallContext<'_>, l: &mut List, r: List| {
                delegate(&ctx, name, Effect::Reads, gives, l, vec![Dynamic::from(r)])
            },
        );
        engine.register_fn(
            name,
            move |ctx: NativeCallContext<'_>, l: &mut List, r: Array| {
                delegate(&ctx, name, Effect::Reads, gives, l, vec![r.into()])
            },
        );
        engine.register_fn(
            name,
            move |ctx: NativeCallContext<'_>, a: &mut Array, r: List| {
                flipped(&ctx, name, gives, a, &r)
            },
        );
    }
    changing("append").register_into_engine(
        engine,
        |ctx: NativeCallContext<'_>, a: &mut Array, r: List| {
            flipped(&ctx, "append", Gives::Value, a, &r)
        },
    );
    for (name, cut) in [
        ("print", false),
        ("debug", false),
        ("to_string", true),
        ("to_debug", true),
    ] {
        engine.register_fn(name, move |ctx: NativeCallContext<'_>, l: &mut List| {
            l.text(&ctx, cut)
        });
        let l = Rc::clone(ledger);
        engine.register_fn(name, move |ctx: NativeCallContext<'_>, a: &mut Array| {
            plain(&ctx, &l, Plain::Array(a), cut)
        });
        let l = Rc::clone(ledger);
        engine.register_fn(name, move |ctx: NativeCallContext<'_>, m: &mut Map| {
            plain(&ctx, &l, Plain::Map(m), cut)
        });
    }
}

/// Registers the list type, its methods, and the calls that return one:
/// `list`, `functions`, `entries`, `imports`, `exports`.
///
/// # Arguments
///
/// * `engine` - The engine.
/// * `host` - What the calls read and where the run's budget is kept.
pub(super) fn register(engine: &mut Engine, host: &Rc<Host>) {
    register_methods(engine);
    register_delegated(engine, &host.lists);
    let h = Rc::clone(host);
    engine.register_fn("list", move || List::of(&h.lists, Array::new()));
    let h = Rc::clone(host);
    engine.register_fn("to_json", |m: &mut Map| to_json(m));
    engine.register_fn("functions", move || {
        h.list(h.analysis.functions.iter(), |f| {
            Some(h.function_map(f, Edges::Omitted))
        })
    });
    let h = Rc::clone(host);
    engine.register_fn("functions", move |filter: &str| h.named(filter));
    let h = Rc::clone(host);
    engine.register_fn("entries", move || {
        h.list(h.analysis.functions.iter(), |f| {
            Some(Dynamic::from_int(int(f.entry)))
        })
    });
    for (call, kind) in [
        ("imports", SymbolKind::Import),
        ("exports", SymbolKind::Export),
    ] {
        let h = Rc::clone(host);
        engine.register_fn(call, move || {
            h.list(h.program.symbols.iter(), |s| {
                (s.kind == kind).then(|| {
                    super::map(vec![
                        ("name", s.name.clone().into()),
                        ("at", Dynamic::from_int(int(s.addr))),
                    ])
                })
            })
        });
    }
}

#[cfg(test)]
mod tests;
