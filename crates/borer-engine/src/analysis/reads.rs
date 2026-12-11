//! The overlay facts a memoized result read, so an edit lets go of only the
//! results that read what it changed.
//!
//! Each map of an [`Overlay`] is a [`Tracked`] map. Looking one key up
//! ([`Tracked::get`], [`Tracked::contains_key`]) notes that key as read;
//! every other read (iterating, borrowing the whole map) notes the whole
//! field. A note goes to the result being built on this thread, the top of
//! a per-thread stack of [`Frame`]s that [`recording`] pushes around each
//! build in [`super::Derived`]. A result built inside another's build adds
//! its reads to the outer one, built or found, so what an outer result
//! read includes what it took from inner ones. A thread a build spawns
//! takes the build's frame along ([`Handle`]), so work spread across cores
//! is noted too.
//!
//! A whole-program index read under the names (the methods of each class,
//! the functions going by each name) reads every name, so a result that
//! took it would read every name too. Where a result looks the index up by
//! one value, it takes the index unnoted ([`unnoted`]) and notes the value
//! instead: the class it looked up ([`note_class`]), or the body whose
//! `name(` calls it matched ([`note_body`]).
//!
//! An edit is the facts that differ between two overlays ([`Edit`]): the
//! keys whose entries were added, removed or changed, by field, and for a
//! renamed address its class and the call to it by name, before and after.
//! A result
//! whose reads miss every one of them reads the same facts under the
//! new overlay as under the old, and a result is a pure function of what
//! it reads, so it is the same result. That makes the read-set the granularity
//! of invalidation and the fingerprint only the key it is filed under.
//!
//! A read-set holds its keys sorted, as a byte string of variable-length
//! gaps between them ([`Reads::keys`]): an address a few bytes past the one
//! before it costs one or two bytes. A large read-set another build takes
//! (a whole-program index reads every function's name) is not copied into
//! it but held by reference ([`SHARED_KEYS_MIN`]), so taking it costs a
//! handle, not its keys again. Keys that are not addresses (a type's
//! name, a class) are folded to 64 bits by a seedless hash, so two
//! keys may share a fact; that only lets go of a result that did not need
//! to go.

use std::borrow::Borrow;
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::marker::PhantomData;
use std::ops::{Deref, DerefMut};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, PoisonError};

use crate::fxmap::FxHashSet;

use super::{Analysis, Overlay};

/// One kind of fact a result reads: a map of an [`Overlay`] by its key, or
/// a value names take.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Field {
    /// [`Overlay::names`], by address.
    Names,
    /// [`Overlay::comments`], by address.
    Comments,
    /// [`Overlay::types`], by the type's name.
    Types,
    /// [`Overlay::applied`], by address.
    Applied,
    /// [`Overlay::prototypes`], by function entry.
    Prototypes,
    /// [`Overlay::vars`], by function entry.
    Vars,
    /// [`Overlay::enums`], by the encoding function's name.
    Enums,
    /// The functions a name qualifies with a class
    /// ([`super::classes::class_of`]), by the class.
    Class,
    /// [`Overlay::fields`], by the class's name.
    Fields,
    /// The functions going by a name, by the name ([`note_name`]).
    Name,
}

impl Field {
    /// Every field, in order; a field's place is its code in
    /// [`Reads::keys`].
    const ALL: [Self; 10] = [
        Self::Names,
        Self::Comments,
        Self::Types,
        Self::Applied,
        Self::Prototypes,
        Self::Vars,
        Self::Enums,
        Self::Class,
        Self::Fields,
        Self::Name,
    ];

    /// The field's bit in a mask of fields, by its [`Field::code`].
    const fn bit(self) -> u16 {
        1 << self.code()
    }

    /// The field's code in [`Reads::keys`], its place in [`Field::ALL`].
    const fn code(self) -> u8 {
        match self {
            Self::Names => 0,
            Self::Comments => 1,
            Self::Types => 2,
            Self::Applied => 3,
            Self::Prototypes => 4,
            Self::Vars => 5,
            Self::Enums => 6,
            Self::Class => 7,
            Self::Fields => 8,
            Self::Name => 9,
        }
    }
}

/// Names the [`Field`] a [`Tracked`] map is, in its type.
pub trait Tag {
    /// The field.
    const FIELD: Field;
}

/// Declares the zero-sized [`Tag`] of each field.
macro_rules! tags {
    ($($(#[$doc:meta])* $tag:ident => $field:ident;)*) => {$(
        $(#[$doc])*
        #[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
        pub struct $tag;

        impl Tag for $tag {
            const FIELD: Field = Field::$field;
        }
    )*};
}

tags! {
    /// The tag of [`Overlay::names`].
    NamesTag => Names;
    /// The tag of [`Overlay::comments`].
    CommentsTag => Comments;
    /// The tag of [`Overlay::types`].
    TypesTag => Types;
    /// The tag of [`Overlay::applied`].
    AppliedTag => Applied;
    /// The tag of [`Overlay::prototypes`].
    PrototypesTag => Prototypes;
    /// The tag of [`Overlay::vars`].
    VarsTag => Vars;
    /// The tag of [`Overlay::enums`].
    EnumsTag => Enums;
    /// The tag of [`Overlay::fields`].
    FieldsTag => Fields;
}

/// A map key folded to the 64 bits a read-set holds.
pub trait FactKey {
    /// Returns the key's fact: an address as itself, text by a seedless
    /// hash of its bytes.
    fn fact(&self) -> u64;
}

impl FactKey for u64 {
    fn fact(&self) -> u64 {
        *self
    }
}

/// The FNV-1a 64-bit offset basis, where a text's fact starts.
const FNV_BASIS: u64 = 0xcbf2_9ce4_8422_2325;

/// The FNV-1a 64-bit prime, each byte of a text's fact multiplied in.
const FNV_PRIME: u64 = 0x0000_0100_0000_01b3;

impl FactKey for str {
    fn fact(&self) -> u64 {
        self.bytes()
            .fold(FNV_BASIS, |h, b| (h ^ u64::from(b)).wrapping_mul(FNV_PRIME))
    }
}

impl FactKey for String {
    fn fact(&self) -> u64 {
        self.as_str().fact()
    }
}

/// A map of an [`Overlay`] that notes what a build reads of it.
///
/// A key looked up is noted as that key; anything else that reads the map
/// (through [`Deref`], [`DerefMut`] or iteration) is noted as the whole
/// field, so no read goes unnoted. Writing through [`DerefMut`] notes the
/// whole field too, since a write can read (an `insert` returns the entry
/// it replaced).
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(
    transparent,
    bound(serialize = "K: serde::Serialize + Ord, V: serde::Serialize")
)]
#[serde(bound(deserialize = "K: serde::Deserialize<'de> + Ord, V: serde::Deserialize<'de>"))]
pub struct Tracked<K, V, T> {
    /// The entries.
    map: BTreeMap<K, V>,
    /// Which field the map is.
    #[serde(skip)]
    tag: PhantomData<T>,
}

impl<K, V, T> Default for Tracked<K, V, T> {
    fn default() -> Self {
        Self {
            map: BTreeMap::new(),
            tag: PhantomData,
        }
    }
}

impl<K, V, T> From<BTreeMap<K, V>> for Tracked<K, V, T> {
    fn from(map: BTreeMap<K, V>) -> Self {
        Self {
            map,
            tag: PhantomData,
        }
    }
}

impl<K: Ord, V, T> FromIterator<(K, V)> for Tracked<K, V, T> {
    fn from_iter<I: IntoIterator<Item = (K, V)>>(iter: I) -> Self {
        BTreeMap::from_iter(iter).into()
    }
}

impl<K: Ord, V, T: Tag> Tracked<K, V, T> {
    /// Returns the entry at `key`, noting the key as read.
    ///
    /// # Arguments
    ///
    /// * `key` - The key, or a borrowed form of it.
    ///
    /// # Returns
    ///
    /// The entry, `None` when there is none.
    pub fn get<Q>(&self, key: &Q) -> Option<&V>
    where
        K: Borrow<Q>,
        Q: Ord + FactKey + ?Sized,
    {
        note(T::FIELD, key.fact());
        self.map.get(key)
    }

    /// Tells whether there is an entry at `key`, noting the key as read.
    ///
    /// # Arguments
    ///
    /// * `key` - The key, or a borrowed form of it.
    pub fn contains_key<Q>(&self, key: &Q) -> bool
    where
        K: Borrow<Q>,
        Q: Ord + FactKey + ?Sized,
    {
        note(T::FIELD, key.fact());
        self.map.contains_key(key)
    }
}

impl<K, V, T> Tracked<K, V, T> {
    /// Returns the entries without noting a read: for keying a memo by the
    /// overlay ([`Overlay::fingerprint`]), copying it, and telling two
    /// overlays apart ([`Edit::between`]), none of which reaches a result,
    /// and for a view passing over the blocks no comment falls in, whose
    /// text already read every comment it shows
    /// (`said::notes`).
    #[must_use]
    pub(crate) const fn raw(&self) -> &BTreeMap<K, V> {
        &self.map
    }
}

impl<K, V, T: Tag> Deref for Tracked<K, V, T> {
    type Target = BTreeMap<K, V>;

    fn deref(&self) -> &Self::Target {
        note_whole(T::FIELD);
        &self.map
    }
}

impl<K, V, T: Tag> DerefMut for Tracked<K, V, T> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        note_whole(T::FIELD);
        &mut self.map
    }
}

impl<'a, K, V, T: Tag> IntoIterator for &'a Tracked<K, V, T> {
    type Item = (&'a K, &'a V);
    type IntoIter = std::collections::btree_map::Iter<'a, K, V>;

    fn into_iter(self) -> Self::IntoIter {
        note_whole(T::FIELD);
        self.map.iter()
    }
}

impl<K, V, T: Tag> IntoIterator for Tracked<K, V, T> {
    type Item = (K, V);
    type IntoIter = std::collections::btree_map::IntoIter<K, V>;

    fn into_iter(self) -> Self::IntoIter {
        note_whole(T::FIELD);
        self.map.into_iter()
    }
}

/// Bits of a value each byte of a [`put_varint`] value carries.
const VARINT_BITS: u32 = 7;

/// The bits of a [`put_varint`] byte that carry the value.
const VARINT_LOW: u8 = 0x7f;

/// The bit of a [`put_varint`] byte set when more bytes follow.
const VARINT_MORE: u8 = 0x80;

/// Appends `v` to `out` seven bits a byte, low bits first, the top bit of
/// each byte but the last set.
///
/// # Arguments
///
/// * `out` - The byte string.
/// * `v` - The value.
fn put_varint(out: &mut Vec<u8>, mut v: u64) {
    loop {
        let low = crate::num::lo8(v) & VARINT_LOW;
        v >>= VARINT_BITS;
        if v == 0 {
            out.push(low);
            return;
        }
        out.push(low | VARINT_MORE);
    }
}

/// Reads one value [`put_varint`] wrote, advancing `at`.
///
/// # Arguments
///
/// * `bytes` - The byte string.
/// * `at` - Where the value starts; left past it.
///
/// # Returns
///
/// The value, or `None` past the end.
fn take_varint(bytes: &[u8], at: &mut usize) -> Option<u64> {
    let mut v = 0_u64;
    let mut shift = 0_u32;
    loop {
        let b = *bytes.get(*at)?;
        *at += 1;
        v |= u64::from(b & VARINT_LOW).checked_shl(shift)?;
        if b & VARINT_MORE == 0 {
            return Some(v);
        }
        shift += VARINT_BITS;
    }
}

/// Keys a read-set must name for a build that takes it to hold it by
/// reference instead of copying its keys ([`absorb`]).
///
/// The read-set of an index over every function names one key a function,
/// tens of thousands on a large binary; copied into each result that took
/// it, it outweighed the result and was hashed and sorted again per build.
const SHARED_KEYS_MIN: usize = 256;

/// The overlay facts one result read: frozen from a [`Frame`] when its
/// build ends.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct Reads {
    /// Fields read whole, as [`Field::bit`]s.
    whole: u16,
    /// How many keys [`Reads::keys`] holds.
    len: usize,
    /// The keys read, sorted by field then key: for each field read by key,
    /// its [`Field::code`] byte, the count of its keys, its first key, and
    /// the gap from each key to the next, each count, key and gap a
    /// [`put_varint`] value.
    keys: Box<[u8]>,
    /// The bodies whose `name(` calls the result looked names up by
    /// ([`note_body`]).
    texts: Box<[Arc<str>]>,
    /// Bytes of the bodies the build itself noted, not those it took with
    /// another result, which that result counts.
    own_texts: usize,
    /// The large read-sets of results the build took, held whole instead of
    /// copied into `keys` ([`SHARED_KEYS_MIN`]); their whole fields and
    /// bodies are in `whole` and `texts` already.
    shared: Box<[Arc<Reads>]>,
}

impl Reads {
    /// Returns the heap bytes the read-set holds of its own: its keys, the
    /// handles of its bodies and shared read-sets, and the bodies its build
    /// noted itself. A shared read-set counts with the result that built it,
    /// so once that result is let go a result still holding it is charged
    /// less than it keeps alive. Charging each holder the keys instead was
    /// what made a text weigh its whole index and the memo let texts go
    /// that callers then built again.
    #[must_use]
    pub fn bytes(&self) -> usize {
        self.keys.len() + size_of_val(&*self.texts) + size_of_val(&*self.shared) + self.own_texts
    }

    /// Returns how many keys the read-set names, its own and its shared
    /// read-sets' (a key two of them name counts twice).
    #[must_use]
    pub fn len(&self) -> usize {
        self.shared
            .iter()
            .fold(self.len, |n, s| n.saturating_add(s.len()))
    }

    /// Tells whether the read-set or one it holds shared names `key`.
    ///
    /// # Arguments
    ///
    /// * `hit` - Tells whether a key is one sought.
    fn any_key(&self, hit: &dyn Fn(&(Field, u64)) -> bool) -> bool {
        self.keys().any(|k| hit(&k)) || self.shared.iter().any(|s| s.any_key(hit))
    }

    /// Tells whether the read-set names no key, no whole field and no body.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.whole == 0 && self.len == 0 && self.texts.is_empty() && self.shared.is_empty()
    }

    /// Tells whether `field` was read whole.
    ///
    /// # Arguments
    ///
    /// * `field` - The field.
    #[must_use]
    pub const fn whole(&self, field: Field) -> bool {
        self.whole & field.bit() != 0
    }

    /// Returns the keys read, sorted by field then key, but not those of
    /// the read-sets held shared.
    ///
    /// # Returns
    ///
    /// Each key with its field, decoded from [`Reads::keys`] as it is
    /// asked for.
    pub fn keys(&self) -> impl Iterator<Item = (Field, u64)> + '_ {
        let mut at = 0;
        let mut field = None;
        let mut left = 0_u64;
        let mut key = 0_u64;
        std::iter::from_fn(move || {
            if left == 0 {
                let code = *self.keys.get(at)?;
                at += 1;
                field = Field::ALL.get(usize::from(code)).copied();
                left = take_varint(&self.keys, &mut at)?;
                key = take_varint(&self.keys, &mut at)?;
            } else {
                key = key.wrapping_add(take_varint(&self.keys, &mut at)?);
            }
            left -= 1;
            Some((field?, key))
        })
    }
}

/// What many results read of the overlay, summed
/// ([`super::Derived::read_stats`]).
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct ReadStats {
    /// Results counted.
    pub results: usize,
    /// Keys their read-sets name, summed.
    pub keys: usize,
    /// Heap bytes their read-sets hold, summed.
    pub bytes: usize,
    /// Results that read [`Overlay::names`] whole, so any rename lets them
    /// go.
    pub names_whole: usize,
}

impl ReadStats {
    /// Returns the sums with one more result's reads added.
    ///
    /// # Arguments
    ///
    /// * `reads` - What the result read.
    #[must_use]
    pub fn with(self, reads: &Reads) -> Self {
        Self {
            results: self.results + 1,
            keys: self.keys + reads.len(),
            bytes: self.bytes + reads.bytes(),
            names_whole: self.names_whole + usize::from(reads.whole(Field::Names)),
        }
    }
}

/// What a build has read so far, shared by the threads it runs on.
#[derive(Debug, Default)]
struct Frame {
    /// Fields read whole, as [`Field::bit`]s.
    whole: u16,
    /// Keys read.
    keys: FxHashSet<(Field, u64)>,
    /// Bodies looked names up by, each once.
    texts: Vec<Arc<str>>,
    /// Bytes of the bodies the build itself noted.
    own_texts: usize,
    /// Large read-sets taken, each once ([`SHARED_KEYS_MIN`]).
    shared: Vec<Arc<Reads>>,
}

impl Frame {
    /// Freezes what was read into a [`Reads`], keys in order.
    ///
    /// # Returns
    ///
    /// The read-set, its keys encoded as [`Reads::keys`] says.
    fn freeze(self) -> Reads {
        let mut sorted: Vec<(Field, u64)> = self.keys.into_iter().collect();
        sorted.sort_unstable();
        let mut keys = Vec::new();
        for run in sorted.chunk_by(|a, b| a.0 == b.0) {
            let Some(&(field, first)) = run.first() else {
                continue;
            };
            keys.push(field.code());
            put_varint(&mut keys, crate::num::from_usize(run.len()));
            put_varint(&mut keys, first);
            for pair in run.windows(2) {
                if let [(_, a), (_, b)] = pair {
                    put_varint(&mut keys, b - a);
                }
            }
        }
        Reads {
            whole: self.whole,
            len: sorted.len(),
            keys: keys.into_boxed_slice(),
            texts: self.texts.into_boxed_slice(),
            own_texts: self.own_texts,
            shared: self.shared.into_boxed_slice(),
        }
    }

    /// Holds a large read-set by reference, unless the frame holds it
    /// already.
    ///
    /// # Arguments
    ///
    /// * `reads` - The read-set.
    fn add_shared(&mut self, reads: &Arc<Reads>) {
        if !self.shared.iter().any(|s| Arc::ptr_eq(s, reads)) {
            self.shared.push(Arc::clone(reads));
        }
    }

    /// Adds a body, unless the frame holds it already.
    ///
    /// # Arguments
    ///
    /// * `text` - The body.
    fn add_text(&mut self, text: &Arc<str>) {
        if !self.texts.iter().any(|t| Arc::ptr_eq(t, text)) {
            self.texts.push(Arc::clone(text));
        }
    }
}

/// A frame shared between the threads of one build.
type Shared = Arc<Mutex<Frame>>;

thread_local! {
    /// The frames of the builds running on this thread, innermost last.
    static FRAMES: RefCell<Vec<Shared>> = const { RefCell::new(Vec::new()) };
}

/// Applies `f` to the innermost frame on this thread, when a build runs.
///
/// # Arguments
///
/// * `f` - Adds to the frame.
fn with_top(f: impl FnOnce(&mut Frame)) {
    FRAMES.with(|frames| {
        if let Some(top) = frames.borrow().last() {
            f(&mut top.lock().unwrap_or_else(PoisonError::into_inner));
        }
    });
}

/// Notes `key` of `field` as read by the build running on this thread.
///
/// # Arguments
///
/// * `field` - The overlay map.
/// * `key` - The key's [`FactKey::fact`].
fn note(field: Field, key: u64) {
    with_top(|frame| {
        frame.keys.insert((field, key));
    });
}

/// Notes `field` as read whole by the build running on this thread.
///
/// # Arguments
///
/// * `field` - The overlay map.
fn note_whole(field: Field) {
    with_top(|frame| frame.whole |= field.bit());
}

/// Notes that the build running on this thread took the functions a name
/// qualifies with `class` from an index it took [`unnoted`].
///
/// # Arguments
///
/// * `class` - The class, as [`super::classes::class_of`] spells it.
pub(crate) fn note_class(class: &str) {
    note(Field::Class, class.fact());
}

/// Notes that the build running on this thread took the functions going
/// by `name` from an index it took [`unnoted`]; a rename to or from `name`
/// lets the build go ([`Edit::touches`]).
///
/// # Arguments
///
/// * `name` - The name as the build looked it up, the display name or as a
///   text spells it.
pub(crate) fn note_name(name: &str) {
    note(Field::Name, name.fact());
}

/// Notes that the build running on this thread took, from an index it took
/// [`unnoted`], the functions going by every display name `name` for which
/// `name(` occurs in `body`.
///
/// # Arguments
///
/// * `body` - The text whose calls were looked up.
pub(crate) fn note_body(body: &Arc<str>) {
    with_top(|frame| {
        frame.own_texts += body.len();
        frame.add_text(body);
    });
}

/// Adds what a result read to the build running on this thread, which
/// took that result.
///
/// A read-set of [`SHARED_KEYS_MIN`] keys or more is held by reference;
/// a smaller one's keys are copied, and the read-sets it holds shared are
/// held by reference too.
///
/// # Arguments
///
/// * `reads` - What the result read.
pub(crate) fn absorb(reads: &Arc<Reads>) {
    if reads.is_empty() {
        return;
    }
    with_top(|frame| {
        frame.whole |= reads.whole;
        for text in &reads.texts {
            frame.add_text(text);
        }
        if reads.len >= SHARED_KEYS_MIN {
            frame.add_shared(reads);
            return;
        }
        frame.keys.extend(reads.keys());
        for s in &reads.shared {
            frame.add_shared(s);
        }
    });
}

/// Pops this thread's innermost frame when dropped, so a build that
/// unwinds leaves the stack as it found it.
struct Pop;

impl Drop for Pop {
    fn drop(&mut self) {
        FRAMES.with(|frames| frames.borrow_mut().pop());
    }
}

/// Runs `f` with `frame` as this thread's innermost frame.
///
/// # Arguments
///
/// * `frame` - Collects what `f` reads.
/// * `f` - The work.
///
/// # Returns
///
/// What `f` returned.
fn within<R>(frame: Shared, f: impl FnOnce() -> R) -> R {
    FRAMES.with(|frames| frames.borrow_mut().push(frame));
    let _pop = Pop;
    f()
}

/// Runs a build, noting what it reads.
///
/// # Arguments
///
/// * `make` - The build.
///
/// # Returns
///
/// What `make` returned, and the overlay facts it and every result it took
/// read.
pub(crate) fn recording<R>(make: impl FnOnce() -> R) -> (R, Arc<Reads>) {
    let frame = Shared::default();
    let value = within(Arc::clone(&frame), make);
    let frame = std::mem::take(&mut *frame.lock().unwrap_or_else(PoisonError::into_inner));
    (value, Arc::new(frame.freeze()))
}

/// Runs `f` without noting what it reads into the build running on this
/// thread.
///
/// For taking a whole-program index the build then looks up by one value,
/// which it notes itself ([`note_class`], [`note_body`]).
///
/// # Arguments
///
/// * `f` - Takes the index.
///
/// # Returns
///
/// What `f` returned.
pub(crate) fn unnoted<R>(f: impl FnOnce() -> R) -> R {
    within(Shared::default(), f)
}

/// The build running on one thread, the cancel flag
/// ([`crate::cancel::Cancel`]), the progress ([`crate::progress::Progress`])
/// and the worker cap ([`crate::progress::Workers`]) in force there.
///
/// A thread it spawns takes them to note its reads into, to stop with, to
/// report to and to spread as few threads as on, and brings back whether it
/// saw the flag raised ([`Handle::scope`]).
#[derive(Debug, Clone, Default)]
pub(crate) struct Handle {
    /// The build whose read-set the spawned thread notes into.
    frame: Option<Shared>,
    /// The cancel flag the spawned thread stops with.
    cancel: Option<crate::cancel::Cancel>,
    /// The progress the spawned thread reports to.
    progress: Option<crate::progress::Progress>,
    /// The cap on the threads the spawned thread's sweeps spread over.
    workers: Option<crate::progress::Workers>,
    /// Set when the spawning thread or a spawned thread saw the flag
    /// raised ([`crate::cancel::Cancel::seen`]).
    seen: Arc<AtomicBool>,
}

impl Handle {
    /// Runs `f` with a handle on this thread's build, cancel flag, progress
    /// and worker cap, for `f` to give the threads it spawns and joins;
    /// once `f` returns or unwinds, this thread has seen the flag raised
    /// when one of them did ([`crate::cancel::Cancel::seen`]), so a build
    /// or a caller that takes what its threads made, or catches their
    /// panic, is kept or not as if it had made it itself
    /// ([`crate::analysis::Derived`]).
    ///
    /// # Arguments
    ///
    /// * `f` - The work that spawns the threads, each entering a clone of
    ///   the handle ([`Handle::enter`]), and joins them.
    ///
    /// # Returns
    ///
    /// What `f` returned.
    pub(crate) fn scope<R>(f: impl FnOnce(&Self) -> R) -> R {
        /// Marks this thread when dropped, on return and on unwind alike.
        struct Rejoin(Handle);
        impl Drop for Rejoin {
            /// Marks this thread as having seen the cancel flag raised
            /// when a thread that entered the handle saw it.
            fn drop(&mut self) {
                if self.0.seen.load(Ordering::Relaxed) {
                    crate::cancel::Cancel::mark_seen();
                }
            }
        }
        let here = Rejoin(Self::here());
        f(&here.0)
    }

    /// Returns a handle on the build running on this thread, if any, the
    /// cancel flag, the progress and the worker cap in force on it, and
    /// whether this thread has seen that flag raised.
    ///
    /// # Returns
    ///
    /// The handle; its build, flag, progress and cap are `None` where none
    /// is in force, and its mark is this thread's
    /// ([`crate::cancel::Cancel::seen`]).
    fn here() -> Self {
        Self {
            frame: FRAMES.with(|frames| frames.borrow().last().cloned()),
            cancel: crate::cancel::Cancel::current(),
            progress: crate::progress::Progress::current(),
            workers: crate::progress::Workers::current(),
            seen: Arc::new(AtomicBool::new(crate::cancel::Cancel::seen())),
        }
    }

    /// Runs `f`, on whatever thread, noting its reads into the build this
    /// handle names, under the cancel flag, the progress and the worker
    /// cap it carries.
    ///
    /// `f` starts having seen the flag raised when the spawning thread or
    /// another thread of the handle had; when `f` sees it, on return or
    /// while unwinding, the handle keeps that for [`Handle::scope`].
    ///
    /// # Arguments
    ///
    /// * `f` - The work.
    ///
    /// # Returns
    ///
    /// What `f` returned.
    pub(crate) fn enter<R>(self, f: impl FnOnce() -> R) -> R {
        let Self {
            frame,
            cancel,
            progress,
            workers,
            seen,
        } = self;
        /// Keeps the thread's mark in the handle when dropped, on return
        /// and on unwind alike.
        struct Carry(Arc<AtomicBool>);
        impl Drop for Carry {
            /// Keeps the thread's mark in the handle.
            fn drop(&mut self) {
                if crate::cancel::Cancel::seen() {
                    self.0.store(true, Ordering::Relaxed);
                }
            }
        }
        crate::cancel::Cancel::carried(cancel.as_ref(), || {
            if seen.load(Ordering::Relaxed) {
                crate::cancel::Cancel::mark_seen();
            }
            let _carry = Carry(seen);
            crate::progress::Progress::carried(progress.as_ref(), || {
                crate::progress::Workers::carried(workers, || match frame {
                    Some(frame) => within(frame, f),
                    None => f(),
                })
            })
        })
    }
}

/// The facts that differ between two overlays.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct Edit {
    /// Fields with any key changed, as [`Field::bit`]s.
    fields: u16,
    /// Keys whose entries were added, removed or changed, and the classes
    /// a renamed address went by before and after.
    keys: FxHashSet<(Field, u64)>,
    /// Each display name a renamed address went by before and after, raw
    /// and as a text spells it, by its length in bytes: a body calls one
    /// where it occurs right before a `(`.
    calls: BTreeMap<usize, FxHashSet<String>>,
}

impl Edit {
    /// Returns the facts that differ between `before` and `after`.
    ///
    /// # Arguments
    ///
    /// * `analysis` - Supplies the names functions go by without the
    ///   overlay's.
    /// * `before` - The overlay results were read under.
    /// * `after` - The overlay now in force.
    ///
    /// # Returns
    ///
    /// The edit, or `None` when the two differ in where name tables come
    /// from ([`Overlay::enum_source`]), which no read-set notes.
    #[must_use]
    pub fn between(analysis: &Analysis, before: &Overlay, after: &Overlay) -> Option<Self> {
        if before.enum_source != after.enum_source {
            return None;
        }
        let mut edit = Self::default();
        for renamed in edit.diff(&before.names, &after.names) {
            for o in [before, after] {
                edit.renamed(analysis, o, renamed);
            }
        }
        edit.diff(&before.comments, &after.comments);
        edit.diff(&before.types, &after.types);
        edit.diff(&before.applied, &after.applied);
        edit.diff(&before.prototypes, &after.prototypes);
        edit.diff(&before.vars, &after.vars);
        edit.diff(&before.enums, &after.enums);
        edit.diff(&before.fields, &after.fields);
        Some(edit)
    }

    /// Tells whether the edit changed nothing.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.fields == 0
    }

    /// Tells whether the edit changed a fact `reads` names: a key read, any
    /// key of a field read whole, or a call a body read names.
    ///
    /// Each check is one pass over what the result read, however many
    /// names the edit changed: a key is looked up in the edit's keys, and a
    /// body's text before each `(` in the names of each length renamed.
    ///
    /// # Arguments
    ///
    /// * `reads` - What a result read.
    #[must_use]
    pub fn touches(&self, reads: &Reads) -> bool {
        reads.whole & self.fields != 0
            || reads.any_key(&|k| self.keys.contains(k))
            || reads.texts.iter().any(|body| self.calls_in(body))
    }

    /// Tells whether `body` calls a name the edit renamed: the name occurs
    /// right before a `(`, as part of a longer word too.
    ///
    /// # Arguments
    ///
    /// * `body` - A text a result looked names up in.
    fn calls_in(&self, body: &str) -> bool {
        !self.calls.is_empty()
            && body.match_indices('(').any(|(open, _)| {
                self.calls.iter().any(|(len, names)| {
                    open.checked_sub(*len)
                        .and_then(|at| body.get(at..open))
                        .is_some_and(|w| names.contains(w))
                })
            })
    }

    /// Adds a name a renamed address went by: a read of its key
    /// ([`note_name`]) and a body that calls it go.
    ///
    /// # Arguments
    ///
    /// * `name` - The name, the display name or as a text spells it.
    fn call(&mut self, name: String) {
        self.keys.insert((Field::Name, name.fact()));
        self.calls.entry(name.len()).or_default().insert(name);
    }

    /// Adds the keys of one field whose entries differ between `a` and `b`.
    ///
    /// # Arguments
    ///
    /// * `a` - The field before.
    /// * `b` - The field after.
    ///
    /// # Returns
    ///
    /// The keys that differ.
    fn diff<K: Ord + FactKey + Clone, V: PartialEq, T: Tag>(
        &mut self,
        a: &Tracked<K, V, T>,
        b: &Tracked<K, V, T>,
    ) -> Vec<K> {
        let (a, b) = (a.raw(), b.raw());
        let changed: Vec<K> = a
            .iter()
            .filter(|(k, v)| b.get(*k) != Some(*v))
            .map(|(k, _)| k)
            .chain(b.keys().filter(|k| !a.contains_key(*k)))
            .cloned()
            .collect();
        for key in &changed {
            self.fields |= T::FIELD.bit();
            self.keys.insert((T::FIELD, key.fact()));
        }
        changed
    }

    /// Adds the class `at` goes by under `overlay`, and the call a body
    /// makes to it by its display name ([`super::name_of`]) and by that
    /// name as a text spells it ([`super::decompile::expr_render::bare`]).
    ///
    /// # Arguments
    ///
    /// * `analysis` - Supplies the names functions go by without the
    ///   overlay's.
    /// * `overlay` - The overlay before or after the edit.
    /// * `at` - A renamed address.
    fn renamed(&mut self, analysis: &Analysis, overlay: &Overlay, at: u64) {
        let declared = overlay
            .names
            .raw()
            .get(&at)
            .or_else(|| analysis.function(at).and_then(|f| f.name.as_ref()));
        if let Some(class) = declared.and_then(|n| super::classes::class_of(n)) {
            self.fields |= Field::Class.bit();
            self.keys.insert((Field::Class, class.fact()));
        }
        let Some(n) = declared else {
            self.call(format!("sub_{at:x}"));
            return;
        };
        let spelled = super::decompile::expr_render::bare(n);
        if spelled != n.as_str() {
            self.call(spelled.into_owned());
        }
        self.call(n.clone());
    }
}

#[cfg(test)]
mod tests {
    use super::{
        Edit, FactKey, Field, Handle, SHARED_KEYS_MIN, absorb, note_body, note_class, note_name,
        recording, unnoted,
    };
    use crate::analysis::{Analysis, Overlay};
    use std::sync::Arc;

    /// A build's reads come back as it made them, in order.
    ///
    /// A key looked up, keys far apart and at the ends of the range, a
    /// field read whole, a value noted, and what a thread it spawned read
    /// all come back; what it read unnoted does not.
    ///
    /// # Panics
    ///
    /// When a read is lost, one read unnoted is kept, or a body is counted
    /// twice.
    #[test]
    fn a_build_reads_back_what_it_read() {
        let mut o = Overlay::default();
        o.names.insert(0x1000, "f".to_owned());
        let body: Arc<str> = Arc::from("f(1);");
        let ((), read) = recording(|| {
            o.names.get(&0x1000);
            o.names.contains_key(&u64::MAX);
            o.names.get(&0);
            o.comments.get(&0x1_4000_1000);
            assert!(o.types.is_empty());
            note_class("Player");
            note_body(&body);
            Handle::scope(|here| {
                std::thread::scope(|s| {
                    s.spawn(|| here.clone().enter(|| o.applied.get(&0x2000).is_none()));
                });
            });
            unnoted(|| o.prototypes.get(&0x3000).is_none());
        });
        let keys: Vec<(Field, u64)> = read.keys().collect();
        assert_eq!(
            keys,
            vec![
                (Field::Names, 0),
                (Field::Names, 0x1000),
                (Field::Names, u64::MAX),
                (Field::Comments, 0x1_4000_1000),
                (Field::Applied, 0x2000),
                (Field::Class, "Player".fact()),
            ]
        );
        assert_eq!(read.len(), keys.len());
        assert!(read.whole(Field::Types) && !read.whole(Field::Names));
        let ((), outer) = recording(|| absorb(&read));
        assert_eq!(outer.keys().collect::<Vec<_>>(), keys);
        assert!(outer.whole(Field::Types));
        assert_eq!(
            read.bytes(),
            outer.bytes() + body.len(),
            "the body counts once"
        );
    }

    /// A large read-set a build takes is held by reference.
    ///
    /// The build's read-set weighs a handle rather than its keys, still
    /// names them, and an edit of one of them lets the build go, through a
    /// build that took the build too.
    ///
    /// # Panics
    ///
    /// When the keys are copied, lost, or an edit of one misses the builds.
    #[test]
    fn a_large_read_set_is_held_by_reference() {
        let o = Overlay::default();
        let wide = u64::try_from(SHARED_KEYS_MIN).expect("a small count");
        let ((), index) = recording(|| (0..wide).for_each(|k| _ = o.names.get(&(k * 0x10))));
        let ((), inner) = recording(|| {
            absorb(&index);
            absorb(&index);
            o.comments.get(&7);
        });
        let ((), outer) = recording(|| absorb(&inner));
        assert_eq!(inner.len(), SHARED_KEYS_MIN + 1);
        assert_eq!(outer.len(), inner.len());
        assert!(outer.bytes() < 64, "{} bytes", outer.bytes());
        assert!(index.bytes() >= SHARED_KEYS_MIN);
        let mut after = o.clone();
        after.names.insert(0x20, "renamed".to_owned());
        let edit = Edit::between(&Analysis::default(), &o, &after).expect("same tables");
        assert!(edit.touches(&inner) && edit.touches(&outer));
        let mut away = o.clone();
        away.names.insert(0x18, "between".to_owned());
        let edit = Edit::between(&Analysis::default(), &o, &away).expect("same tables");
        assert!(!edit.touches(&outer));
    }

    /// A rename of many functions checks a result that looked up many names
    /// and a long body in one pass over each, not once per name renamed.
    ///
    /// 100,000 renames against 100,000 names looked up and a body of
    /// 100,000 calls: a scan of the body per renamed name runs about 10^11
    /// byte comparisons a check, minutes; a lookup per name and per `(`,
    /// milliseconds. A name renamed, and a call to it in a body, still let
    /// the result go.
    ///
    /// # Panics
    ///
    /// When the checks take ten seconds or more, or miss a renamed name.
    #[test]
    fn a_wide_rename_checks_each_result_in_one_pass() {
        const NAMES: u64 = 100_000;
        let before = Overlay::default();
        let mut after = before.clone();
        for k in 0..NAMES {
            after.names.insert(k * 0x10, format!("renamed_{k}"));
        }
        let edit = Edit::between(&Analysis::default(), &before, &after).expect("same tables");
        let body: Arc<str> = Arc::from(
            (0..NAMES)
                .map(|k| format!("looked_{k}("))
                .collect::<String>(),
        );
        let ((), read) = recording(|| {
            (0..NAMES).for_each(|k| note_name(&format!("looked_{k}")));
            note_body(&body);
        });
        #[expect(
            clippy::disallowed_methods,
            reason = "the test bounds the time a wide rename takes"
        )]
        let started = std::time::Instant::now();
        assert!(!edit.touches(&read));
        let took = started.elapsed();
        assert!(took < std::time::Duration::from_secs(10), "took {took:?}");
        for hit in ["renamed_7", "sub_70"] {
            let ((), named) = recording(|| note_name(hit));
            let call: Arc<str> = Arc::from(format!("x = {hit}(1);"));
            let ((), called) = recording(|| note_body(&call));
            assert!(edit.touches(&named) && edit.touches(&called), "{hit}");
        }
    }
}
