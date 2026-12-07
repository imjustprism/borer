//! PE resource trees built to mislead the resource walks.
//!
//! A named type spelled like an id, thousands of leaves before the
//! manifest, some naming one long name, and a tree that loops: the
//! summary's types, version and manifest are read from the root as the
//! loader finds them, in a few bytes of heap, and the leaf walk stays
//! small.

use borer_engine::program::Program;

use super::{
    CODE, DATA, RESOURCE_DIR, Sec, TOOLCHAIN_HEAP, load, measured, pe, put16, put32, serial, text,
};

/// Where `.rsrc` maps.
const RSRC: u32 = 0x2000;

/// The high bit of a directory entry's word: a name offset, or a
/// subdirectory.
const HIGH: u32 = 0x8000_0000;

/// A manifest asking to run as the user who started it.
const AS_INVOKER: &[u8] = b"<assembly><requestedExecutionLevel level=\"asInvoker\"/></assembly>";

/// A manifest asking for administrator rights.
const AS_ADMIN: &[u8] =
    b"<assembly><requestedExecutionLevel level=\"requireAdministrator\"/></assembly>";

/// Writes a resource directory at `at`: `named` named entries then the
/// rest by id, each `(name word, data word)`.
fn dir(t: &mut [u8], at: usize, named: u16, entries: &[(u32, u32)]) {
    let ids = u16::try_from(entries.len()).expect("few") - named;
    put16(t, at + 12, named);
    put16(t, at + 14, ids);
    for (i, (name, data)) in entries.iter().enumerate() {
        put32(t, at + 16 + 8 * i, *name);
        put32(t, at + 20 + 8 * i, *data);
    }
}

/// Writes `bytes` at `at` and a data entry at `entry` naming them.
fn leaf(t: &mut [u8], entry: usize, at: usize, bytes: &[u8]) {
    t[at..at + bytes.len()].copy_from_slice(bytes);
    put32(t, entry, RSRC + u32::try_from(at).expect("fits"));
    put32(t, entry + 4, u32::try_from(bytes.len()).expect("fits"));
}

/// Writes a name and a language directory at `at` leading to `bytes`, and
/// returns the root entry's data word.
fn one(t: &mut [u8], at: usize, bytes: &[u8]) -> u32 {
    dir(
        t,
        at,
        0,
        &[(1, HIGH | u32::try_from(at + 0x20).expect("fits"))],
    );
    dir(
        t,
        at + 0x20,
        0,
        &[(0x409, u32::try_from(at + 0x40).expect("fits"))],
    );
    leaf(t, at + 0x40, at + 0x60, bytes);
    HIGH | u32::try_from(at).expect("fits")
}

/// Loads an image whose `.rsrc` is `tree`, its directory set.
fn with_tree(tree: Vec<u8>) -> Vec<u8> {
    let len = u32::try_from(tree.len()).expect("fits");
    pe(
        &[
            Sec::sound(".text", 0x1000, text(), CODE),
            Sec::sound(".rsrc", RSRC, tree, DATA),
        ],
        &[(RESOURCE_DIR, RSRC, len)],
    )
}

/// The manifest facts read, written out.
fn facts(p: &Program) -> Vec<(&str, &str)> {
    p.headers
        .manifest
        .iter()
        .map(|(k, v)| (*k, v.as_str()))
        .collect()
}

/// A named type spelled `24` before the type by id 24 is not the
/// manifest: the manifest is the id's.
///
/// The leaf walk spelled an id type in decimal, so the named type read as
/// `RT_MANIFEST` and its `asInvoker` manifest stood for the file's.
#[test]
fn a_named_type_spelled_like_an_id_is_not_that_type() {
    let _serial = serial();
    let mut t = vec![0u8; 0x400];
    let named = one(&mut t, 0x100, AS_INVOKER);
    let by_id = one(&mut t, 0x200, AS_ADMIN);
    dir(&mut t, 0, 1, &[(HIGH | 0x30, named), (24, by_id)]);
    put16(&mut t, 0x30, 2);
    put16(&mut t, 0x32, u16::from(b'2'));
    put16(&mut t, 0x34, u16::from(b'4'));
    let p = load(with_tree(t));
    assert_eq!(
        facts(&p),
        [("requestedExecutionLevel", "requireAdministrator")]
    );
    assert_eq!(p.headers.resources, ["named", "manifest"]);
}

/// Returns a tree of 64 icon names sharing one directory of 64 languages,
/// 4096 leaves in about a kilobyte, then a manifest by id 24.
///
/// # Arguments
///
/// * `long` - Whether every icon is named by one name of 64 `U+4E00`
///   units, rather than by an id.
fn icons_then_manifest(long: bool) -> Vec<u8> {
    let mut t = vec![0u8; 0x1000];
    let name = |i: u32| if long { HIGH | 0xd00 } else { i + 1 };
    let icons: Vec<(u32, u32)> = (0..64).map(|i| (name(i), HIGH | 0x400)).collect();
    dir(&mut t, 0x100, if long { 64 } else { 0 }, &icons);
    let langs: Vec<(u32, u32)> = (0..64).map(|i| (0x400 + i, 0x700)).collect();
    dir(&mut t, 0x400, 0, &langs);
    leaf(&mut t, 0x700, 0x720, &[0; 16]);
    put16(&mut t, 0xd00, 64);
    for i in 0..64 {
        put16(&mut t, 0xd02 + 2 * i, 0x4e00);
    }
    let manifest = one(&mut t, 0x800, AS_ADMIN);
    dir(&mut t, 0, 0, &[(3, HIGH | 0x100), (24, manifest)]);
    with_tree(t)
}

/// The manifest after 4096 icon leaves is read.
///
/// The leaf walk stopped at 4096 leaves, before the manifest, and the
/// summary said nothing of it.
#[test]
fn a_manifest_after_thousands_of_leaves_is_read() {
    let _serial = serial();
    let p = load(icons_then_manifest(false));
    assert_eq!(
        facts(&p),
        [("requestedExecutionLevel", "requireAdministrator")]
    );
    assert_eq!(p.headers.resources, ["icon", "manifest"]);
}

/// A load of 4096 icon leaves all naming one long name holds at most
/// eight bytes of heap per file byte.
///
/// The leaf walk ran at every load and copied the name into every leaf,
/// near two megabytes for a file of a few kilobytes.
#[test]
fn thousands_of_leaves_naming_one_long_name_load_within_the_heap_bar() {
    let _serial = serial();
    let bytes = icons_then_manifest(true);
    let len = bytes.len();
    let (p, extra) = measured(|| load(bytes));
    assert!(
        extra <= 8 * len,
        "a {len}-byte file held {extra} bytes beyond it"
    );
    assert_eq!(
        facts(&p),
        [("requestedExecutionLevel", "requireAdministrator")]
    );
}

/// A resource tree whose every subdirectory is the root again, each level
/// declaring the most entries a directory can, is walked in bounded time
/// and heap and yields nothing.
#[test]
fn a_resource_tree_that_loops_stays_small() {
    let _one = serial();
    let mut tree = vec![0u8; 16 + 0xffff * 8];
    put16(&mut tree, 12, 0x7fff);
    put16(&mut tree, 14, 0x8000);
    for i in 0..0xffff {
        put32(&mut tree, 16 + i * 8, 0x8000_0000);
        put32(&mut tree, 20 + i * 8, 0x8000_0000);
    }
    let len = u32::try_from(tree.len()).expect("fits");
    let p = load(pe(
        &[
            Sec::sound(".text", 0x1000, text(), CODE),
            Sec::sound(".rsrc", 0x2000, tree, DATA),
        ],
        &[(RESOURCE_DIR, 0x2000, len)],
    ));
    let (res, extra) = measured(|| borer_engine::rsrc::resources(&p));
    assert!(res.len() <= 4096, "{} leaves", res.len());
    assert!(
        extra <= TOOLCHAIN_HEAP,
        "the walk took {extra} bytes of heap"
    );
}
