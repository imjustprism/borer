//! PE resource trees built to mislead the resource walks.
//!
//! A named type spelled like an id, names and languages the loader would
//! pass over, thousands of leaves before the manifest, some naming one
//! long name, and a tree that loops: the summary's types, version and
//! manifest are what the loader finds, read in a few bytes of heap, a
//! path it cannot follow is named, and the leaf walk stays small.

use borer_engine::program::Program;

use super::discover::load_within_the_bound;
use super::{
    CODE, DATA, PE_AT, RESOURCE_DIR, Sec, TOOLCHAIN_HEAP, load, measured, pe, put16, put32, serial,
    text,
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

/// Writes a language directory at `at` holding English only, its data
/// entry and `bytes`, and returns the name entry's data word.
fn lang(t: &mut [u8], at: usize, bytes: &[u8]) -> u32 {
    dir(
        t,
        at,
        0,
        &[(0x409, u32::try_from(at + 0x20).expect("fits"))],
    );
    leaf(t, at + 0x20, at + 0x40, bytes);
    HIGH | u32::try_from(at).expect("fits")
}

/// Writes a name directory at `at` holding name id 1, and below it what
/// [`lang`] writes, and returns the root entry's data word.
fn one(t: &mut [u8], at: usize, bytes: &[u8]) -> u32 {
    let below = lang(t, at + 0x20, bytes);
    dir(t, at, 0, &[(1, below)]);
    HIGH | u32::try_from(at).expect("fits")
}

/// Writes a root holding type `kind` alone, its name directory at 0x40
/// with `named` named entries then the rest by id.
fn type_names(t: &mut [u8], kind: u32, named: u16, names: &[(u32, u32)]) {
    dir(t, 0, 0, &[(kind, HIGH | 0x40)]);
    dir(t, 0x40, named, names);
}

/// Writes the name `A` at 0x30, for a named entry's word.
fn name_a(t: &mut [u8]) -> u32 {
    put16(t, 0x30, 1);
    put16(t, 0x32, u16::from(b'A'));
    HIGH | 0x30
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

/// The notes about resources the summary will show.
fn notes(p: &Program) -> Vec<&str> {
    p.headers
        .lenient
        .iter()
        .map(String::as_str)
        .filter(|l| l.contains("resource"))
        .collect()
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

/// The manifest is the name the loader reads, by id 1, not a named one
/// before it.
///
/// The first name of the type was taken, so the named `asInvoker` one
/// stood for the file's.
#[test]
fn the_manifest_is_the_name_the_loader_reads() {
    let _serial = serial();
    let mut t = vec![0u8; 0x400];
    let a = name_a(&mut t);
    let (invoker, admin) = (
        lang(&mut t, 0x100, AS_INVOKER),
        lang(&mut t, 0x200, AS_ADMIN),
    );
    type_names(&mut t, 24, 1, &[(a, invoker), (1, admin)]);
    let p = load(with_tree(t));
    assert_eq!(
        facts(&p),
        [("requestedExecutionLevel", "requireAdministrator")]
    );
}

/// A version block named `1` by a string is not the one `VS_VERSION_INFO`
/// finds, and the summary says so.
#[test]
fn a_version_named_by_a_string_is_not_read() {
    let _serial = serial();
    let mut t = vec![0u8; 0x400];
    put16(&mut t, 0x30, 1);
    put16(&mut t, 0x32, u16::from(b'1'));
    let below = lang(&mut t, 0x100, AS_ADMIN);
    dir(&mut t, 0, 0, &[(16, HIGH | 0x40)]);
    dir(&mut t, 0x40, 1, &[(HIGH | 0x30, below)]);
    let p = load(with_tree(t));
    assert_eq!(p.headers.resources, ["version"]);
    assert_eq!(p.headers.version, Vec::new());
    assert_eq!(
        notes(&p),
        ["the version resource is not read: the loader's search finds no name by id 1"]
    );
}

/// The manifest's English language is read before a German one listed
/// first.
#[test]
fn english_is_read_before_the_first_language() {
    let _serial = serial();
    let mut t = vec![0u8; 0x400];
    type_names(&mut t, 24, 0, &[(1, HIGH | 0x60)]);
    dir(&mut t, 0x60, 0, &[(0x407, 0x100), (0x409, 0x120)]);
    leaf(&mut t, 0x100, 0x200, AS_INVOKER);
    leaf(&mut t, 0x120, 0x300, AS_ADMIN);
    let p = load(with_tree(t));
    assert_eq!(
        facts(&p),
        [("requestedExecutionLevel", "requireAdministrator")]
    );
}

/// A program's manifest is its name by id 1, a DLL's its name by id 2.
#[test]
fn a_dll_reads_the_manifest_by_id_two() {
    let _serial = serial();
    let mut t = vec![0u8; 0x400];
    let (invoker, admin) = (
        lang(&mut t, 0x100, AS_INVOKER),
        lang(&mut t, 0x200, AS_ADMIN),
    );
    type_names(&mut t, 24, 0, &[(1, invoker), (2, admin)]);
    let exe = with_tree(t);
    let p = load(exe.clone());
    assert_eq!(facts(&p), [("requestedExecutionLevel", "asInvoker")]);
    let mut dll = exe;
    let flags = PE_AT + 22;
    let set = u16::from_le_bytes([dll[flags], dll[flags + 1]]) | 0x2000;
    dll[flags..flags + 2].copy_from_slice(&set.to_le_bytes());
    let p = load(dll);
    assert_eq!(p.headers.kind, Some("dll"));
    assert_eq!(
        facts(&p),
        [("requestedExecutionLevel", "requireAdministrator")]
    );
}

/// Of repeated names by id 1, the manifest is the one the loader's binary
/// search lands on first: the lower middle, the first of two and the
/// second of four.
#[test]
fn repeated_names_read_the_one_the_loaders_search_finds() {
    let _serial = serial();
    for count in [2, 4] {
        let mut t = vec![0u8; 0x800];
        let names: Vec<(u32, u32)> = (0..count)
            .map(|i| {
                let found = i == (count - 1) / 2;
                let xml = if found { AS_ADMIN } else { AS_INVOKER };
                (1, lang(&mut t, 0x100 * (i + 1), xml))
            })
            .collect();
        type_names(&mut t, 24, 0, &names);
        let p = load(with_tree(t));
        assert_eq!(
            facts(&p),
            [("requestedExecutionLevel", "requireAdministrator")],
            "{count}"
        );
    }
}

/// Names out of order hide one the loader's search passes over: of ids 3,
/// 5 and 1, it probes 5, then 3, and never 1, so no manifest is read.
#[test]
fn a_name_out_of_order_is_not_found() {
    let _serial = serial();
    let mut t = vec![0u8; 0x400];
    let (three, five, one) = (
        lang(&mut t, 0x100, AS_INVOKER),
        lang(&mut t, 0x200, AS_INVOKER),
        lang(&mut t, 0x300, AS_ADMIN),
    );
    type_names(&mut t, 24, 0, &[(3, three), (5, five), (1, one)]);
    let p = load(with_tree(t));
    assert_eq!(p.headers.manifest, Vec::new());
    assert_eq!(
        notes(&p),
        ["the manifest resource is not read: the loader's search finds no name by id 1"]
    );
}

/// Returns a version block whose one string table holds `CompanyName`.
fn version_block(company: &str) -> Vec<u8> {
    let wide = |s: &str| -> Vec<u8> {
        s.encode_utf16()
            .chain([0])
            .flat_map(u16::to_le_bytes)
            .collect()
    };
    let mut inner = wide(company);
    for key in [
        "CompanyName",
        "040904B0",
        "StringFileInfo",
        "VS_VERSION_INFO",
    ] {
        let stated = if key == "CompanyName" {
            company.encode_utf16().count() + 1
        } else {
            0
        };
        let mut r = [
            [0, 0],
            u16::try_from(stated).expect("short").to_le_bytes(),
            [1, 0],
        ]
        .concat();
        r.extend(wide(key));
        r.resize(r.len().div_ceil(4) * 4, 0);
        r.extend(inner);
        let len = u16::try_from(r.len()).expect("short");
        r[..2].copy_from_slice(&len.to_le_bytes());
        inner = r;
    }
    inner
}

/// The neutral language is read before English, for the version block as
/// for the manifest.
///
/// The version block was looked for in English first, as a call without
/// `FILE_VER_GET_LOCALISED` does; `GetFileVersionInfo` passes it.
#[test]
fn the_neutral_language_is_read_before_english() {
    let _serial = serial();
    let mut t = vec![0u8; 0x800];
    type_names(&mut t, 16, 0, &[(1, HIGH | 0x60)]);
    dir(&mut t, 0x60, 0, &[(0, 0x100), (0x409, 0x120)]);
    leaf(&mut t, 0x100, 0x200, &version_block("Neutral"));
    leaf(&mut t, 0x120, 0x400, &version_block("English"));
    let p = load(with_tree(t));
    assert_eq!(p.headers.version, [("CompanyName", "Neutral".to_owned())]);
    let mut t = vec![0u8; 0x400];
    type_names(&mut t, 24, 0, &[(1, HIGH | 0x60)]);
    dir(&mut t, 0x60, 0, &[(0, 0x100), (0x409, 0x120)]);
    leaf(&mut t, 0x100, 0x200, AS_INVOKER);
    leaf(&mut t, 0x120, 0x300, AS_ADMIN);
    let p = load(with_tree(t));
    assert_eq!(facts(&p), [("requestedExecutionLevel", "asInvoker")]);
}

/// A language that names a directory is passed over for the next, as the
/// loader passes over it: the neutral one here, so the English manifest is
/// read.
#[test]
fn a_language_naming_a_directory_is_passed_over() {
    let _serial = serial();
    let mut t = vec![0u8; 0x400];
    type_names(&mut t, 24, 0, &[(1, HIGH | 0x60)]);
    dir(&mut t, 0x60, 0, &[(0, HIGH | 0x60), (0x409, 0x120)]);
    leaf(&mut t, 0x120, 0x300, AS_ADMIN);
    let p = load(with_tree(t));
    assert_eq!(
        facts(&p),
        [("requestedExecutionLevel", "requireAdministrator")]
    );
    assert_eq!(notes(&p), Vec::<&str>::new());
}

/// Bytes of the version block whose string tables overlap.
const OVERLAPPING: usize = 131_036;

/// Returns a version block whose string tables overlap.
///
/// It holds 1,488 `StringFileInfo` records of 44 bytes, each ending in a
/// string table that runs 65,532 bytes on, over every later record, so the
/// tables' strings would be read 1.1 million times.
fn overlapping_block() -> Vec<u8> {
    let mut b = vec![0u8; OVERLAPPING];
    let key = |b: &mut [u8], at: usize, k: &str| {
        for (i, u) in k.encode_utf16().enumerate() {
            put16(b, at + 6 + 2 * i, u);
        }
    };
    put16(&mut b, 0, 40 + 44 * 1488);
    key(&mut b, 0, "VS_VERSION_INFO");
    for k in 0..1488 {
        let at = 40 + 44 * k;
        put16(&mut b, at, 44);
        key(&mut b, at, "StringFileInfo");
        put16(&mut b, at + 36, 65_532);
    }
    b
}

/// A version block whose string tables overlap is read within the bound,
/// and says where its walk stopped.
///
/// A table may run past its parent, as `VerQueryValue` reads it, so each
/// table read every later record again.
#[test]
fn overlapping_string_tables_are_read_within_the_bound() {
    let _serial = serial();
    let block = overlapping_block();
    let mut t = vec![0u8; 0x200 + OVERLAPPING];
    let below = one(&mut t, 0x100, &block);
    dir(&mut t, 0, 0, &[(16, below)]);
    let p = load_within_the_bound(with_tree(t));
    assert_eq!(p.headers.version, Vec::new());
    assert_eq!(
        notes(&p),
        ["the version resource's strings are read only as far as its first 16380"]
    );
}

/// An entry is named or by id by its place: one past the named entries
/// whose word has the high bit set is by id, its low 16 bits naming the
/// manifest, and a named one without it is named.
#[test]
fn an_entry_is_named_by_its_place() {
    let _serial = serial();
    for (named, word, types, manifest) in [
        (0, HIGH | 0x18, ["manifest"], true),
        (1, 24, ["named"], false),
        (0, 0x0001_0018, ["manifest"], true),
    ] {
        let mut t = vec![0u8; 0x400];
        let below = one(&mut t, 0x100, AS_ADMIN);
        dir(&mut t, 0, named, &[(word, below)]);
        let p = load(with_tree(t));
        assert_eq!(p.headers.resources, types, "{word:#x}");
        assert_eq!(!p.headers.manifest.is_empty(), manifest, "{word:#x}");
    }
}

/// A change that spoils a tree.
type Spoil = fn(&mut [u8]);

/// Each path to the manifest the walk cannot follow is named among the
/// notes: past the file, data for a directory, bytes outside the file,
/// and a directory for the data.
#[test]
fn a_path_not_followed_says_why() {
    let _serial = serial();
    let cases: [(Spoil, &str); 4] = [
        (
            |t| dir(t, 0, 0, &[(24, HIGH | 0x7fff_0000)]),
            "its tree runs past the end of the file",
        ),
        (
            |t| dir(t, 0, 0, &[(24, 0x100)]),
            "its tree holds data where a directory belongs",
        ),
        (
            |t| put32(t, 0x140, 0x7000_0000),
            "its bytes are not in the file",
        ),
        (
            |t| put32(t, 0x134, HIGH | 0x140),
            "its tree runs deeper than three levels",
        ),
    ];
    for (spoil, why) in cases {
        let mut t = vec![0u8; 0x400];
        let below = one(&mut t, 0x100, AS_ADMIN);
        dir(&mut t, 0, 0, &[(24, below)]);
        spoil(&mut t);
        let p = load(with_tree(t));
        assert_eq!(p.headers.manifest, Vec::new(), "{why}");
        assert_eq!(
            notes(&p),
            [format!("the manifest resource is not read: {why}")]
        );
    }
}
