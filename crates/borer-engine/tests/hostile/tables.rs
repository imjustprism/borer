//! PE import, delay-load and export tables load in bounded time and memory.
//!
//! The loader walks each table itself, a descriptor and an entry at a time
//! against one limit, mapping every address through one sorted index of the
//! sections and reading every name as its head. A table behind every row a
//! header can count, one of empty descriptors, one in a section's alignment
//! slack and names a mebibyte long each load within the bound; a table past
//! the limit is refused whole, and an entry whose name maps nowhere keeps its
//! own slot.

use borer_engine::program::{Program, SymbolKind};
use borer_engine::text::OUTSIDE_MAX;

use super::discover::{behind_empty_rows, load_within_the_bound};
use super::{
    CODE, DATA, EXPORT_DIR, IMAGE_BASE, IMPORT_DIR, Sec, descriptor, export_directory, load,
    measured, pe, put16, put32, put64, serial, text,
};

/// Where the data of [`behind_empty_rows`] maps.
const AT: u32 = 0x2000;

/// Where `.rdata` maps in the images built beside a `.text`.
const RDATA: u32 = 0x2000;

/// Where `.big` maps, after the short `.rdata`.
const BIG: u32 = 0x3000;

/// The delay-load directory's slot.
const DELAY_DIR: usize = 13;

/// The debug directory's slot.
const DEBUG_DIR: usize = 6;

/// Descriptors in the tables of empty ones.
const DESCRIPTORS: usize = 200_000;

/// Exports in the table behind every row.
const EXPORTS: usize = 65_536;

/// Entries that name one mebibyte-long name.
const LONG_NAMED: usize = 60_000;

/// Bytes of that name.
const LONG: usize = 1 << 20;

/// The lookup entry's flag for an import by ordinal.
const BY_ORDINAL: u64 = 1 << 63;

/// Returns the address of `rva` in an image at [`IMAGE_BASE`].
fn va(rva: u32) -> u64 {
    IMAGE_BASE + u64::from(rva)
}

/// Returns each symbol of `kind` as `(name, address)`, in table order.
fn of_kind(p: &Program, kind: SymbolKind) -> Vec<(String, u64)> {
    p.symbols
        .iter()
        .filter(|s| s.kind == kind)
        .map(|s| (s.name.clone(), s.addr))
        .collect()
}

/// Returns the name `module`, a zero word at 0x10 and [`DESCRIPTORS`]
/// descriptors of `len` bytes from 0x20, each written by `write` at its
/// offset, behind every row a header can count.
fn empty_descriptors(module: &[u8; 6], len: usize, write: impl Fn(&mut [u8], usize)) -> Vec<Sec> {
    let mut data = vec![0u8; 0x20 + (DESCRIPTORS + 1) * len];
    data[..6].copy_from_slice(module);
    for k in 0..DESCRIPTORS {
        write(&mut data, 0x20 + k * len);
    }
    behind_empty_rows(data)
}

/// An import table of [`DESCRIPTORS`] descriptors whose lookup tables are
/// empty, behind every row a header can count, is refused within the bound.
///
/// An empty descriptor added nothing to the count that guards the parse, and
/// the parse mapped each by scanning every row: entries times rows.
#[test]
fn many_empty_import_descriptors_behind_many_rows_are_refused_within_the_bound() {
    let _serial = serial();
    let secs = empty_descriptors(b"X.dll\0", 20, |b, at| {
        descriptor(b, at, AT + 0x10, AT, AT + 0x10);
    });
    let p = load_within_the_bound(pe(&secs, &[(IMPORT_DIR, AT + 0x20, 4_000_000)]));
    assert_eq!(p.headers.implausible_imports, Some(65_537));
    assert_eq!(of_kind(&p, SymbolKind::Import), []);
    assert!(p.headers.libraries.is_empty());
    let summary = p.summary();
    assert!(
        summary.contains("import table implausible (65537+ entries"),
        "{summary}"
    );
}

/// A delay-load table of [`DESCRIPTORS`] empty descriptors behind every row
/// a header can count is refused within the bound, and the refusal named.
#[test]
fn many_empty_delay_descriptors_behind_many_rows_are_refused_within_the_bound() {
    let _serial = serial();
    let secs = empty_descriptors(b"D.dll\0", 32, |b, at| {
        put32(b, at, 1);
        put32(b, at + 4, AT);
        put32(b, at + 12, AT + 0x10);
        put32(b, at + 16, AT + 0x10);
    });
    let size = u32::try_from(DESCRIPTORS * 32).expect("fits");
    let p = load_within_the_bound(pe(&secs, &[(DELAY_DIR, AT + 0x20, size)]));
    assert_eq!(of_kind(&p, SymbolKind::Import), []);
    assert!(p.headers.delay_imports.is_empty());
    let named: Vec<&String> = p
        .headers
        .lenient
        .iter()
        .filter(|w| w.contains("delay-load table"))
        .collect();
    assert_eq!(named.len(), 1, "{:?}", p.headers.lenient);
    assert!(named[0].contains("65537"), "{named:?}");
}

/// An export table of [`EXPORTS`] names behind every row a header can count
/// loads within the bound, every export read.
///
/// A debug directory no row maps fails the strict parse after the exports,
/// so the parser read them twice, each name and address by a scan of every
/// row.
#[test]
fn many_exports_behind_many_rows_load_within_the_bound() {
    let _serial = serial();
    let (functions, pointers, ordinals, names) = (0x40, 0x4_0040, 0x8_0040, 0xa_0040);
    let code = names + EXPORTS * 7;
    let mut data = vec![0u8; code + 2 * EXPORTS];
    let rva = |off: usize| AT + u32::try_from(off).expect("fits");
    put32(&mut data, 16, 1);
    let count = u32::try_from(EXPORTS).expect("fits");
    put32(&mut data, 20, count);
    put32(&mut data, 24, count);
    put32(&mut data, 28, rva(functions));
    put32(&mut data, 32, rva(pointers));
    put32(&mut data, 36, rva(ordinals));
    for k in 0..EXPORTS {
        put32(&mut data, functions + 4 * k, rva(code + 2 * k));
        put32(&mut data, pointers + 4 * k, rva(names + 7 * k));
        put16(&mut data, ordinals + 2 * k, u16::try_from(k).expect("fits"));
        data[names + 7 * k..names + 7 * k + 6].copy_from_slice(format!("e{k:05}").as_bytes());
    }
    let p = load_within_the_bound(pe(
        &behind_empty_rows(data),
        &[(EXPORT_DIR, AT, 40), (DEBUG_DIR, 0x7fff_0000, 28)],
    ));
    assert_eq!(p.headers.implausible_exports, None);
    let exports = of_kind(&p, SymbolKind::Export);
    assert_eq!(exports.len(), EXPORTS);
    assert_eq!(exports[0], ("e00000".to_owned(), va(0x11_2040)));
    assert_eq!(exports[EXPORTS - 1], ("e65535".to_owned(), va(0x13_203e)));
}

/// Returns `.text`, a `.rdata` whose row states 0x10 of its 0x200 bytes,
/// holding `rdata`, and a `.big` of `big`.
fn in_the_slack(rdata: Vec<u8>, big: Vec<u8>) -> Vec<Sec> {
    let mut short = Sec::sound(".rdata", RDATA, rdata, DATA);
    short.raw_size = Some(0x10);
    vec![
        Sec::sound(".text", 0x1000, text(), CODE),
        short,
        Sec::sound(".big", BIG, big, DATA),
    ]
}

/// An export directory in its section's alignment slack, past the raw size
/// the row states but within the bytes the loader reads, is refused when it
/// claims more entries than an ordinal reaches.
///
/// The guard mapped only inside the raw size, the parser to the alignment:
/// a million entries went through, tables reserved for each.
#[test]
fn an_export_directory_in_its_sections_alignment_slack_is_refused() {
    let _serial = serial();
    let mut rdata = vec![0u8; 0x200];
    put32(&mut rdata, 0x100 + 20, 0x10_0000);
    put32(&mut rdata, 0x100 + 24, 0x10_0000);
    for field in [28, 32, 36] {
        put32(&mut rdata, 0x100 + field, BIG);
    }
    let bytes = pe(
        &in_the_slack(rdata, vec![0u8; 2 << 20]),
        &[(EXPORT_DIR, RDATA + 0x100, 40)],
    );
    let (original, len) = (bytes.clone(), bytes.len());
    let (p, extra) = measured(|| load(bytes));
    assert_eq!(p.headers.implausible_exports, Some(0x10_0000));
    assert_eq!(of_kind(&p, SymbolKind::Export), []);
    assert!(
        extra < len,
        "a {len}-byte file held {extra} bytes beyond it"
    );
    assert!(p.bytes == original, "the file was not put back");
}

/// An import directory in its section's alignment slack is refused when its
/// table names more entries than fit.
#[test]
fn an_import_directory_in_its_sections_alignment_slack_is_refused() {
    let _serial = serial();
    let mut rdata = vec![0u8; 0x200];
    descriptor(&mut rdata, 0x100, BIG, RDATA + 0x180, BIG);
    rdata[0x180..0x186].copy_from_slice(b"X.dll\0");
    let mut big = vec![0u8; 2 << 20];
    for at in (0..big.len() - 8).step_by(8) {
        put64(&mut big, at, BY_ORDINAL | 1);
    }
    let bytes = pe(
        &in_the_slack(rdata, big),
        &[(IMPORT_DIR, RDATA + 0x100, 40)],
    );
    let len = bytes.len();
    let (p, extra) = measured(|| load(bytes));
    assert_eq!(p.headers.implausible_imports, Some(65_537));
    assert_eq!(of_kind(&p, SymbolKind::Import), []);
    assert!(
        extra < len,
        "a {len}-byte file held {extra} bytes beyond it"
    );
}

/// Returns `.text` and a `.rdata` of `rdata`.
fn with_rdata(rdata: Vec<u8>) -> Vec<Sec> {
    vec![
        Sec::sound(".text", 0x1000, text(), CODE),
        Sec::sound(".rdata", RDATA, rdata, DATA),
    ]
}

/// A lookup entry whose name maps nowhere is an unnamed import at its own
/// slot, and the entry after it keeps its own.
#[test]
fn an_unmapped_lookup_entry_keeps_the_next_import_at_its_own_slot() {
    let _serial = serial();
    let mut rdata = vec![0u8; 0x400];
    descriptor(&mut rdata, 0, RDATA + 0x100, RDATA + 0xa0, RDATA + 0x200);
    rdata[0xa0..0xa6].copy_from_slice(b"X.dll\0");
    for table in [0x100, 0x200] {
        put64(&mut rdata, table, 0x7000_0000);
        put64(&mut rdata, table + 8, BY_ORDINAL | 5);
    }
    let p = load(pe(&with_rdata(rdata), &[(IMPORT_DIR, RDATA, 40)]));
    assert_eq!(
        of_kind(&p, SymbolKind::Import),
        [
            ("X.dll!(unnamed)".to_owned(), va(RDATA + 0x200)),
            ("X.dll!x_ord5".to_owned(), va(RDATA + 0x208)),
        ]
    );
}

/// Returns `rdata` holding [`LONG`] bytes of `A` and a NUL at `at`, after
/// two bytes of hint when `hint` is set.
fn long_name(at: usize, hint: bool) -> Vec<u8> {
    let mut rdata = vec![0u8; at + 3 + LONG];
    let from = at + usize::from(hint) * 2;
    rdata[from..from + LONG].fill(b'A');
    rdata
}

/// [`LONG_NAMED`] imports naming one mebibyte-long name load within the
/// bound, each name read as its head.
#[test]
fn import_names_running_a_mebibyte_load_within_the_bound() {
    let _serial = serial();
    let mut rdata = long_name(0x8_0000, true);
    descriptor(&mut rdata, 0, RDATA + 0x100, RDATA + 0xa0, RDATA + 0x100);
    rdata[0xa0..0xa6].copy_from_slice(b"X.dll\0");
    for k in 0..LONG_NAMED {
        put64(&mut rdata, 0x100 + 8 * k, u64::from(RDATA + 0x8_0000));
    }
    let p = load_within_the_bound(pe(&with_rdata(rdata), &[(IMPORT_DIR, RDATA, 40)]));
    let imports = of_kind(&p, SymbolKind::Import);
    assert_eq!(imports.len(), LONG_NAMED);
    let shown = format!("X.dll!{}...", "A".repeat(OUTSIDE_MAX - 6));
    assert_eq!(imports[0], (shown, va(RDATA + 0x100)));
}

/// [`LONG_NAMED`] export names pointing at one mebibyte-long name load
/// within the bound, each name read as its head.
#[test]
fn export_names_running_a_mebibyte_load_within_the_bound() {
    let _serial = serial();
    let (pointers, ordinals, name) = (0x100, 0x4_0000, 0x6_0000);
    let mut rdata = long_name(name, false);
    put32(&mut rdata, 16, 1);
    put32(&mut rdata, 20, 1);
    put32(&mut rdata, 24, u32::try_from(LONG_NAMED).expect("fits"));
    let rva = |off: usize| RDATA + u32::try_from(off).expect("fits");
    put32(&mut rdata, 28, RDATA + 0x40);
    put32(&mut rdata, 32, rva(pointers));
    put32(&mut rdata, 36, rva(ordinals));
    put32(&mut rdata, 0x40, 0x1000);
    for k in 0..LONG_NAMED {
        put32(&mut rdata, pointers + 4 * k, rva(name));
    }
    let p = load_within_the_bound(pe(&with_rdata(rdata), &[(EXPORT_DIR, RDATA, 40)]));
    let exports = of_kind(&p, SymbolKind::Export);
    assert_eq!(exports.len(), LONG_NAMED);
    let shown = format!("{}...", "A".repeat(OUTSIDE_MAX));
    assert_eq!(exports[0], (shown, va(0x1000)));
}

/// A sound export directory hidden from the parser is read, listed among
/// the directories, and the file given back as it was.
///
/// Its checksum is the one summed over the file as it is: an independent sum
/// of its words gives `0x1_0428`.
#[test]
fn a_hidden_export_directory_is_listed_and_given_back() {
    let _serial = serial();
    let mut rdata = vec![0u8; 0x400];
    export_directory(&mut rdata, 0, RDATA, 1, 1);
    let bytes = pe(&with_rdata(rdata), &[(EXPORT_DIR, RDATA, 0x100)]);
    let original = bytes.clone();
    let p = load(bytes);
    assert_eq!(
        of_kind(&p, SymbolKind::Export),
        [("Exp".to_owned(), va(0x1000))]
    );
    let summary = p.summary();
    assert!(
        summary
            .lines()
            .any(|l| l.starts_with("dirs:") && l.split(' ').any(|d| d == "export")),
        "{summary}"
    );
    assert!(p.bytes == original, "the file was not put back");
    assert_eq!(p.headers.checksum, Some((0, 0x1_0428)));
}

/// Descriptors in the tables that name one long module.
const NAMING: usize = 65_536;

/// Bytes of a module name read whole: the most a name is read as.
const MODULE: usize = 1_032;

/// Returns an image of [`NAMING`] descriptors naming one run of text.
///
/// `.rdata` holds `run` bytes of U+10000 from 0, a zero word after them,
/// and from the next word the descriptors, descriptor `k` naming the module
/// at `name(k)` and the zero word as both its tables, with the import
/// directory over them.
fn naming_one_run(run: usize, name: impl Fn(usize) -> u32) -> Vec<u8> {
    let zero = run.next_multiple_of(8);
    let first = zero + 8;
    let mut rdata = vec![0u8; first + (NAMING + 1) * 20];
    for at in (0..run).step_by(4) {
        rdata[at..at + 4].copy_from_slice("\u{10000}".as_bytes());
    }
    let rva = |off: usize| RDATA + u32::try_from(off).expect("fits");
    for k in 0..NAMING {
        descriptor(&mut rdata, first + 20 * k, rva(zero), name(k), rva(zero));
    }
    let size = u32::try_from(NAMING * 20).expect("fits");
    pe(&with_rdata(rdata), &[(IMPORT_DIR, rva(first), size)])
}

/// Loads `bytes` under [`measured`] and checks the load held at most eight
/// bytes of heap per file byte beyond the file.
fn within_the_heap_bar(bytes: Vec<u8>) -> Program {
    let len = bytes.len();
    let (p, extra) = measured(|| load(bytes));
    assert!(
        extra <= 8 * len,
        "a {len}-byte file held {extra} bytes beyond it"
    );
    p
}

/// [`NAMING`] descriptors naming one module of [`MODULE`] bytes load within
/// the heap bar, the module listed once.
///
/// Each descriptor's module was copied whole into the list of libraries,
/// outside the name budget, and the copies were merged only after the walk.
#[test]
fn descriptors_naming_one_long_module_load_within_the_heap_bar() {
    let _serial = serial();
    let p = within_the_heap_bar(naming_one_run(MODULE, |_| RDATA));
    assert_eq!(p.headers.implausible_imports, None);
    assert_eq!(p.headers.libraries.len(), 1);
}

/// [`NAMING`] descriptors naming places four bytes apart in one long run of
/// text load within the heap bar: each place is read once, through the
/// name budget.
#[test]
fn descriptors_naming_places_in_one_long_run_load_within_the_heap_bar() {
    let _serial = serial();
    let bytes = naming_one_run(4 * NAMING + MODULE, |k| {
        RDATA + u32::try_from(4 * k).expect("fits")
    });
    let p = within_the_heap_bar(bytes);
    assert_eq!(p.headers.implausible_imports, None);
    assert_eq!(p.headers.libraries.len(), 1);
}

/// One module name at two places is one library, spelled as the file
/// spells it.
#[test]
fn one_module_name_at_two_places_is_one_library() {
    let _serial = serial();
    let mut rdata = vec![0u8; 0x400];
    descriptor(&mut rdata, 0, RDATA + 0x100, RDATA + 0xa0, RDATA + 0x100);
    descriptor(&mut rdata, 20, RDATA + 0x100, RDATA + 0xc0, RDATA + 0x100);
    rdata[0xa0..0xa6].copy_from_slice(b"X.dll\0");
    rdata[0xc0..0xc6].copy_from_slice(b"X.dll\0");
    let p = load(pe(&with_rdata(rdata), &[(IMPORT_DIR, RDATA, 60)]));
    assert_eq!(p.headers.libraries, ["X.dll"]);
}

/// The libraries of a sound import table are listed in byte order, each
/// once, whatever order the descriptors name them in.
#[test]
fn libraries_are_listed_in_byte_order() {
    let _serial = serial();
    let mut rdata = vec![0u8; 0x400];
    for (k, name) in [b"c.dll\0", b"A.dll\0", b"b.dll\0"].into_iter().enumerate() {
        let at = 0xa0 + 0x10 * k;
        let rva = RDATA + u32::try_from(at).expect("fits");
        descriptor(&mut rdata, 20 * k, RDATA + 0x100, rva, RDATA + 0x100);
        rdata[at..at + 6].copy_from_slice(name);
    }
    let p = load(pe(&with_rdata(rdata), &[(IMPORT_DIR, RDATA, 80)]));
    assert_eq!(p.headers.libraries, ["A.dll", "b.dll", "c.dll"]);
}
