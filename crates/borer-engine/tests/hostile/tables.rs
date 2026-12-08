//! PE import, delay-load and export tables load in bounded time and memory.
//!
//! The loader walks each table itself, a descriptor and an entry at a time
//! against one limit, mapping every address through one sorted index of the
//! sections and reading every name as its head. A table behind every row a
//! header can count, one of empty descriptors, one in a section's alignment
//! slack and names a mebibyte long each load within the bound; a table past
//! the limit is refused whole, and an entry whose name maps nowhere keeps its
//! own slot.

use borer_engine::analysis::render::{protection_tsv, triage};
use borer_engine::analysis::{Analysis, Overlay};
use borer_engine::headers::ExportsUnread;
use borer_engine::program::{Program, SymbolKind};
use borer_engine::text::OUTSIDE_MAX;

use super::discover::{EMPTY_ROWS, behind_empty_rows, load_within_the_bound};
use super::{
    CODE, DATA, EXPORT_DIR, IMAGE_BASE, IMPORT_DIR, OPTIONAL, PE_AT, Sec, descriptor,
    export_directory, load, measured, pe, pe32, put16, put32, put64, serial, text,
};

/// Where the data of [`behind_empty_rows`] maps.
const AT: u32 = 0x2000;

/// Where `.rdata` maps in the images built beside a `.text`.
pub(super) const RDATA: u32 = 0x2000;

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
pub(super) fn of_kind(p: &Program, kind: SymbolKind) -> Vec<(String, u64)> {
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
        summary.contains(
            "import table implausible (65537+ descriptors and entries, past the limit of 65536, the most a table may name): not read"
        ),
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
    let p = load_within_the_bound(exports_behind_many_rows());
    assert_eq!(p.headers.implausible_exports, None);
    let exports = of_kind(&p, SymbolKind::Export);
    assert_eq!(exports.len(), EXPORTS);
    assert_eq!(exports[0], ("e00000".to_owned(), va(0x11_2040)));
    assert_eq!(exports[EXPORTS - 1], ("e65535".to_owned(), va(0x13_203e)));
}

/// Returns an image of an export table of [`EXPORTS`] names behind every row
/// a header can count, and a debug directory no row maps.
///
/// Three mebibytes of overlay let the file allow the [`EXPORTS`] symbols
/// beside the heap its rows take and, entangled, the copy of it the tables
/// are read from.
fn exports_behind_many_rows() -> Vec<u8> {
    let mut b = pe(
        &behind_empty_rows(exports_table()),
        &[(EXPORT_DIR, AT, 40), (DEBUG_DIR, 0x7fff_0000, 28)],
    );
    b.resize(b.len() + 0x30_0000, 0);
    b
}

/// Returns the bytes of an export directory of [`EXPORTS`] names at their
/// start, its tables after it, for a section at [`AT`].
fn exports_table() -> Vec<u8> {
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
    data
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
    assert_eq!(
        p.headers.implausible_exports,
        Some(ExportsUnread::Ordinals(0x10_0000))
    );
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
pub(super) fn with_rdata(rdata: Vec<u8>) -> Vec<Sec> {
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
pub(super) fn within_the_heap_bar(bytes: Vec<u8>) -> Program {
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

/// Returns whether `p` carries the warning that its import walks met
/// `first` and `count` damages in all.
fn damaged(p: &Program, first: &str, count: usize) -> bool {
    let line = format!(
        "the headers do not all parse ({first}; {count} in all); read leniently, what does not parse is skipped"
    );
    p.headers.lenient.contains(&line)
}

/// An import or delay-load directory that maps nowhere is named so.
#[test]
fn a_directory_that_maps_nowhere_is_named() {
    let _serial = serial();
    for (slot, first) in [
        (IMPORT_DIR, "the import table: the directory maps nowhere"),
        (
            DELAY_DIR,
            "the delay-load table: the directory maps nowhere",
        ),
    ] {
        let p = load(pe(
            &with_rdata(vec![0u8; 0x400]),
            &[(slot, 0x7000_0000, 40)],
        ));
        assert!(damaged(&p, first, 1), "{:?}", p.headers.lenient);
    }
}

/// Descriptors the end of the file cuts are named so.
#[test]
fn descriptors_past_the_end_of_the_file_are_named() {
    let _serial = serial();
    let p = load(pe(
        &with_rdata(vec![0u8; 0x400]),
        &[(IMPORT_DIR, RDATA + 0x3f0, 40)],
    ));
    let first = "the import table: the descriptors run past the end of the file";
    assert!(damaged(&p, first, 1), "{:?}", p.headers.lenient);
}

/// Entries the end of the file cuts are named with their module, and the
/// one before the cut is read.
#[test]
fn entries_past_the_end_of_the_file_are_named() {
    let _serial = serial();
    let mut rdata = vec![0u8; 0x400];
    descriptor(&mut rdata, 0, RDATA + 0x3f8, RDATA + 0xa0, RDATA + 0x3f8);
    rdata[0xa0..0xa6].copy_from_slice(b"X.dll\0");
    put64(&mut rdata, 0x3f8, BY_ORDINAL | 5);
    let p = load(pe(&with_rdata(rdata), &[(IMPORT_DIR, RDATA, 40)]));
    let first = "the import table: the entries of X.dll run past the end of the file";
    assert!(damaged(&p, first, 1), "{:?}", p.headers.lenient);
    assert_eq!(
        of_kind(&p, SymbolKind::Import),
        [("X.dll!x_ord5".to_owned(), va(RDATA + 0x3f8))]
    );
}

/// Address tables that map nowhere are named by the first module and
/// counted.
#[test]
fn address_tables_that_map_nowhere_are_named_and_counted() {
    let _serial = serial();
    let mut rdata = vec![0u8; 0x400];
    descriptor(&mut rdata, 0, RDATA + 0x100, RDATA + 0xa0, 0x7000_0000);
    descriptor(&mut rdata, 20, RDATA + 0x100, RDATA + 0xb0, 0x7000_0000);
    rdata[0xa0..0xa6].copy_from_slice(b"X.dll\0");
    rdata[0xb0..0xb6].copy_from_slice(b"Y.dll\0");
    put64(&mut rdata, 0x100, BY_ORDINAL | 5);
    let p = load(pe(&with_rdata(rdata), &[(IMPORT_DIR, RDATA, 60)]));
    let first = "the import table: the address table of X.dll maps nowhere";
    assert!(damaged(&p, first, 2), "{:?}", p.headers.lenient);
    assert_eq!(of_kind(&p, SymbolKind::Import), []);
}

/// A module whose name maps nowhere is `(unnamed)` in its imports and the
/// empty name among the libraries.
#[test]
fn a_module_whose_name_maps_nowhere_is_unnamed() {
    let _serial = serial();
    let mut rdata = vec![0u8; 0x400];
    descriptor(&mut rdata, 0, RDATA + 0x100, 0x7000_0000, RDATA + 0x200);
    put64(&mut rdata, 0x100, u64::from(RDATA + 0x300));
    put64(&mut rdata, 0x200, u64::from(RDATA + 0x300));
    rdata[0x300..0x304].copy_from_slice(b"\0\0f\0");
    let p = load(pe(&with_rdata(rdata), &[(IMPORT_DIR, RDATA, 40)]));
    assert_eq!(
        of_kind(&p, SymbolKind::Import),
        [("(unnamed)!f".to_owned(), va(RDATA + 0x200))]
    );
    assert_eq!(p.headers.libraries, [""]);
}

/// Returns a PE32 image of one `.text` named `name`, its optional header
/// `optional` bytes long, the section table moved to where that length ends.
fn short_optional_header(name: &'static str, optional: usize) -> Vec<u8> {
    short_optional_header_over(name, optional, text())
}

/// Returns [`short_optional_header`]'s image with `code` as its `.text`.
fn short_optional_header_over(name: &'static str, optional: usize, code: Vec<u8>) -> Vec<u8> {
    const OPTIONAL32: usize = 224;
    let mut b = pe32(&[Sec::sound(name, 0x1000, code, CODE)], &[]);
    let opt = PE_AT + 24;
    b.copy_within(opt + OPTIONAL32..opt + OPTIONAL32 + 40, opt + optional);
    put16(&mut b, PE_AT + 20, u16::try_from(optional).expect("fits"));
    b
}

/// An export entry the section table's first row overlaps, the optional
/// header ending where the data directories begin, leaves the row its name.
///
/// The entry is hidden from the parser by zeroing it, and the row was parsed
/// from the zeroes.
#[test]
fn an_export_entry_over_a_rows_name_leaves_the_name() {
    let _serial = serial();
    let mut b = short_optional_header(".text", 0x60);
    put32(&mut b, PE_AT + 24 + 92, 1);
    let p = load(b);
    assert_eq!(p.sections[0].name, ".text");
}

/// An export entry over the first row's memory size and address leaves the
/// section where the row maps it.
///
/// The row's name ends in the directory count, one.
#[test]
fn an_export_entry_over_a_rows_addresses_leaves_them() {
    let _serial = serial();
    let p = load(short_optional_header(".rw\0\u{1}", 0x58));
    assert_eq!(p.sections[0].name, ".rw");
    assert_eq!(p.sections[0].va.0, 0x40_1000);
    assert_eq!(p.sections[0].vsize, 0x200);
}

/// An export entry a section's bytes hold reads as the file states it.
///
/// The entry's bytes spell `K.dll`, and an import descriptor names its
/// module there, through a section over the headers; the walk read the
/// zeroes the entry was hidden by.
#[test]
fn an_export_entry_a_section_holds_reads_as_the_file_states_it() {
    let _serial = serial();
    reads_as_the_file_states_it(EXPORT_DIR, 0);
}

/// Bytes appended to a file to take it past the length up to which an
/// entangled entry is left for the parser, so the entry is hidden.
const PAST_KEPT: usize = 256 << 10;

/// A hidden export entry a section's bytes hold reads as stated.
///
/// The file is too long for the entry to be left for the parser; hidden
/// from the parse, the import walk reads the file's own bytes.
#[test]
fn a_hidden_export_entry_a_section_holds_reads_as_the_file_states_it() {
    let _serial = serial();
    reads_as_the_file_states_it(EXPORT_DIR, PAST_KEPT);
}

/// Checks that the entry of `slot` names an import's module as stated.
///
/// The entry spells `K.dll`, a section over the headers holds it, and
/// `overlay` bytes are appended to the file.
fn reads_as_the_file_states_it(slot: usize, overlay: usize) {
    let mut rdata = vec![0u8; 0x400];
    let entry = PE_AT + 24 + 112 + 8 * slot;
    let name = 0x5000 + u32::try_from(entry).expect("fits");
    descriptor(&mut rdata, 0, RDATA + 0x100, name, RDATA + 0x200);
    put64(&mut rdata, 0x100, u64::from(RDATA + 0x300));
    put64(&mut rdata, 0x200, u64::from(RDATA + 0x300));
    rdata[0x300..0x304].copy_from_slice(b"\0\0f\0");
    let mut secs = with_rdata(rdata);
    secs.push(Sec::sound(".hdr", 0x5000, vec![0u8; 0x200], DATA));
    let dirs = [
        (slot, u32::from_le_bytes(*b"K.dl"), u32::from(b'l')),
        (IMPORT_DIR, RDATA, 40),
    ];
    let mut b = pe(&secs, &dirs);
    put32(&mut b, PE_AT + 24 + OPTIONAL + 2 * 40 + 20, 0);
    b.resize(b.len() + overlay, 0);
    let p = load(b);
    assert_eq!(
        of_kind(&p, SymbolKind::Import),
        [("K.dll!f".to_owned(), va(RDATA + 0x200))]
    );
    assert_eq!(p.headers.libraries, ["K.dll"]);
}

/// The warning an export entry hidden although entangled with its headers
/// carries.
const HIDDEN: &str = "the export entry was hidden from the header parse although it overlaps the headers it describes: answers read through it may be off";

/// An export entry over a row's address, in a header whose data directories
/// run on through the section table, is hidden from the parser all the same
/// and the hiding named.
///
/// The row's name ends in the directory count, sixteen; the load
/// configuration in `.text` names a handler table. Zeroed for the parse, the
/// row maps `.text` at the image base and the configuration is not found,
/// which the warning says may happen: the parser would otherwise reserve the
/// export tables the entry names at the counts their directory states.
#[test]
fn an_export_entry_over_a_rows_address_is_hidden_and_named() {
    let _serial = serial();
    let mut b = short_optional_header(".rw\0\u{10}", 0x58);
    let opt = PE_AT + 24;
    put32(&mut b, opt + 96 + 10 * 8, 0x1100);
    put32(&mut b, opt + 96 + 10 * 8 + 4, 0x48);
    let text_at = 0x400 + 0x100;
    put32(&mut b, text_at, 0x48);
    put32(&mut b, text_at + 0x40, 0x40_1180);
    put32(&mut b, text_at + 0x44, 1);
    let p = load(b);
    assert!(
        p.headers.lenient.iter().any(|w| w == HIDDEN),
        "{:?}",
        p.headers.lenient
    );
}

/// A TLS callback list read through a section over the headers, at the
/// export entry, keeps the callback the entry's bytes name.
///
/// The entry states `0x401000` and a zero size, so the list is one callback
/// and its end; zeroed for the parse, the list was empty.
#[test]
fn a_tls_callback_at_the_export_entry_is_kept() {
    let _serial = serial();
    tls_callback_at_the_export_entry(0);
}

/// A TLS callback list at a hidden export entry keeps its callback.
///
/// The file is too long for the entry to be left for the parser; hidden
/// from the parse, the list reads the file's own bytes.
#[test]
fn a_tls_callback_at_a_hidden_export_entry_is_kept() {
    let _serial = serial();
    tls_callback_at_the_export_entry(PAST_KEPT);
}

/// Checks that a TLS list at the export entry holds its one callback.
///
/// `overlay` bytes are appended to the file.
fn tls_callback_at_the_export_entry(overlay: usize) {
    const TLS_DIR: usize = 9;
    let entry = u32::try_from(PE_AT + 24 + 96).expect("fits");
    let mut rdata = vec![0u8; 0x200];
    put32(&mut rdata, 8, 0x40_2100);
    put32(&mut rdata, 12, 0x40_5000 + entry);
    let secs = [
        Sec::sound(".text", 0x1000, text(), CODE),
        Sec::sound(".rdata", RDATA, rdata, DATA),
        Sec::sound(".hdr", 0x5000, vec![0u8; 0x200], DATA),
    ];
    let mut b = pe32(&secs, &[(EXPORT_DIR, 0x40_1000, 0), (TLS_DIR, RDATA, 24)]);
    put32(&mut b, PE_AT + 24 + 224 + 2 * 40 + 20, 0);
    b.resize(b.len() + overlay, 0);
    let p = load(b);
    assert_eq!(p.headers.tls_callbacks, [0x40_1000]);
}

/// An export entry a section over the headers covers, naming a table of
/// [`EXPORTS`] names behind every row a header can count, is hidden all the
/// same, the load within the bound and the hiding named.
#[test]
fn an_entangled_export_entry_naming_a_long_table_is_hidden_and_named() {
    let _serial = serial();
    let mut b = exports_behind_many_rows();
    entangle(&mut b);
    let p = load_within_the_bound(b);
    assert_eq!(of_kind(&p, SymbolKind::Export).len(), EXPORTS);
    assert!(
        p.headers.lenient.iter().any(|w| w == HIDDEN),
        "{:?}",
        p.headers.lenient
    );
}

/// A `.bss` row, no file bytes at file offset zero, does not entangle the
/// export entry with the headers: an export table past the ordinal space is
/// hidden from the parser and refused without the warning.
#[test]
fn a_bss_row_at_file_offset_zero_leaves_the_export_entry_hidden_quietly() {
    let _serial = serial();
    let mut rdata = vec![0u8; 0x400];
    put32(&mut rdata, 20, 0x10_0000);
    put32(&mut rdata, 24, 0x10_0000);
    let mut secs = with_rdata(rdata);
    secs.push(Sec::sound(".bss", 0x3000, Vec::new(), DATA));
    let mut b = pe(&secs, &[(EXPORT_DIR, RDATA, 40)]);
    put32(&mut b, PE_AT + 24 + OPTIONAL + 2 * 40 + 20, 0);
    let p = load(b);
    assert_eq!(
        p.headers.implausible_exports,
        Some(ExportsUnread::Ordinals(0x10_0000))
    );
    assert!(
        !p.headers.lenient.iter().any(|w| w == HIDDEN),
        "{:?}",
        p.headers.lenient
    );
}

/// Points the first section row of an image [`pe`] built at the headers, so
/// that its export entry is entangled with them.
fn entangle(b: &mut [u8]) {
    let row = PE_AT + 24 + OPTIONAL;
    put32(b, row + 8, 0x200);
    put32(b, row + 12, 0x1000);
    put32(b, row + 16, 0x200);
    put32(b, row + 20, 0);
}

/// Checks that `b` loads within the bound with its entangled export entry
/// hidden and the hiding named.
fn hidden_within_the_bound(b: Vec<u8>) {
    let p = load_within_the_bound(b);
    assert!(
        p.headers.lenient.iter().any(|w| w == HIDDEN),
        "{:?}",
        p.headers.lenient
    );
}

/// An entangled export entry behind rows of one byte of memory and no file
/// bytes is hidden.
///
/// The rows seem to hold the table, but the parser skips them, finds it
/// behind them and walks it.
#[test]
fn an_entangled_export_table_behind_rows_without_bytes_is_hidden() {
    let _serial = serial();
    let mut b = exports_behind_many_rows();
    entangle(&mut b);
    for k in 1..EMPTY_ROWS {
        let row = PE_AT + 24 + OPTIONAL + 40 * k;
        put32(&mut b, row + 8, 1);
        put32(&mut b, row + 20, 0);
    }
    hidden_within_the_bound(b);
}

/// An entangled export entry whose directory lies past its row's raw size,
/// in the alignment slack the parser reads, is hidden.
#[test]
fn an_entangled_export_directory_in_alignment_slack_is_hidden() {
    let _serial = serial();
    const SLACK: u32 = 0x40_0000;
    let table = exports_table();
    let mut dir = vec![0u8; 0x200];
    dir[0x100..0x128].copy_from_slice(&table[..40]);
    let mut short = Sec::sound(".edir", SLACK, dir, DATA);
    short.raw_size = Some(0x10);
    short.vsize = 0x10;
    let mut secs = behind_empty_rows(table);
    secs[1] = short;
    let mut b = pe(
        &secs,
        &[
            (EXPORT_DIR, SLACK + 0x100, 40),
            (DEBUG_DIR, 0x7fff_0000, 28),
        ],
    );
    entangle(&mut b);
    hidden_within_the_bound(b);
}

/// An entangled export entry whose directory starts a section stated at an
/// offset off the 512-byte grid is hidden.
#[test]
fn an_entangled_export_directory_off_the_sector_grid_is_hidden() {
    let _serial = serial();
    let mut data = vec![0u8; 0x10];
    data.extend(exports_table());
    let mut b = pe(
        &behind_empty_rows(data),
        &[(EXPORT_DIR, AT, 40), (DEBUG_DIR, 0x7fff_0000, 28)],
    );
    entangle(&mut b);
    let row = PE_AT + 24 + OPTIONAL + 40 * EMPTY_ROWS;
    for field in [16, 20] {
        let v = u32::from_le_bytes(b[row + field..row + field + 4].try_into().expect("four"));
        put32(
            &mut b,
            row + field,
            if field == 20 { v + 0x10 } else { v - 0x10 },
        );
    }
    hidden_within_the_bound(b);
}

/// An export entry over a row's address in a file whose export walk could
/// cost too much is hidden, and the row the parser read from the zeroes is
/// given its own bytes back.
///
/// `.text` is [`int3_run`].
#[test]
fn a_hidden_export_entry_over_a_row_gives_the_row_back() {
    let _serial = serial();
    gives_the_row_back(
        short_optional_header_over(".rw\0\u{1}", 0x58, int3_run()),
        HIDDEN,
    );
}

/// Returns 64 KiB of `int3` after `mov eax, 1; ret`: one run without a NUL
/// as long as the file it is the code of.
fn int3_run() -> Vec<u8> {
    let mut code = vec![0xcc; 0x1_0000];
    code[..6].copy_from_slice(&[0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3]);
    code
}

/// Loads `b` and checks that its first section is `.rw` where its row maps
/// it, 64 KiB at `0x401000`, and that `warning` is among its warnings.
fn gives_the_row_back(b: Vec<u8>, warning: &str) {
    let p = load(b);
    assert_eq!(p.sections[0].name, ".rw");
    assert_eq!(p.sections[0].va.0, 0x40_1000);
    assert_eq!(p.sections[0].vsize, 0x1_0000);
    assert!(
        p.headers.lenient.iter().any(|w| w == warning),
        "{:?}",
        p.headers.lenient
    );
}

/// An entangled export entry naming [`EXPORTS`] names behind every row a
/// header can count, in a file with no run of bytes without a NUL longer
/// than a few, is hidden for its rows alone.
///
/// Every name is `e` and reaches the one function, so the file's length
/// times its longest run stays far under the budget; the parser's walk
/// still scans every row twice for each name.
#[test]
fn an_entangled_export_table_of_short_runs_behind_many_rows_is_hidden() {
    let _serial = serial();
    let (pointers, ordinals, name) = (0x100, 0x100 + 4 * EXPORTS, 0x100 + 6 * EXPORTS);
    let mut data = vec![0u8; name + 0x10];
    let rva = |off: usize| AT + u32::try_from(off).expect("fits");
    put32(&mut data, 16, 1);
    put32(&mut data, 20, 1);
    put32(&mut data, 24, u32::try_from(EXPORTS).expect("fits"));
    put32(&mut data, 28, rva(0x40));
    put32(&mut data, 32, rva(pointers));
    put32(&mut data, 36, rva(ordinals));
    put32(&mut data, 0x40, rva(0x50));
    for k in 0..EXPORTS {
        put32(&mut data, pointers + 4 * k, rva(name));
    }
    data[name] = b'e';
    let mut b = pe(
        &behind_empty_rows(data),
        &[(EXPORT_DIR, AT, 40), (DEBUG_DIR, 0x7fff_0000, 28)],
    );
    entangle(&mut b);
    hidden_within_the_bound(b);
}

/// An import table refused for naming more descriptors and entries than the
/// symbols its file allows says that limit.
///
/// Eight descriptors share one lookup table of 94 words in a file of 2,560
/// bytes, which allows 128 symbols, 123 beside its two section rows.
#[test]
fn an_import_table_past_the_symbols_its_file_allows_names_that_limit() {
    let _serial = serial();
    let mut rdata = vec![0u8; 0x400];
    for k in 0..8 {
        descriptor(
            &mut rdata,
            20 * k,
            RDATA + 0x100,
            RDATA + 0xc0,
            RDATA + 0x100,
        );
    }
    rdata[0xc0..0xc6].copy_from_slice(b"X.dll\0");
    for k in 0..94 {
        put64(&mut rdata, 0x100 + 8 * k, BY_ORDINAL | 1);
    }
    let b = pe(&with_rdata(rdata), &[(IMPORT_DIR, RDATA, 180)]);
    assert_eq!(b.len(), 2_560);
    let summary = load(b).summary();
    assert!(
        summary.contains(
            "import table implausible (124+ descriptors and entries, past the limit of 123, one symbol per 20 file bytes, shared by the import, delay-load and export tables): not read"
        ),
        "{summary}"
    );
}

/// A hidden export entry whose words carry the checksum's sixteen-bit sum
/// when added back gives the checksum of the file as it is.
///
/// An independent sum of the file's words with the entry zeroed is `0xd928`;
/// the entry adds `0x2000` and `0x3000`, `0x1_2928`, folded `0x2929`, and
/// the length `0xa00`.
#[test]
fn a_hidden_export_entry_that_carries_the_sum_is_summed_back() {
    let _serial = serial();
    let mut rdata = vec![0u8; 0x400];
    export_directory(&mut rdata, 0, RDATA, 1, 1);
    let p = load(pe(&with_rdata(rdata), &[(EXPORT_DIR, RDATA, 0x3000)]));
    assert_eq!(p.headers.checksum, Some((0, 0x3329)));
}

/// A hidden export entry at an odd file offset gives the checksum of the
/// file as it is, the file summed again.
///
/// The headers sit one byte later than [`pe`] puts them; an independent sum
/// of the file's words, those at even offsets inside the checksum field left
/// out, is `0xc7a9`, and with the length `0xd1a9`.
#[test]
fn a_hidden_export_entry_at_an_odd_offset_is_summed_again() {
    let _serial = serial();
    let mut rdata = vec![0u8; 0x400];
    export_directory(&mut rdata, 0, RDATA, 1, 1);
    let mut b = pe(&with_rdata(rdata), &[(EXPORT_DIR, RDATA, 0x100)]);
    b.copy_within(PE_AT..0x300, PE_AT + 1);
    put32(&mut b, 0x3c, u32::try_from(PE_AT + 1).expect("fits"));
    let original = b.clone();
    let p = load(b);
    assert_eq!(
        of_kind(&p, SymbolKind::Export),
        [("Exp".to_owned(), va(0x1000))]
    );
    assert!(p.bytes == original, "the file was not put back");
    assert_eq!(p.headers.checksum, Some((0, 0xd1a9)));
}

/// An entangled export entry in a file just past the length an entry is
/// left in place for is hidden.
///
/// The parser's walk would be quick: the file is zeroes but for its headers
/// and one `ret`, so its runs are short, and its rows are two. The
/// directory states as many functions and names as the file has bytes, which
/// the parser reserves tables for, so the load must hold none.
#[test]
fn an_entangled_export_entry_in_a_long_file_is_hidden() {
    let _serial = serial();
    let mut rdata = vec![0u8; 0x4_0000];
    let len = 0x400 + 0x200 + rdata.len();
    let count = u32::try_from(len).expect("fits");
    put32(&mut rdata, 20, count);
    put32(&mut rdata, 24, count);
    let mut code = vec![0u8; 0x200];
    code[0] = 0xc3;
    let secs = [
        Sec::sound(".text", 0x1000, code, CODE),
        Sec::sound(".rdata", RDATA, rdata, DATA),
    ];
    let mut b = pe(&secs, &[(EXPORT_DIR, RDATA, 40)]);
    assert_eq!(b.len(), len);
    entangle(&mut b);
    let (p, extra) = measured(|| load(b));
    assert!(
        extra <= 8 * len,
        "a {len}-byte file held {extra} bytes beyond it"
    );
    assert!(
        p.headers.lenient.iter().any(|w| w == HIDDEN),
        "{:?}",
        p.headers.lenient
    );
}

/// The TLS directory's slot.
const TLS_DIR: usize = 9;

/// Returns the `tls:` line of `p`'s summary, empty when it has none.
fn tls_line(p: &Program) -> String {
    p.headers
        .render(&p.bytes)
        .lines()
        .find(|l| l.starts_with("tls:"))
        .unwrap_or_default()
        .to_owned()
}

/// Returns a PE32+ image whose TLS directory starts `.rdata`, naming its
/// index at `+0x28` and its callbacks `words` from `+0x40`, then a zero word.
fn tls_list(words: &[u64]) -> Vec<u8> {
    let mut rdata = vec![0u8; 0x40 + 8 * (words.len() + 1)];
    put64(&mut rdata, 0x10, va(RDATA + 0x28));
    put64(&mut rdata, 0x18, va(RDATA + 0x40));
    for (k, &w) in words.iter().enumerate() {
        put64(&mut rdata, 0x40 + 8 * k, w);
    }
    pe(&with_rdata(rdata), &[(TLS_DIR, RDATA, 40)])
}

/// The `tls:` line names sixteen callbacks and counts the rest.
///
/// It spelled every callback the list held, whatever its length.
#[test]
fn the_tls_line_names_sixteen_callbacks_and_counts_the_rest() {
    let _serial = serial();
    let words: Vec<u64> = (0..17).map(|k| va(0x1000) + k).collect();
    let sixteen = "0x140001000, 0x140001001, 0x140001002, 0x140001003, 0x140001004, 0x140001005, 0x140001006, 0x140001007, 0x140001008, 0x140001009, 0x14000100a, 0x14000100b, 0x14000100c, 0x14000100d, 0x14000100e, 0x14000100f";
    assert_eq!(
        tls_line(&load(tls_list(&words))),
        format!("tls:     17 callbacks [{sixteen}, ... 1 more]")
    );
    assert_eq!(
        tls_line(&load(tls_list(&words[..16]))),
        format!("tls:     16 callbacks [{sixteen}]")
    );
}

/// The `tls:` line names each callback once, in slot order, and says how
/// many are distinct.
#[test]
fn the_tls_line_names_each_callback_once() {
    let _serial = serial();
    let p = load(tls_list(&[va(0x1002), va(0x1000), va(0x1002)]));
    assert_eq!(p.headers.tls_callbacks.len(), 3);
    assert_eq!(
        tls_line(&p),
        "tls:     3 callbacks, 2 distinct [0x140001002, 0x140001000]"
    );
}

/// Returns the warnings of `p` on where its TLS callback list ends.
fn tls_notes(p: &Program) -> Vec<&str> {
    p.headers
        .lenient
        .iter()
        .map(String::as_str)
        .filter(|w| w.starts_with("the TLS callback list"))
        .collect()
}

/// Returns the PE32+ image of the first case of
/// [`the_tls_index_is_read_where_a_callback_is_no_address`]: a callback,
/// then `0xf4`.
fn tls_no_address() -> Vec<u8> {
    tls_list(&[va(0x1000), 0xf4])
}

/// The TLS index is read where a callback slot holds no address in the
/// image, in a PE32+ and a PE32, and the slot is named.
///
/// The index came from the parser's TLS directory, which it dropped whole
/// for that slot.
#[test]
fn the_tls_index_is_read_where_a_callback_is_no_address() {
    let _serial = serial();
    let p = load(tls_no_address());
    assert_eq!(p.headers.tls_callbacks, [0x1_4000_1000]);
    assert_eq!(p.headers.tls_index, Some(0x1_4000_2028));
    assert_eq!(
        tls_notes(&p),
        [
            "the TLS callback list ends at slot 1 (0x140002048), which holds 0xf4, no address in the image"
        ]
    );
    let mut rdata = vec![0u8; 0x40];
    put32(&mut rdata, 8, 0x40_2020);
    put32(&mut rdata, 12, 0x40_2030);
    put32(&mut rdata, 0x30, 0x40_1000);
    put32(&mut rdata, 0x34, 0xf4);
    let p = load(pe32(&with_rdata(rdata), &[(TLS_DIR, RDATA, 24)]));
    assert_eq!(p.headers.tls_callbacks, [0x40_1000]);
    assert_eq!(p.headers.tls_index, Some(0x40_2020));
    assert_eq!(
        tls_notes(&p),
        [
            "the TLS callback list ends at slot 1 (0x402034), which holds 0xf4, no address in the image"
        ]
    );
}

/// Returns row `i` of the section table of an image [`pe`] built.
fn row(i: usize) -> usize {
    PE_AT + 24 + OPTIONAL + 40 * i
}

/// Reads the little-endian `u32` at `at`.
fn get32(b: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(b[at..at + 4].try_into().expect("four"))
}

/// A TLS callback list whose rows offer more slots than the file has words
/// is cut at that many, the cut named, within the heap bar.
///
/// Fifteen rows share one 0x8000 bytes of callbacks, 61,440 slots, in a
/// file of 4,416 words. The list was cut at 64.
#[test]
fn a_tls_list_longer_than_the_files_words_is_cut_at_them() {
    let _serial = serial();
    let mut rdata = vec![0u8; 0x28];
    put64(&mut rdata, 0x18, va(0x3000));
    let mut d = vec![0u8; 0x8000];
    for k in 0..4_096 {
        put64(&mut d, 8 * k, va(0x1000));
    }
    let mut secs = with_rdata(rdata);
    secs.push(Sec::sound(".d", 0x3000, d, DATA));
    for k in 1..15 {
        secs.push(Sec::sound(".d", 0x3000 + 0x8000 * k, Vec::new(), DATA));
    }
    secs.push(Sec::sound(".z", 0x7_b000, Vec::new(), DATA));
    let mut b = pe(&secs, &[(TLS_DIR, RDATA, 40)]);
    assert_eq!(get32(&b, row(2) + 20), 0xa00);
    for i in 3..17 {
        put32(&mut b, row(i) + 8, 0x8000);
        put32(&mut b, row(i) + 16, 0x8000);
        put32(&mut b, row(i) + 20, 0xa00);
    }
    assert_eq!(get32(&b, row(1) + 20), 0x800);
    put32(&mut b, row(17) + 8, 0x200);
    put32(&mut b, row(17) + 16, 0x200);
    put32(&mut b, row(17) + 20, 0x800);
    assert_eq!(b.len(), 35_328);
    let p = within_the_heap_bar(b);
    assert_eq!(p.headers.tls_callbacks, vec![0x1_4000_1000; 4_416]);
    assert_eq!(
        tls_notes(&p),
        ["the TLS callback list runs past 4416 entries: the rest is not read"]
    );
    tls_counted(&p, "at least 4416");
}

/// Checks that the protection report and the triage of `p` count its TLS
/// callbacks as `count`.
fn tls_counted(p: &Program, count: &str) {
    let a = Analysis::compute(p);
    let protection = protection_tsv(p, &a);
    let line = format!("{count} TLS callback(s), which run before the entry point");
    assert!(protection.contains(&line), "{protection}");
    let spots = &triage(p, &a, &Overlay::default()).blind_spots;
    let spot = format!("{count} TLS callbacks run before the entry point");
    assert!(spots.iter().any(|s| s.starts_with(&spot)), "{spots:?}");
}

/// Returns a PE32+ image whose TLS callbacks are `words` words that fill
/// the file bytes of the last section, at 0x3000, whose memory size is
/// `vsize`.
fn tls_filling_its_section(words: usize, vsize: u32) -> Vec<u8> {
    let mut rdata = vec![0u8; 0x28];
    put64(&mut rdata, 0x18, va(0x3000));
    let mut d = vec![0u8; 8 * words];
    for k in 0..words {
        put64(&mut d, 8 * k, va(0x1000));
    }
    let mut last = Sec::sound(".d", 0x3000, d, DATA);
    last.vsize = vsize;
    let mut secs = with_rdata(rdata);
    secs.push(last);
    pe(&secs, &[(TLS_DIR, RDATA, 40)])
}

/// A TLS callback list that runs on past its section's file bytes, into
/// its memory, ends there: the loader reads zeroes.
///
/// The list was cut at 64.
#[test]
fn a_tls_list_past_its_sections_file_bytes_ends_there() {
    let _serial = serial();
    let p = load(tls_filling_its_section(128, 0x1000));
    assert_eq!(p.headers.tls_callbacks, vec![0x1_4000_1000; 128]);
    assert_eq!(tls_notes(&p), Vec::<&str>::new());
}

/// A TLS callback list that runs on out of the image, past the last page of
/// its section, keeps its first 64 callbacks, and the slot is named.
#[test]
fn a_tls_list_out_of_the_image_keeps_its_first_64() {
    let _serial = serial();
    let p = load(tls_filling_its_section(512, 0x1000));
    assert_eq!(p.headers.tls_callbacks, vec![0x1_4000_1000; 64]);
    assert_eq!(
        tls_notes(&p),
        [
            "the TLS callback list ends at slot 512 (0x140004000), which no section holds: only its first 64 callbacks are kept"
        ]
    );
    tls_counted(&p, "at least 64");
}

/// A TLS callback list that runs on past its section's memory size, into
/// the rest of the section's last page, ends there: the loader maps that
/// page and fills it with zeroes.
///
/// The slot past the memory size was called damage, and the list cut at 64.
#[test]
fn a_tls_list_into_its_sections_last_page_ends_there() {
    let _serial = serial();
    let p = load(tls_filling_its_section(128, 0x400));
    assert_eq!(p.headers.tls_callbacks, vec![0x1_4000_1000; 128]);
    assert_eq!(tls_notes(&p), Vec::<&str>::new());
}

/// A TLS callback into the rest of its section's last page, past the
/// section's memory size, is an address in the image.
///
/// It was called no address in the image, and the list emptied.
#[test]
fn a_tls_callback_into_a_sections_last_page_is_an_address() {
    let _serial = serial();
    let p = load(tls_list(&[va(0x1800)]));
    assert_eq!(p.headers.tls_callbacks, [0x1_4000_1800]);
    assert_eq!(tls_notes(&p), Vec::<&str>::new());
}

/// The warning a TLS entry hidden although entangled with its headers
/// carries.
const TLS_HIDDEN: &str = "the TLS entry was hidden from the header parse although it overlaps the headers it describes: answers read through it may be off";

/// A million TLS callbacks behind every row a header can count load within
/// the bound, the first 65,536 kept, the cut named and the line short.
///
/// The parser mapped each callback by a scan of every row.
#[test]
fn many_tls_callbacks_behind_many_rows_load_within_the_bound() {
    let _serial = serial();
    const CALLBACKS: usize = 1_000_000;
    let mut data = vec![0u8; 0x40 + (CALLBACKS + 1) * 8];
    put64(&mut data, 0x10, va(AT + 0x28));
    put64(&mut data, 0x18, va(AT + 0x40));
    for k in 0..CALLBACKS {
        put64(&mut data, 0x40 + 8 * k, va(AT));
    }
    let p = load_within_the_bound(pe(&behind_empty_rows(data), &[(TLS_DIR, AT, 40)]));
    assert_eq!(p.headers.tls_callbacks, vec![0x1_4000_2000; 65_536]);
    assert_eq!(p.headers.tls_index, Some(0x1_4000_2028));
    assert_eq!(
        tls_notes(&p),
        ["the TLS callback list runs past 65536 entries: the rest is not read"]
    );
    assert_eq!(
        tls_line(&p),
        "tls:     at least 65536 callbacks, at least 1 distinct [0x140002000]"
    );
}

/// A TLS callback slot that holds no address leaves the header parse
/// strict.
///
/// The parser refused the word, failing the strict parse.
#[test]
fn a_bad_tls_callback_leaves_the_header_parse_strict() {
    let _serial = serial();
    let p = load(tls_no_address());
    assert!(
        !p.headers
            .lenient
            .iter()
            .any(|w| w.contains("do not all parse")),
        "{:?}",
        p.headers.lenient
    );
}

/// A TLS entry over a row's memory size and address, in a file whose walks
/// could cost too much, is hidden, and the row the parser read from the
/// zeroes is given its own bytes back.
///
/// The section table starts at 0x138, so the entry at 0x140 is the row's
/// `VirtualSize` and `VirtualAddress`.
#[test]
fn a_hidden_tls_entry_over_a_row_gives_the_row_back() {
    let _serial = serial();
    let b = short_optional_header_over(".rw", 0xa0, int3_run());
    assert_eq!(b.len(), 66_560);
    gives_the_row_back(b, TLS_HIDDEN);
}

/// A sound TLS directory hidden from the parser is read, listed among the
/// directories, and the file given back as it was.
///
/// Its checksum is the one summed over the file as it is: an independent sum
/// of its words gives `0x965a`, and `0x7632` without the entry's words.
#[test]
fn a_hidden_tls_directory_is_listed_and_given_back() {
    let _serial = serial();
    let bytes = tls_list(&[va(0x1000), va(0x1002)]);
    assert_eq!(bytes.len(), 2_048);
    let original = bytes.clone();
    let p = load(bytes);
    assert!(p.bytes == original, "the file was not put back");
    assert_eq!(p.headers.checksum, Some((0, 0x965a)));
    assert!(
        p.headers.directories.contains(&"tls"),
        "{:?}",
        p.headers.directories
    );
    assert_eq!(p.headers.tls_callbacks, [0x1_4000_1000, 0x1_4000_1002]);
    assert_eq!(p.headers.tls_index, Some(0x1_4000_2028));
}

/// Hidden export and TLS entries both have their words added back to the
/// checksum, and both tables are read.
///
/// An independent sum of the file's words gives `0x37bd`; with only the
/// export entry's words added back, `0x1695`.
#[test]
fn hidden_export_and_tls_entries_are_summed_back() {
    let _serial = serial();
    let mut rdata = vec![0u8; 0x400];
    export_directory(&mut rdata, 0, RDATA, 1, 1);
    put64(&mut rdata, 0x110, va(RDATA + 0x128));
    put64(&mut rdata, 0x118, va(RDATA + 0x140));
    put64(&mut rdata, 0x140, va(0x1000));
    let dirs = [(EXPORT_DIR, RDATA, 0x100), (TLS_DIR, RDATA + 0x100, 40)];
    let bytes = pe(&with_rdata(rdata), &dirs);
    let original = bytes.clone();
    let p = load(bytes);
    assert!(p.bytes == original, "the file was not put back");
    assert_eq!(p.headers.checksum, Some((0, 0x37bd)));
    assert_eq!(
        of_kind(&p, SymbolKind::Export),
        [("Exp".to_owned(), va(0x1000))]
    );
    assert_eq!(p.headers.tls_callbacks, [0x1_4000_1000]);
}

/// A TLS entry a section's bytes hold reads as the file states it.
///
/// The entry's bytes spell `K.dll`, and an import descriptor names its
/// module there, through a section over the headers; hidden whatever the
/// cost, the walk would read the zeroes.
#[test]
fn a_tls_entry_a_section_holds_reads_as_the_file_states_it() {
    let _serial = serial();
    reads_as_the_file_states_it(TLS_DIR, 0);
}

/// A hidden TLS entry a section's bytes hold reads as stated.
///
/// The file is too long for the entry to be left for the parser.
#[test]
fn a_hidden_tls_entry_a_section_holds_reads_as_the_file_states_it() {
    let _serial = serial();
    reads_as_the_file_states_it(TLS_DIR, PAST_KEPT);
}

/// Returns a PE32 with an entangled TLS entry naming `callbacks` callbacks.
///
/// The TLS directory starts `.rdata`, which is `rdata`, and its callbacks
/// run from 0x20; a section over the headers has the row that covers the
/// entry, and `dirs` are the other data directories.
fn entangled_tls(mut rdata: Vec<u8>, callbacks: usize, dirs: &[(usize, u32, u32)]) -> Vec<u8> {
    let mut code = vec![0u8; 0x200];
    code[0] = 0xc3;
    put32(&mut rdata, 12, 0x40_2020);
    for k in 0..callbacks {
        put32(&mut rdata, 0x20 + 4 * k, 0x40_1000);
    }
    let secs = [
        Sec::sound(".text", 0x1000, code, CODE),
        Sec::sound(".rdata", RDATA, rdata, DATA),
        Sec::sound(".hdr", 0x3_0000, vec![0u8; 0x200], DATA),
    ];
    let mut b = pe32(&secs, &[&[(TLS_DIR, RDATA, 24)], dirs].concat());
    put32(&mut b, PE_AT + 24 + 224 + 2 * 40 + 20, 0);
    b
}

/// An entangled TLS entry left in place for the parser, naming a list of
/// 32,769 callbacks, loads within the heap bar: the parser's list and then
/// borer's.
///
/// A section over the headers covers the entry, and the file has no long
/// run without a NUL, so the parser's walk is cheap and the entry stays;
/// the parser grows its list to 65,536 slots by doubling.
#[test]
fn an_entangled_tls_entry_left_for_the_parser_stays_within_the_heap_bar() {
    let _serial = serial();
    const CALLBACKS: usize = 32_769;
    let b = entangled_tls(vec![0u8; 0x20 + (CALLBACKS + 1) * 4], CALLBACKS, &[]);
    assert_eq!(b.len(), 133_632);
    let p = within_the_heap_bar(b);
    assert_eq!(p.headers.tls_callbacks, vec![0x40_1000; CALLBACKS]);
    assert!(
        !p.headers.lenient.iter().any(|w| w == TLS_HIDDEN),
        "{:?}",
        p.headers.lenient
    );
}

/// A TLS list left for the parser beside imports near the allowance loads
/// within the heap bar, cut at what the allowance leaves.
///
/// The import table's 8,244 entries and its descriptor leave 67 of the 8,312
/// symbols a PE32 of 166,400 bytes and three section rows allows. The 67
/// symbols left hold 67 * 117 / 8 = 979 eight-byte callbacks, and 32 more
/// are read past the allowance: 1,011. The list of 32,769 was read whole beside
/// the imports' symbols, two bytes per file byte past the allowance.
#[test]
fn a_tls_list_beside_imports_at_the_allowance_stays_within_the_heap_bar() {
    let _serial = serial();
    const IMPORTS: usize = 8_244;
    let mut rdata = vec![0u8; 0x2_0100 + (IMPORTS + 1) * 4];
    let words = RDATA + 0x2_0100;
    descriptor(&mut rdata, 0x2_0040, words, RDATA + 0x2_0080, words);
    rdata[0x2_0080..0x2_0086].copy_from_slice(b"X.dll\0");
    for k in 0..IMPORTS {
        put32(&mut rdata, 0x2_0100 + 4 * k, 0x8000_0001);
    }
    let b = entangled_tls(rdata, 32_769, &[(IMPORT_DIR, RDATA + 0x2_0040, 40)]);
    assert_eq!(b.len(), 166_400);
    let p = within_the_heap_bar(b);
    assert_eq!(p.headers.implausible_imports, None);
    assert_eq!(p.headers.tls_callbacks.len(), 1_011);
    assert!(p.headers.tls_callbacks.iter().all(|&c| c == 0x40_1000));
}

/// A `/` row-name patch over a hidden TLS entry is undone before the entry
/// is put back, so the file is given back as it was and its checksum summed
/// over it.
///
/// The section table starts at 0x13e: the patch covers 0x13e..0x142 and the
/// entry 0x140..0x148. Put back last, the patch zeroed 0x140 and 0x141 again.
/// An independent sum of the file's words gives `0x1_a787`.
#[test]
fn a_row_patch_over_a_hidden_tls_entry_is_undone_first() {
    let _serial = serial();
    let b = short_optional_header_over("/1ABCDEF", 0xa6, int3_run());
    assert_eq!(b.len(), 66_560);
    let original = b.clone();
    let p = load(b);
    assert_eq!(&p.bytes[0x13e..0x148], &original[0x13e..0x148]);
    assert!(p.bytes == original, "the file was not put back");
    assert_eq!(p.headers.checksum, Some((0, 0x1_a787)));
    assert!(
        p.headers.lenient.iter().any(|w| w == TLS_HIDDEN),
        "{:?}",
        p.headers.lenient
    );
}

/// A `/` row name whose bytes reach a hidden TLS entry keeps the name the
/// file spells.
///
/// The row-name patch saved its bytes after the entry was zeroed, and the
/// name read those zeroes: `/1` and `/4`.
#[test]
fn a_row_name_over_a_hidden_tls_entry_is_spelled_as_the_file_spells_it() {
    let _serial = serial();
    for name in ["/1ABCDEF", "/40"] {
        let p = load(short_optional_header_over(name, 0xa6, int3_run()));
        assert_eq!(p.sections[0].name, name);
    }
}

/// A TLS entry left in place for the parser, whose address a row-name
/// patch reaches, is read as the file states it, not as the patch left it.
///
/// The section table starts at 0x13d, so the patch over the row's name
/// zeroes the low byte of the entry's address: 0x2040 read as 0x2000, a
/// decoy directory naming another callback.
#[test]
fn a_kept_tls_entry_under_a_row_name_patch_reads_the_files_list() {
    let _serial = serial();
    let mut rdata = vec![0u8; 0x200];
    put32(&mut rdata, 12, 0x40_2100);
    put32(&mut rdata, 0x100, 0x40_1002);
    put32(&mut rdata, 0x40 + 12, 0x40_2180);
    put32(&mut rdata, 0x180, 0x40_1000);
    let secs = [
        Sec::sound("/1A@ \0\0\u{18}", 0x1000, text(), CODE),
        Sec::sound(".rdata", RDATA, rdata, DATA),
    ];
    let mut b = pe32(&secs, &[]);
    let opt = PE_AT + 24;
    b.copy_within(opt + 224..opt + 224 + 80, opt + 0xa5);
    put16(&mut b, PE_AT + 20, 0xa5);
    put32(&mut b, opt + 92, 10);
    assert_eq!(get32(&b, opt + 96 + 72), 0x2040);
    let p = load(b);
    assert_eq!(p.headers.tls_callbacks, [0x40_1000]);
    assert!(
        !p.headers.lenient.iter().any(|w| w == TLS_HIDDEN),
        "{:?}",
        p.headers.lenient
    );
}

/// A TLS callback slot that runs past its section's file bytes reads the
/// rest as the loader has it, zero, not from the next section's file bytes.
///
/// The slot's low half, `0x40001000`, ends `.d`'s raw data; the next
/// section's first bytes, `01 00 00 00`, made it read `0x140001000`.
#[test]
fn a_tls_slot_past_its_sections_file_bytes_reads_zero_there() {
    let _serial = serial();
    let mut rdata = vec![0u8; 0x28];
    put64(&mut rdata, 0x18, va(0x31fc));
    let mut d = vec![0u8; 0x200];
    put32(&mut d, 0x1fc, 0x4000_1000);
    let mut short = Sec::sound(".d", 0x3000, d, DATA);
    short.vsize = 0x1000;
    let mut next = vec![0u8; 0x200];
    next[0] = 1;
    let mut secs = with_rdata(rdata);
    secs.push(short);
    secs.push(Sec::sound(".n", 0x4000, next, DATA));
    let p = load(pe(&secs, &[(TLS_DIR, RDATA, 40)]));
    assert_eq!(p.headers.tls_callbacks, Vec::<u64>::new());
    assert_eq!(
        tls_notes(&p),
        [
            "the TLS callback list ends at slot 0 (0x1400031fc), which holds 0x40001000, no address in the image"
        ]
    );
}

/// A TLS entry left in place for the parser, entangled with the section
/// table and cheap to walk, leaves a plain export entry hidden: the parser
/// never reserves the tables its directory states.
///
/// The section table starts at 0x138, so the TLS entry at 0x140 is the
/// row's memory size and address, a directory of zeroes in `.text`. The
/// export directory states as many functions and names as the file has
/// bytes, which the parser reserves fourteen bytes of tables for each.
#[test]
fn a_kept_tls_entry_leaves_a_plain_export_entry_hidden() {
    let _serial = serial();
    let mut code = vec![0u8; 0x1_0000];
    code[0] = 0xc3;
    let len = 0x400 + code.len();
    let count = u32::try_from(len).expect("fits");
    put32(&mut code, 0x200 + 20, count);
    put32(&mut code, 0x200 + 24, count);
    for field in [28, 32, 36] {
        put32(&mut code, 0x200 + field, 0x1000);
    }
    let mut first = Sec::sound(".text", 0x1000, code, CODE);
    first.vsize = 0x1100;
    let mut b = pe32(&[first], &[(EXPORT_DIR, 0x1200, 40)]);
    let opt = PE_AT + 24;
    b.copy_within(opt + 224..opt + 224 + 40, opt + 0xa0);
    put16(&mut b, PE_AT + 20, 0xa0);
    put32(&mut b, opt + 92, 10);
    assert_eq!(get32(&b, opt + 96 + 72), 0x1100);
    assert_eq!(b.len(), len);
    let p = within_the_heap_bar(b);
    assert!(
        !p.headers.lenient.iter().any(|w| w == TLS_HIDDEN),
        "{:?}",
        p.headers.lenient
    );
}

/// A TLS callback into the zero-filled rest of a section's last page counts
/// that page from the section's own address, not from an absolute one.
///
/// The image base is 0x10000 and the section alignment 0x20000, so the
/// section at 0x20000, 0x100 bytes, maps to 0x50000 and holds 0x48000;
/// rounded as an absolute address its page ended at 0x40000.
#[test]
fn a_tls_callback_into_a_last_page_counts_from_the_sections_address() {
    let _serial = serial();
    let mut d = vec![0u8; 0x100];
    put64(&mut d, 0x18, 0x3_0040);
    put64(&mut d, 0x40, 0x4_8000);
    let mut b = pe(
        &[Sec::sound(".d", 0x2_0000, d, DATA)],
        &[(TLS_DIR, 0x2_0000, 40)],
    );
    let opt = PE_AT + 24;
    put64(&mut b, opt + 24, 0x1_0000);
    put32(&mut b, opt + 32, 0x2_0000);
    put32(&mut b, opt + 56, 0x4_0000);
    let p = load(b);
    assert_eq!(p.headers.tls_callbacks, [0x4_8000]);
    assert_eq!(tls_notes(&p), Vec::<&str>::new());
}

/// A section alignment the sections' addresses do not keep is not the
/// loader's, so no section gets a zero-filled tail from it.
///
/// With `0x8000_0000` stated, every address below it read as held.
#[test]
fn a_section_alignment_the_sections_do_not_keep_gives_no_tail() {
    let _serial = serial();
    let mut rdata = vec![0u8; 0x40];
    put32(&mut rdata, 12, 0x40_2020);
    put32(&mut rdata, 0x20, 0x40_1000);
    put32(&mut rdata, 0x24, 0x1234_5678);
    let mut b = pe32(&with_rdata(rdata), &[(TLS_DIR, RDATA, 24)]);
    put32(&mut b, PE_AT + 24 + 32, 0x8000_0000);
    let p = load(b);
    assert_eq!(p.headers.tls_callbacks, [0x40_1000]);
    assert_eq!(
        tls_notes(&p),
        [
            "the TLS callback list ends at slot 1 (0x402024), which holds 0x12345678, no address in the image"
        ]
    );
}

/// The zero-filled rest of a section's last page ends at `SizeOfImage`.
///
/// The section alignment is 0x10000 and `.rdata`, at 0x20000, would round
/// up to 0x30000; the image is 0x24000 bytes, so 0x28000 is not in it.
#[test]
fn a_last_page_ends_at_the_size_of_the_image() {
    let _serial = serial();
    let mut rdata = vec![0u8; 0x200];
    put64(&mut rdata, 0x18, va(0x2_0040));
    put64(&mut rdata, 0x40, va(0x1_0000));
    put64(&mut rdata, 0x48, va(0x2_8000));
    let secs = [
        Sec::sound(".text", 0x1_0000, text(), CODE),
        Sec::sound(".rdata", 0x2_0000, rdata, DATA),
    ];
    let mut b = pe(&secs, &[(TLS_DIR, 0x2_0000, 40)]);
    put32(&mut b, PE_AT + 24 + 32, 0x1_0000);
    put32(&mut b, PE_AT + 24 + 56, 0x2_4000);
    let p = load(b);
    assert_eq!(p.headers.tls_callbacks, [0x1_4001_0000]);
    assert_eq!(
        tls_notes(&p),
        [
            "the TLS callback list ends at slot 1 (0x140020048), which holds 0x140028000, no address in the image"
        ]
    );
}

/// Bytes of the `.rsrc` whose directories chain one into the next.
const CHAIN: usize = 4 << 20;

/// A resource tree whose every directory's first entry is a subdirectory
/// eight bytes on, through a `.rsrc` of [`CHAIN`] bytes, loads within the
/// bound and the heap bar.
///
/// The version is said to have no name the loader reads.
/// The root's one entry is `RT_VERSION`'s. goblin followed each first
/// entry to the end of the chain, reading every directory's tens of
/// thousands of entries whole on the way, so the load took minutes, and
/// again when the strict parse failed.
#[test]
fn a_resource_chain_through_the_section_loads_within_the_bound() {
    let _serial = serial();
    let mut tree = vec![0u8; CHAIN];
    put16(&mut tree, 14, 1);
    put32(&mut tree, 16, 0x10);
    put32(&mut tree, 20, 0x8000_0018);
    for at in (36..CHAIN - 3).step_by(8) {
        put32(
            &mut tree,
            at,
            0x8000_0000 | u32::try_from(at - 12).expect("fits"),
        );
    }
    let size = u32::try_from(CHAIN).expect("fits");
    let bytes = pe(
        &[
            Sec::sound(".text", 0x1000, text(), CODE),
            Sec::sound(".rsrc", 0x2000, tree, DATA),
        ],
        &[(super::RESOURCE_DIR, 0x2000, size)],
    );
    let len = bytes.len();
    let (p, extra) = measured(|| load_within_the_bound(bytes));
    assert!(
        extra <= 8 * len,
        "a {len}-byte file held {extra} bytes beyond it"
    );
    assert_eq!(p.headers.resources, ["version"]);
    assert_eq!(p.headers.version, Vec::new());
    assert!(
        p.headers
            .lenient
            .iter()
            .any(|l| l
                == "the version resource is not read: the loader's search finds no name by id 1"),
        "{:?}",
        p.headers.lenient
    );
}

/// Thunks in the tables of one ordinal import per word.
const PER_WORD: usize = 65_535;

/// Thunks before the zero word that ends the import table whose words the
/// export and delay-load tables share.
const IMPORTED: usize = 10_000;

/// Returns a PE32 of [`PER_WORD`] ordinal thunks under one import descriptor.
///
/// The thunks run from `.rdata` 0x100, and the descriptor names them as both
/// its tables. With `shared`, a zero word ends the imports after
/// [`IMPORTED`], and a delay-load descriptor and an export directory read the
/// same words.
fn one_ordinal_per_word(shared: bool) -> Vec<u8> {
    let table = 0x100;
    let mut rdata = vec![0u8; table + 4 * (PER_WORD + 1)];
    let words = RDATA + 0x100;
    descriptor(&mut rdata, 0, words, RDATA + 0xa0, words);
    rdata[0xa0..0xa6].copy_from_slice(b"X.dll\0");
    for k in 0..PER_WORD {
        put32(&mut rdata, table + 4 * k, 0x8000_0001);
    }
    let mut dirs = vec![(IMPORT_DIR, RDATA, 40)];
    if shared {
        put32(&mut rdata, table + 4 * IMPORTED, 0);
        put32(&mut rdata, 0x40, 1);
        put32(&mut rdata, 0x44, RDATA + 0xa0);
        put32(&mut rdata, 0x4c, words);
        put32(&mut rdata, 0x50, words);
        put32(
            &mut rdata,
            0x60 + 20,
            u32::try_from(PER_WORD).expect("fits"),
        );
        put32(&mut rdata, 0x60 + 28, words);
        dirs.extend([
            (DELAY_DIR, RDATA + 0x40, 64),
            (EXPORT_DIR, RDATA + 0x60, 40),
        ]);
    }
    pe32(&with_rdata(rdata), &dirs)
}

/// The note on a table the shared allowance of symbols refused gives as why.
pub(super) const SHARED: &str =
    "one symbol per 20 file bytes, shared by the import, delay-load and export tables";

/// An import table of one ordinal per word of a 264 KB PE32 is refused
/// within the heap bar.
///
/// The limit was one entry per word, and each kept a 40-byte `Symbol`, a
/// 24-byte `ImportName` and its name: 24 heap bytes per file byte.
#[test]
fn an_import_table_of_one_ordinal_per_word_is_refused_within_the_heap_bar() {
    let _serial = serial();
    let b = one_ordinal_per_word(false);
    assert_eq!(b.len(), 264_192);
    let p = within_the_heap_bar(b);
    assert_eq!(p.headers.implausible_imports, Some(13_205));
    assert_eq!(of_kind(&p, SymbolKind::Import), []);
    let summary = p.summary();
    let note = format!(
        "import table implausible (13205+ descriptors and entries, past the limit of 13204, {SHARED}): not read"
    );
    assert!(summary.contains(&note), "{summary}");
}

/// Import, export and delay-load tables over the same words of a 264 KB
/// PE32 share one allowance of 13,204 symbols, within the heap bar.
///
/// The imports end at a zero word after [`IMPORTED`] entries and are read;
/// the delay-load entries pass the 3,203 symbols they and their descriptor
/// leave, and the 65,534 addresses the export table counts that are not zero
/// pass the whole allowance, and each of those tables is refused. Each table had a limit of its own, and the three held 35 heap
/// bytes per file byte.
#[test]
fn tables_sharing_their_words_share_one_allowance_within_the_heap_bar() {
    let _serial = serial();
    let p = within_the_heap_bar(one_ordinal_per_word(true));
    assert_eq!(p.headers.implausible_imports, None);
    assert_eq!(of_kind(&p, SymbolKind::Import).len(), 10_000);
    assert_eq!(of_kind(&p, SymbolKind::Export), []);
    assert!(p.headers.delay_imports.is_empty());
    assert_eq!(
        p.headers.implausible_exports,
        Some(ExportsUnread::Symbols {
            wanted: 65_534,
            left: 3_203
        })
    );
    let summary = p.summary();
    let exports = format!(
        "export table implausible (65534 symbols, past the 3203 left of {SHARED}): not read"
    );
    assert!(summary.contains(&exports), "{summary}");
    let delay = format!(
        "delay-load table not read: its 3204+ descriptors and entries pass the 3203 the import table left of the {SHARED}"
    );
    assert!(
        p.headers.lenient.contains(&delay),
        "{:?}",
        p.headers.lenient
    );
}

/// Returns a PE32 whose `.rdata`, `rdata_len` bytes long, holds one import
/// descriptor over `thunks` entries from 0x400 and a zero word.
///
/// The module `module` is named at 0x40. Each entry imports `name` from
/// the hint/name entry at 0x240, or ordinal 1 when `name` is `None`.
fn one_descriptor(module: &[u8], name: Option<&[u8]>, thunks: usize, rdata_len: usize) -> Vec<u8> {
    let mut rdata = vec![0u8; rdata_len];
    descriptor(&mut rdata, 0, RDATA + 0x400, RDATA + 0x40, RDATA + 0x400);
    rdata[0x40..0x40 + module.len()].copy_from_slice(module);
    let thunk = name.map_or(0x8000_0001, |n| {
        rdata[0x242..0x242 + n.len()].copy_from_slice(n);
        RDATA + 0x240
    });
    for k in 0..thunks {
        put32(&mut rdata, 0x400 + 4 * k, thunk);
    }
    pe32(&with_rdata(rdata), &[(IMPORT_DIR, RDATA, 40)])
}

/// Imports by ordinal from a module of 244 characters, as many as the
/// allowance holds, load within the heap bar in files of 264,192 and
/// 328,192 bytes.
///
/// Each was renamed `{module}!{stem}_ord1`, about 491 bytes outside the name
/// budget, and its marks and origin grew by doubling: 13.4 heap bytes per
/// file byte. The 2,080 and 2,584 renames past the budget keep the name the
/// table spelled, `{module}!ORDINAL 1`, already paid for; they were each
/// `<name N>`, which the import hash left out.
#[test]
fn a_long_module_imported_by_ordinal_to_the_allowance_loads_within_the_heap_bar() {
    let _serial = serial();
    let module = [vec![b'A'; 240], b".dll".to_vec()].concat();
    for (thunks, rdata_len, len, kept) in [
        (13_203, 0x4_0200, 264_192, 2_080),
        (16_385, 0x4_FC00, 328_192, 2_584),
    ] {
        let b = one_descriptor(&module, None, thunks, rdata_len);
        assert_eq!(b.len(), len);
        let p = within_the_heap_bar(b);
        assert_eq!(p.headers.implausible_imports, None);
        let imports = of_kind(&p, SymbolKind::Import);
        assert_eq!(imports.len(), thunks);
        let spelled = imports.iter().filter(|(n, _)| n.ends_with("!ORDINAL 1"));
        assert_eq!(spelled.count(), kept);
    }
}

/// Imports of one name of 250 characters, as many as the allowance of a
/// 264,192-byte PE32 holds, load within the heap bar.
#[test]
fn long_names_to_the_allowance_load_within_the_heap_bar() {
    let _serial = serial();
    let b = one_descriptor(b"X.dll", Some(&[b'B'; 250]), 13_203, 0x4_0200);
    assert_eq!(b.len(), 264_192);
    let p = within_the_heap_bar(b);
    assert_eq!(p.headers.implausible_imports, None);
    assert_eq!(of_kind(&p, SymbolKind::Import).len(), 13_203);
}

/// Returns a PE32 of a `.rdata` of 0x1000 bytes, a file of 5,632 bytes that
/// allows 281 symbols, 276 beside its two section rows.
///
/// Its export table counts `exports` addresses from 0x100, each in `.text`;
/// when `delay` is not zero, its delay-load table imports `delay` ordinals
/// of `D.dll` from 0x800.
pub(super) fn exports_then_delay(exports: usize, delay: usize) -> Vec<u8> {
    let mut rdata = vec![0u8; 0x1000];
    put32(&mut rdata, 20, u32::try_from(exports).expect("fits"));
    put32(&mut rdata, 28, RDATA + 0x100);
    for k in 0..exports {
        put32(&mut rdata, 0x100 + 4 * k, 0x1000);
    }
    let mut dirs = vec![(EXPORT_DIR, RDATA, 40)];
    if delay > 0 {
        put32(&mut rdata, 0x40, 1);
        put32(&mut rdata, 0x44, RDATA + 0x80);
        put32(&mut rdata, 0x4c, RDATA + 0x800);
        put32(&mut rdata, 0x50, RDATA + 0x800);
        rdata[0x80..0x86].copy_from_slice(b"D.dll\0");
        for k in 0..delay {
            put32(&mut rdata, 0x800 + 4 * k, 0x8000_0001);
        }
        dirs.push((DELAY_DIR, RDATA + 0x40, 64));
    }
    let b = pe32(&with_rdata(rdata), &dirs);
    assert_eq!(b.len(), 5_632);
    b
}

/// An export directory stating 65,536 functions whose address table maps
/// four words before the end of the file loads within the heap bar, those
/// four read as exports.
///
/// The loader marked which functions a name reaches in a list of the count
/// the directory states, 65,536 bytes for a file of 5,632.
#[test]
fn an_export_count_past_the_file_marks_only_the_words_it_holds() {
    let _serial = serial();
    let mut rdata = vec![0u8; 0x1000];
    put32(&mut rdata, 20, 0x1_0000);
    put32(&mut rdata, 28, RDATA + 0xff0);
    for k in 0..4 {
        put32(&mut rdata, 0xff0 + 4 * k, 0x1000);
    }
    let b = pe32(&with_rdata(rdata), &[(EXPORT_DIR, RDATA, 40)]);
    assert_eq!(b.len(), 5_632);
    let p = within_the_heap_bar(b);
    assert_eq!(of_kind(&p, SymbolKind::Export).len(), 4);
}

/// The 200 delay-load imports read leave the export table 76 of the 276
/// symbols its file allows, and its 200 exports are refused as starved.
///
/// The exports were read first and the delay-load table, refused, was
/// called implausible.
#[test]
fn delay_imports_read_leave_the_export_table_what_is_left() {
    let _serial = serial();
    let p = load(exports_then_delay(200, 200));
    assert_eq!(p.headers.delay_imports.len(), 200);
    assert_eq!(of_kind(&p, SymbolKind::Export), []);
    assert_eq!(
        p.headers.implausible_exports,
        Some(ExportsUnread::Starved {
            wanted: 200,
            left: 76
        })
    );
    let note = format!(
        "export table not read: its 200 symbols pass the 76 the import and delay-load tables left of the {SHARED}"
    );
    assert!(p.summary().contains(&note), "{}", p.summary());
}

/// A DLL's exports are read before its delay-load imports: its 200 exports
/// leave the delay-load table 76 of the 276 symbols its file allows, and
/// its 200 entries are refused as starved.
///
/// The exports were read last for a DLL too, though every module importing
/// from it reads them, and the delay-load imports took the allowance.
#[test]
fn a_dlls_exports_are_read_before_its_delay_load_imports() {
    let _serial = serial();
    let mut b = exports_then_delay(200, 200);
    put16(&mut b, PE_AT + 22, 0x2102);
    let p = load(b);
    assert_eq!(of_kind(&p, SymbolKind::Export).len(), 200);
    assert!(p.headers.delay_imports.is_empty());
    let note = format!(
        "delay-load table not read: its 77+ descriptors and entries pass the 76 the import table left of the {SHARED}"
    );
    assert!(p.headers.lenient.contains(&note), "{:?}", p.headers.lenient);
}

/// An export table of as many symbols as its file allows, 276, is read, and
/// one of 277 is refused and says why.
#[test]
fn an_export_table_one_past_what_is_left_is_refused() {
    let _serial = serial();
    let p = load(exports_then_delay(276, 0));
    assert_eq!(p.headers.implausible_exports, None);
    assert_eq!(of_kind(&p, SymbolKind::Export).len(), 276);
    let p = load(exports_then_delay(277, 0));
    assert_eq!(
        p.headers.implausible_exports,
        Some(ExportsUnread::Symbols {
            wanted: 277,
            left: 276
        })
    );
    assert_eq!(of_kind(&p, SymbolKind::Export), []);
    let summary = p.summary();
    let note =
        format!("export table implausible (277 symbols, past the 276 left of {SHARED}): not read");
    assert!(summary.contains(&note), "{summary}");
}

/// Returns a PE32 of 262,144 bytes, then `dirs`, whose entangled export
/// entry's directory states 262,144 functions and names.
///
/// One section maps the whole file from offset 0, so the entry lies in its
/// bytes; the directory is at 0x1800 and its three tables at 0x2000.
pub(super) fn entangled_exports(dirs: &[(usize, u32, u32)]) -> Vec<u8> {
    let len = 0x4_0000;
    let mut data = vec![0u8; len - 0x400];
    let count = u32::try_from(len).expect("fits");
    put32(&mut data, 0x400 + 20, count);
    put32(&mut data, 0x400 + 24, count);
    for field in [28, 32, 36] {
        put32(&mut data, 0x400 + field, 0x2000);
    }
    let mut b = pe32(
        &[Sec::sound(".text", 0x1000, data, CODE)],
        &[&[(EXPORT_DIR, 0x1800, 40)], dirs].concat(),
    );
    let row = PE_AT + 24 + 224;
    put32(&mut b, row + 8, count);
    put32(&mut b, row + 16, count);
    put32(&mut b, row + 20, 0);
    b
}

/// An entangled export entry whose directory states 262,144 functions and
/// names, in a PE32 of 262,144 bytes, is hidden from the parser and the load
/// stays within the heap bar.
///
/// One section maps the whole file from offset 0, so the entry lies in its
/// bytes and the file is short enough to be left for the parser, which
/// reserved its tables at the stated counts, 14 bytes per file byte, and an
/// `Export` per name pointer it read; the tables lived on through the load.
#[test]
fn an_entangled_export_table_stating_a_count_per_file_byte_loads_within_the_heap_bar() {
    let _serial = serial();
    let b = entangled_exports(&[]);
    assert_eq!(b.len(), 0x4_0000);
    let p = within_the_heap_bar(b);
    assert_eq!(
        p.headers.implausible_exports,
        Some(ExportsUnread::Ordinals(0x4_0000))
    );
    assert!(
        p.headers.lenient.iter().any(|w| w == HIDDEN),
        "{:?}",
        p.headers.lenient
    );
}

/// A program of 13,000 imports by name, in a 264,192-byte PE32, keeps less
/// than three heap bytes per file byte once loaded.
///
/// The loader reserved an origin of 24 bytes for every import, named by the
/// file or not, and kept the reservation for the program's life: 962,651
/// bytes held, 3.6 per file byte.
#[test]
fn imports_by_name_keep_no_origin_each() {
    let _serial = serial();
    let b = one_descriptor(b"X.dll\0", Some(b"Func\0"), 13_000, 0x4_0200);
    assert_eq!(b.len(), 264_192);
    let (p, held) = super::kept(|| load(b));
    assert_eq!(of_kind(&p, SymbolKind::Import).len(), 13_000);
    assert!(held < 3 * 264_192, "the program kept {held} bytes");
}
