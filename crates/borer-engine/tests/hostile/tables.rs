//! PE import and delay-load tables load in bounded time and memory.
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
    CODE, DATA, IMAGE_BASE, IMPORT_DIR, Sec, descriptor, load, measured, pe, put32, put64, serial,
    text,
};

/// Where the data of [`behind_empty_rows`] maps.
const AT: u32 = 0x2000;

/// Where `.rdata` maps in the images built beside a `.text`.
const RDATA: u32 = 0x2000;

/// Where `.big` maps, after the short `.rdata`.
const BIG: u32 = 0x3000;

/// The delay-load directory's slot.
const DELAY_DIR: usize = 13;

/// Descriptors in the tables of empty ones.
const DESCRIPTORS: usize = 200_000;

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
