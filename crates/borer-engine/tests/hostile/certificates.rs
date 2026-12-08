//! Attribute certificate tables: read in borer, within the heap bar.

use super::tables::{with_rdata, within_the_heap_bar};
use super::{load, pe, serial};

/// The certificate directory's slot; its address is a file offset.
const CERTIFICATE_DIR: usize = 4;

/// Returns a PE32+ whose attribute certificate table, at the end of the
/// file, holds `records` copies of `record`.
fn certificates(record: [u8; 8], records: usize) -> Vec<u8> {
    let size = u32::try_from(records * 8).expect("fits");
    let mut b = pe(
        &with_rdata(vec![0u8; 0x200]),
        &[(CERTIFICATE_DIR, 0x800, size)],
    );
    assert_eq!(b.len(), 0x800);
    for _ in 0..records {
        b.extend_from_slice(&record);
    }
    b
}

/// A table of 131,073 empty certificate records loads within the heap bar,
/// the file read as signed with no signature.
///
/// The parser kept a 24-byte record of each, grown by doubling, for the life
/// of the parse: 6.3 MB for a file of about 1 MiB.
#[test]
fn a_certificate_table_of_empty_records_loads_within_the_heap_bar() {
    let _serial = serial();
    let p = within_the_heap_bar(certificates([8, 0, 0, 0, 0, 2, 2, 0], 131_073));
    assert_eq!(p.headers.signed, Some(true));
    assert_eq!(p.headers.signature, None);
}

/// A certificate record of revision 3, which the format does not define,
/// leaves the table read as holding nothing, as the parser read it, and
/// says so.
#[test]
fn a_certificate_record_of_an_unknown_revision_signs_nothing() {
    let _serial = serial();
    let p = load(certificates([8, 0, 0, 0, 0, 3, 2, 0], 2));
    assert_eq!(p.headers.signed, Some(false));
    assert_eq!(p.headers.signature, None);
    let note = "the attribute certificate table does not parse: the file is read as unsigned";
    assert!(
        p.headers.lenient.iter().any(|w| w == note),
        "{:?}",
        p.headers.lenient
    );
}
