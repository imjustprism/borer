//! Attribute certificate tables: read in borer as Windows reads them, within
//! the heap bar.

use borer_engine::headers::ExportsUnread;
use borer_engine::program::Program;

use super::tables::{entangled_exports, with_rdata, within_the_heap_bar};
use super::{load, pe, serial};

/// The certificate directory's slot; its address is a file offset.
const CERTIFICATE_DIR: usize = 4;

/// The summary's note on the signature [`signed_data`] holds.
const SIGNED: &str =
    "signed (signer not read); signed sha1 digest not compared; chain and signature not verified";

/// Returns a PE32+ whose attribute certificate table, at the end of the
/// file, is `table`, its directory stating `size` bytes.
fn certificates(table: &[u8], size: usize) -> Vec<u8> {
    let size = u32::try_from(size).expect("fits");
    let mut b = pe(
        &with_rdata(vec![0u8; 0x200]),
        &[(CERTIFICATE_DIR, 0x800, size)],
    );
    assert_eq!(b.len(), 0x800);
    b.extend_from_slice(table);
    b
}

/// Returns one certificate record: its header, of revision `revision` and
/// type `kind`, then `body`, padded to eight bytes.
fn record(revision: u16, kind: u16, body: &[u8]) -> Vec<u8> {
    let len = u32::try_from(8 + body.len()).expect("fits");
    let mut out = [
        &len.to_le_bytes()[..],
        &revision.to_le_bytes(),
        &kind.to_le_bytes(),
        body,
    ]
    .concat();
    out.resize(out.len().next_multiple_of(8), 0);
    out
}

/// Returns a DER element of `tag` holding `body`, shorter than 128 bytes.
fn der(tag: u8, body: &[u8]) -> Vec<u8> {
    [
        &[tag, u8::try_from(body.len()).expect("a short element")][..],
        body,
    ]
    .concat()
}

/// Returns the least Authenticode `SignedData` borer reads a signature
/// from: a SHA-1 digest of twenty 0x11 bytes, no certificates, no signer.
fn signed_data() -> Vec<u8> {
    let sha1 = der(0x30, &der(0x06, &[0x2b, 0x0e, 0x03, 0x02, 0x1a]));
    let digest = der(0x30, &[sha1, der(0x04, &[0x11; 20])].concat());
    let indirect = der(0x30, &[der(0x30, &[]), digest].concat());
    let content = der(
        0x30,
        &[der(0x06, &[0x2b, 0x06]), der(0xa0, &indirect)].concat(),
    );
    let signed = der(0x30, &[der(0x02, &[1]), der(0x31, &[]), content].concat());
    let oid = [0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x07, 0x02];
    der(0x30, &[der(0x06, &oid), der(0xa0, &signed)].concat())
}

/// Returns whether `p` is signed and its summary's signature note, or the
/// warning on its table.
fn verdict(p: &Program) -> (Option<bool>, String) {
    let summary = p.summary();
    let note = [SIGNED, "unsigned", "signed"]
        .into_iter()
        .find(|n| summary.contains(n))
        .unwrap_or_default();
    let warning = p
        .headers
        .lenient
        .iter()
        .find(|w| w.starts_with("the attribute certificate table"));
    (
        p.headers.signed,
        warning.map_or(note, String::as_str).to_owned(),
    )
}

/// A file whose first record is a PKCS#7 signature reads as signed by it
/// whatever records follow, as `WinVerifyTrust` judged a signed
/// `git.exe` with each of these tails valid.
///
/// The table was read whole and one record of an undefined revision or
/// type, or eight zero bytes, dropped it: the file read as unsigned.
#[test]
fn records_after_a_signature_leave_the_file_signed() {
    let _serial = serial();
    let first = record(0x200, 2, &signed_data());
    for tail in [
        vec![],
        vec![0u8; 8],
        record(0x300, 2, &[]),
        record(0x200, 0, &[]),
        record(0x200, 2, &[]),
    ] {
        let table = [first.clone(), tail].concat();
        let p = load(certificates(&table, table.len()));
        assert_eq!(verdict(&p), (Some(true), SIGNED.to_owned()));
    }
    let revision1 = record(0x100, 2, &signed_data());
    let p = load(certificates(&revision1, revision1.len()));
    assert_eq!(verdict(&p), (Some(true), SIGNED.to_owned()));
}

/// A first record of another type, or one the table's size cuts, leaves the
/// file unsigned and says why.
///
/// `WinVerifyTrust` refused each; a junk signature record first leaves the
/// file signed with no signature read.
///
/// The table's other records were read for the signature, so a file whose
/// signature sat behind an X.509 record or a junk one read as signed by its
/// signer, and a size short of the first record was read past.
#[test]
fn only_the_first_record_signs_a_file() {
    let _serial = serial();
    let sig = record(0x200, 2, &signed_data());
    let other = |kind| {
        format!(
            "the attribute certificate table's first record is of type {kind}, not PKCS#7 signed data: the file is read as unsigned"
        )
    };
    let past = "the attribute certificate table's first record runs past the table or the file: the file is read as unsigned";
    for (table, size, want) in [
        (
            record(0x200, 1, &signed_data()),
            None,
            (Some(false), other(1)),
        ),
        (
            record(0x200, 4, &signed_data()),
            None,
            (Some(false), other(4)),
        ),
        (
            [record(0x200, 1, &[0; 8]), sig.clone()].concat(),
            None,
            (Some(false), other(1)),
        ),
        (
            [record(0x200, 2, &[0; 8]), sig.clone()].concat(),
            None,
            (Some(true), "signed".to_owned()),
        ),
        (sig.clone(), Some(8), (Some(false), past.to_owned())),
        (
            sig.clone(),
            Some((sig.len() / 2) & !7),
            (Some(false), past.to_owned()),
        ),
    ] {
        let p = load(certificates(&table, size.unwrap_or(table.len())));
        assert_eq!(verdict(&p), want);
    }
}

/// A first record shorter than its own header says so, and a directory
/// entry of no size states no table: the file is plainly unsigned.
///
/// The short record was said to run past the table, and the entry of no
/// size warned that its first record did.
#[test]
fn a_short_record_and_an_empty_entry_say_what_they_are() {
    let _serial = serial();
    let short = "the attribute certificate table's first record is shorter than its own header: the file is read as unsigned";
    let p = load(certificates(&[4, 0, 0, 0, 0, 2, 2, 0], 8));
    assert_eq!(verdict(&p), (Some(false), short.to_owned()));
    let p = load(certificates(&[], 0));
    assert_eq!(verdict(&p), (Some(false), "unsigned".to_owned()));
}

/// A table of 131,073 empty signature records loads within the heap bar,
/// the file read as signed with no signature.
///
/// The parser kept a 24-byte record of each in a list grown by doubling,
/// for the life of the parse: 3.1 MB at last, and both blocks of the last
/// grow, 9.4 MB for a file of about 1 MiB, where the allocator moves it as
/// the system heap moves a block this large; one that grew it in place would
/// hold 6.3 MB and pass at the base too.
#[test]
fn a_certificate_table_of_empty_records_loads_within_the_heap_bar() {
    let _serial = serial();
    let table = [8, 0, 0, 0, 0, 2, 2, 0].repeat(131_073);
    let p = within_the_heap_bar(certificates(&table, table.len()));
    assert_eq!(verdict(&p), (Some(true), "signed".to_owned()));
}

/// An entangled export table and a certificate table load within the heap
/// bar together, signed, the exports refused.
///
/// The PE32 is 393,216 bytes; its export directory states 262,144 functions
/// and names and its certificate table holds 16,384 empty records.
///
/// The parser reserved the export tables at the counts the directory
/// states and kept a record of each certificate, both held at once.
#[test]
fn certificates_beside_an_entangled_export_table_stay_within_the_heap_bar() {
    let _serial = serial();
    let mut b = entangled_exports(&[(CERTIFICATE_DIR, 0x4_0000, 16_384 * 8)]);
    b.extend_from_slice(&[8, 0, 0, 0, 0, 2, 2, 0].repeat(16_384));
    assert_eq!(b.len(), 393_216);
    let p = within_the_heap_bar(b);
    assert_eq!(p.headers.signed, Some(true));
    assert_eq!(
        p.headers.implausible_exports,
        Some(ExportsUnread::Ordinals(0x4_0000))
    );
}
