//! Files whose magic names a COFF object or a TE image load within the heap
//! bar: borer reads nothing from either, so the parser never sees them.

use borer_engine::program::BinaryFormat;

use super::tables::within_the_heap_bar;
use super::{put16, put32, serial};

/// A COFF object of 200 section rows, each named `/4`, whose string table
/// holds 50,000 bytes with no NUL, loads as raw bytes within the heap bar.
///
/// The parser copied the string table's rest into each row's name, 50,000
/// bytes 200 times: 10 MB for a file of 58,024.
#[test]
fn a_coff_object_of_long_row_names_loads_within_the_heap_bar() {
    let _serial = serial();
    let rows = 200;
    let table = 20 + rows * 40;
    let mut b = vec![0u8; table + 4];
    put16(&mut b, 0, 0x014c);
    put16(&mut b, 2, u16::try_from(rows).expect("fits"));
    put32(&mut b, 8, u32::try_from(table).expect("fits"));
    for k in 0..rows {
        b[20 + k * 40..20 + k * 40 + 2].copy_from_slice(b"/4");
    }
    b.resize(b.len() + 50_000, b'A');
    assert_eq!(b.len(), 58_024);
    let p = within_the_heap_bar(b);
    assert_eq!(p.format, BinaryFormat::Raw);
}

/// A TE image of 255 section rows, each named `/10240`, the file offset of
/// 100,000 bytes with no NUL, loads as raw bytes within the heap bar.
///
/// The parser copied the file's rest into each row's name: 25.5 MB for a
/// file of 110,240.
#[test]
fn a_te_image_of_long_row_names_loads_within_the_heap_bar() {
    let _serial = serial();
    let mut b = vec![0u8; 40 + 255 * 40];
    b[..2].copy_from_slice(b"VZ");
    put16(&mut b, 2, 0x014c);
    b[4] = 255;
    put16(&mut b, 6, 40);
    for k in 0..255 {
        b[40 + k * 40..40 + k * 40 + 6].copy_from_slice(b"/10240");
    }
    b.resize(b.len() + 100_000, b'A');
    assert_eq!(b.len(), 110_240);
    let p = within_the_heap_bar(b);
    assert_eq!(p.format, BinaryFormat::Raw);
}
