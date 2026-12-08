//! What the PE tables, sections and TLS callbacks share of a load's heap.

use borer_engine::headers::ExportsUnread;
use borer_engine::program::SymbolKind;

use super::tables::{RDATA, exports_then_delay, of_kind, shared, within_the_heap_bar};
use super::{DATA, IMPORT_DIR, PE_AT, Sec, descriptor, load, pe32, put16, put32, serial};

/// The delay-load directory's slot.
const DELAY_DIR: usize = 13;

/// Returns a PE32 of 663,040 bytes whose import table holds 32,769
/// descriptors of no entries and whose 32 delay-load descriptors share one
/// table of 1,024 entries naming one name of 250 characters.
fn descriptors_then_delay() -> Vec<u8> {
    const DESCRIPTORS: usize = 32_769;
    let mut rdata = vec![0u8; 0xA_1A00];
    let zero = 655_400;
    let name = zero + 8;
    let delay = name + 16;
    let thunks = delay + 33 * 32;
    let hint = thunks + 1_025 * 4;
    let rva = |at: usize| RDATA + u32::try_from(at).expect("fits");
    for k in 0..DESCRIPTORS {
        descriptor(&mut rdata, k * 20, rva(zero), rva(name), rva(zero));
    }
    rdata[name..name + 6].copy_from_slice(b"X.dll\0");
    for k in 0..32 {
        let at = delay + k * 32;
        put32(&mut rdata, at, 1);
        put32(&mut rdata, at + 4, rva(name));
        put32(&mut rdata, at + 12, rva(thunks));
        put32(&mut rdata, at + 16, rva(thunks));
    }
    for k in 0..1_024 {
        put32(&mut rdata, thunks + 4 * k, rva(hint));
    }
    rdata[hint + 2..hint + 252].fill(b'B');
    let secs = [Sec::sound(".rdata", RDATA, rdata, DATA)];
    let dirs = [
        (
            IMPORT_DIR,
            RDATA,
            u32::try_from((DESCRIPTORS + 1) * 20).expect("fits"),
        ),
        (DELAY_DIR, rva(delay), 33 * 32),
    ];
    pe32(&secs, &dirs)
}

/// An import table of 32,769 descriptors of no entries leaves the delay-load
/// table 381 symbols, and its 32,800 descriptors and entries are refused as
/// starved, within the heap bar.
///
/// A descriptor spent the walk's limit but not the allowance, and each kept
/// 16 bytes for its module, grown by doubling, and 16 more while the modules
/// were listed: the delay-load table was read whole, 5,578,567 bytes held.
#[test]
fn import_descriptors_spend_the_allowance() {
    let _serial = serial();
    let b = descriptors_then_delay();
    assert_eq!(b.len(), 663_040);
    let p = within_the_heap_bar(b);
    assert!(p.headers.delay_imports.is_empty());
    let note = format!(
        "delay-load table not read: its 382+ descriptors and entries pass the 381 the tables read before it left of the {}",
        shared(33_152, 2)
    );
    assert!(p.headers.lenient.contains(&note), "{:?}", p.headers.lenient);
}

/// Returns a PE32 of 1,296,896 bytes and 32,256 section rows.
///
/// The first row is `.rdata`, whose 64 import descriptors share one table
/// of 1,012 entries naming one name of 250 characters; the others have no
/// bytes and no name, `vsize` bytes of memory each, at distinct addresses.
fn rows_then_imports(vsize: u32) -> Vec<u8> {
    let mut rdata = vec![0u8; 0x1800];
    let (name, thunks, hint) = (0x514, 0x51c, 0x14f0);
    for k in 0..64 {
        descriptor(
            &mut rdata,
            k * 20,
            RDATA + thunks,
            RDATA + name,
            RDATA + thunks,
        );
    }
    rdata[name as usize..name as usize + 6].copy_from_slice(b"X.dll\0");
    for k in 0..1_012 {
        put32(&mut rdata, thunks as usize + 4 * k, RDATA + hint);
    }
    rdata[hint as usize + 2..hint as usize + 252].fill(b'B');
    let mut secs = vec![Sec::sound(".rdata", RDATA, rdata, DATA)];
    for k in 1..32_256 {
        secs.push(Sec {
            name: "",
            rva: 0x1_0000 + k * 0x1000,
            data: Vec::new(),
            vsize,
            raw_size: Some(0),
            chars: DATA,
        });
    }
    pe32(&secs, &[(IMPORT_DIR, RDATA, 65 * 20)])
}

/// A PE32 of 32,256 section rows, one in five of its bytes held as rows,
/// refuses the import table its rows leave no symbols for, within the heap
/// bar, whether the rows span no address or one.
///
/// The allowance left the rows out, each 64 heap bytes in the parser's table
/// and 72 in borer's, grown by doubling, and the imports were read beside
/// them: 12,844,487 bytes held for a file of 1,296,896.
#[test]
fn section_rows_spend_the_allowance() {
    let _serial = serial();
    for vsize in [0, 1] {
        let b = rows_then_imports(vsize);
        assert_eq!(b.len(), 1_296_896);
        let p = within_the_heap_bar(b);
        assert_eq!(p.sections.len(), 32_256);
        assert_eq!(p.headers.implausible_imports, Some(1));
        let note = format!(
            "import table implausible (1+ descriptors and entries, past the limit of 0, {}): not read",
            shared(64_844, 92_632)
        );
        assert!(p.summary().contains(&note), "{}", p.summary());
    }
}

/// A TLS callback is read though the export table spent the whole
/// allowance, and the exports read the delay-load table left are refused as
/// starved and say why.
///
/// The 281 exports the file allowed spent the allowance and the callback
/// was not read; 276 now spend it, beside the two section rows. The
/// exports were read before the delay-load table, which was called
/// implausible.
#[test]
fn tables_that_spend_the_allowance_leave_the_tls_callbacks_and_say_why() {
    let _serial = serial();
    for (exports, read) in [(281, 0), (276, 276)] {
        let mut b = exports_then_delay(exports, 0);
        let (rdata, opt) = (0x600, PE_AT + 24);
        put32(&mut b, opt + 96 + 9 * 8, RDATA + 0xc00);
        put32(&mut b, opt + 96 + 9 * 8 + 4, 24);
        put32(&mut b, rdata + 0xc00 + 12, 0x40_0000 + RDATA + 0xc40);
        put32(&mut b, rdata + 0xc40, 0x40_1000);
        let p = load(b);
        assert_eq!(of_kind(&p, SymbolKind::Export).len(), read);
        assert_eq!(p.headers.tls_callbacks, [0x40_1000]);
    }
    let p = load(exports_then_delay(276, 2));
    assert_eq!(p.headers.delay_imports.len(), 2);
    assert_eq!(
        p.headers.implausible_exports,
        Some(ExportsUnread::Starved {
            wanted: 276,
            left: 274
        })
    );
}

/// A PE32 of 2^14 + 1 section rows, each spanning one address and the last
/// spanning them all, loads within the heap bar.
///
/// The section index grew its spans and rows by doubling and the allowance
/// charged a row 256 bytes, a probe's number: 6,324,607 bytes held for a
/// file of 655,872, 4,883,399 once each is reserved and charged as it is.
#[test]
fn rows_past_a_power_of_two_stay_within_the_heap_bar() {
    let _serial = serial();
    let mut secs: Vec<Sec> = (0..16_384)
        .map(|k| Sec {
            name: ".r",
            rva: 0x1000 * (k + 1),
            data: Vec::new(),
            vsize: 1,
            raw_size: Some(0),
            chars: DATA,
        })
        .collect();
    secs.push(Sec {
        name: ".all",
        rva: 0x800,
        data: Vec::new(),
        vsize: 0x0400_1000,
        raw_size: Some(0),
        chars: DATA,
    });
    let b = pe32(&secs, &[]);
    assert_eq!(b.len(), 655_872);
    let p = within_the_heap_bar(b);
    assert_eq!(p.sections.len(), 16_385);
}

/// A delay-load table of 65,537 entries beside one import, in a 2 MiB
/// PE32, is refused for passing the most a table may name, not as starved.
///
/// Any table refused at less than the whole allowance was called starved,
/// and its note named the 65,536 the import table left.
#[test]
fn a_delay_table_past_the_most_a_table_names_is_not_starved() {
    let _serial = serial();
    let mut rdata = vec![0u8; 0x20_0000];
    descriptor(&mut rdata, 0, RDATA + 0x100, RDATA + 0x80, RDATA + 0x100);
    rdata[0x80..0x86].copy_from_slice(b"X.dll\0");
    put32(&mut rdata, 0x100, 0x8000_0001);
    put32(&mut rdata, 0x40, 1);
    put32(&mut rdata, 0x44, RDATA + 0x80);
    put32(&mut rdata, 0x4c, RDATA + 0x1000);
    put32(&mut rdata, 0x50, RDATA + 0x1000);
    for k in 0..65_537 {
        put32(&mut rdata, 0x1000 + 4 * k, 0x8000_0001);
    }
    let secs = [Sec::sound(".rdata", RDATA, rdata, DATA)];
    let p = load(pe32(
        &secs,
        &[(IMPORT_DIR, RDATA, 40), (DELAY_DIR, RDATA + 0x40, 64)],
    ));
    assert_eq!(of_kind(&p, SymbolKind::Import).len(), 1);
    let note = "delay-load table implausible (65537+ descriptors and entries, past the limit of 65536, the most a table may name): not read";
    assert!(
        p.headers.lenient.iter().any(|w| w == note),
        "{:?}",
        p.headers.lenient
    );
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
        "export table not read: its 200 symbols pass the 76 the tables read before it left of the {}",
        shared(281, 5)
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
        "delay-load table not read: its 77+ descriptors and entries pass the 76 the tables read before it left of the {}",
        shared(281, 5)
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
            allowance: 276
        })
    );
    assert_eq!(of_kind(&p, SymbolKind::Export), []);
    let summary = p.summary();
    let note = format!(
        "export table implausible (277 symbols, past the 276 of {}): not read",
        shared(281, 5)
    );
    assert!(summary.contains(&note), "{summary}");
}
