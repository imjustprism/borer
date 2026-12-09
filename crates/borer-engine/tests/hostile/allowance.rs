//! What the PE tables, sections and TLS callbacks share of a load's heap.

use borer_engine::headers::ExportsUnread;
use borer_engine::program::SymbolKind;

use super::tables::{
    RDATA, entangled_tls, exports_then_delay, of_kind, shared, within_the_heap_bar,
};
use super::{DATA, IMPORT_DIR, PE_AT, Sec, descriptor, load, pe, pe32, put16, put32, serial};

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

/// A PE32 of 32,256 section rows, 99.5% of its bytes rows, reads the
/// 21,738 rows its file holds, within the heap bar.
///
/// It refuses the import table the rows leave two symbols for, whether the
/// rows span no address or one.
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
        assert_eq!(p.sections.len(), 21_738);
        assert_eq!(p.headers.implausible_imports, Some(3));
        let note = format!(
            "import table implausible (3+ descriptors and entries, past the limit of 2, {}): not read",
            shared(64_844, 64_842)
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
/// spanning them all, loads within the heap bar, cut to the 10,993 rows its
/// file holds.
///
/// The section index grew its spans and rows by doubling and the allowance
/// charged a row 256 bytes, a probe's number: 6,324,607 bytes held for a
/// file of 655,872, 4,227,511 once each was reserved and charged as it is,
/// all 16,385 rows read.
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
    assert_eq!(p.sections.len(), 10_993);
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

/// An entangled TLS list of 32,769 callbacks left for the parser, in a file
/// whose debug directory maps nowhere, loads within the heap bar.
///
/// The failed strict parse makes the load check which tables fail it. That
/// check parsed the list again while the parser's list was still held: two
/// lists of 65,536 slots at once, past the bar.
#[test]
fn a_strict_check_beside_a_kept_tls_list_stays_within_the_heap_bar() {
    let _serial = serial();
    const CALLBACKS: usize = 32_769;
    let rdata = vec![0u8; 0x20 + (CALLBACKS + 1) * 4];
    let b = entangled_tls(rdata, CALLBACKS, &[(6, 0x9_0000, 28)]);
    assert_eq!(b.len(), 133_632);
    let p = within_the_heap_bar(b);
    assert_eq!(p.headers.tls_callbacks, vec![0x40_1000; CALLBACKS]);
}

/// A table only a section row past the rows read maps, as goblin maps
/// it, is named as lying past them; one an earlier row maps is not.
///
/// goblin maps an address through a row with file bytes, over a read size
/// rounded to the file alignment and a page. A row of file bytes over the
/// headers makes the readers copy the file, so 36,440 rows are read and
/// row 36,440 is the first past the cut. A debug directory at `0x6100`, which row 0 spans with no file
/// bytes and row 36,440 maps, is named; the parse found it nowhere, and the
/// strict parse's warning blamed the file for it alone. One at `0x4300`,
/// which row 1 maps, 512 file bytes from `0x100` read as 1 KiB though it
/// spans 16 bytes, is not: it was named for the span of row 36,440.
#[test]
fn a_table_past_the_rows_read_is_named() {
    let _serial = serial();
    let row = |k: usize| PE_AT + 24 + 224 + 40 * k;
    for (rva, early, named) in [
        (0x6100, (0, 0x6000, 0x1000, 0, 0), true),
        (0x4300, (1, 0x4000, 0x10, 0x200, 0x100), false),
    ] {
        let mut b = named_rows(false, false);
        let past = (36_440, rva & !0xFFF, 0x1000, 0x200, 0x200);
        for (k, va, vsize, raw, off) in [early, past] {
            for (f, v) in [(8, vsize), (12, va), (16, raw), (20, off)] {
                put32(&mut b, row(k) + f, v);
            }
        }
        put32(&mut b, PE_AT + 24 + 96 + 6 * 8, rva);
        put32(&mut b, PE_AT + 24 + 100 + 6 * 8, 28);
        let p = within_the_heap_bar(b);
        let note = format!(
            "the debug directory at rva {rva:#x} lies in section row 36440, past the 36440 rows read: it is not read"
        );
        assert_eq!(
            p.headers.lenient.contains(&note),
            named,
            "{:?}",
            p.headers.lenient
        );
    }
}

/// An x64 exception entry read through a section over the headers, at
/// the section count the parse read cut, reads the count the file states.
///
/// Of 65,535 rows, row 0 maps the headers' first 512 bytes at `0x1000`, and
/// the exception directory's one entry sits at the file header's machine
/// word: it begins at `0x8664` and the file's count `0xFFFF`, and ends at
/// the time stamp, `0xFFFF_FFFF`. It began at the cut count, `0xABAD`, as
/// the readers took the patched file.
#[test]
fn a_reader_over_the_cut_row_count_reads_the_files_count() {
    let _serial = serial();
    let secs: Vec<Sec> = (0..65_535)
        .map(|k| Sec {
            name: ".d",
            rva: 0x1000 + 0x2000 * k,
            data: Vec::new(),
            vsize: 0x1000,
            raw_size: Some(0),
            chars: DATA,
        })
        .collect();
    let entry = 0x1000 + u32::try_from(PE_AT + 4).expect("fits");
    let mut b = pe(&secs, &[(3, entry, 12)]);
    let row = PE_AT + 24 + 240;
    put32(&mut b, row + 16, 0x200);
    put32(&mut b, row + 20, 0);
    put32(&mut b, PE_AT + 8, 0xFFFF_FFFF);
    let p = within_the_heap_bar(b);
    assert_eq!(
        p.function_ranges,
        [(0x1_4000_0000 + 0xFFFF_8664, 0x1_4000_0000 + 0xFFFF_FFFF)]
    );
}

/// Returns a PE32 of 2,622,213 bytes and 65,535 section rows each named
/// `/4`, mapping 4 KiB of no file bytes, and a string table naming them 256
/// `A`s.
///
/// Nested, row `k` maps `0x10 * (131,070 - 2k)` bytes from `0x1000 +
/// 0x10 * k`, so every row is open in the section index at once; else row
/// `k` maps 4 KiB at `0x1000 + 0x2000 * k`. With `copy`, row 0 maps the
/// headers' first 512 bytes and the export entry is set, so the entry is
/// hidden although a section holds it and the readers copy the file.
fn named_rows(nested: bool, copy: bool) -> Vec<u8> {
    const ROWS: u32 = 65_535;
    let secs: Vec<Sec> = (0..ROWS)
        .map(|k| Sec {
            name: "/4",
            rva: if nested {
                0x1000 + 0x10 * k
            } else {
                0x1000 + 0x2000 * k
            },
            data: Vec::new(),
            vsize: if nested {
                0x10 * (2 * ROWS - 2 * k)
            } else {
                0x1000
            },
            raw_size: Some(0),
            chars: DATA,
        })
        .collect();
    let mut b = pe32(&secs, &[]);
    if copy {
        let (opt, row) = (PE_AT + 24, PE_AT + 24 + 224);
        put32(&mut b, opt + 96, 0x1000);
        put32(&mut b, opt + 100, 40);
        put32(&mut b, row + 16, 0x200);
        put32(&mut b, row + 20, 0);
    }
    let at = u32::try_from(b.len()).expect("fits");
    put32(&mut b, PE_AT + 12, at);
    b.extend(261u32.to_le_bytes());
    b.extend([b'A'; 256]);
    b.push(0);
    b
}

/// A table of 65,535 named rows, apart, nested or beside a copy of the
/// file, loads within the heap bar, its first rows read and the cut named.
///
/// The rows' 40 bytes each cost the load 258 bytes of heap or more beside
/// their names, and none was refused: 23.6 MB held for the 2,622,213-byte
/// file apart, 25.8 MB nested. The 15,339,946 heap bytes the allowance
/// grants hold 43,954 rows at 349 bytes; beside a copy of the file, 36,440.
#[test]
fn rows_past_what_the_file_holds_are_cut_within_the_heap_bar() {
    let _serial = serial();
    for (nested, copy, read) in [
        (false, false, 43_954),
        (true, false, 43_954),
        (false, true, 36_440),
    ] {
        let b = named_rows(nested, copy);
        assert_eq!(b.len(), 2_622_213);
        let p = within_the_heap_bar(b);
        assert_eq!(p.sections.len(), read);
        let note = format!(
            "the header states 65535 section rows; the first {read} are read, the most a file of 2622213 bytes holds within the heap bar"
        );
        assert!(p.headers.lenient.contains(&note), "{:?}", p.headers.lenient);
    }
}
