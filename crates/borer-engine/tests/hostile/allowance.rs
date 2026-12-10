//! What the PE tables, sections and TLS callbacks share of a load's heap.

use borer_engine::headers::{ExportsUnread, TableAllowance};
use borer_engine::program::{Program, SymbolKind};

use super::tables::{
    RDATA, entangled_tls, exports_then_delay, of_kind, shared, within_the_heap_bar,
};
use super::{
    CODE, DATA, EXCEPTION_DIR, EXPORT_DIR, IMAGE_BASE, IMPORT_DIR, OPTIONAL, PE_AT, Sec,
    descriptor, load, pe, pe32, put16, put32, put64, serial, text,
};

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

/// Bytes of the exception directory of [`pdata_beside_tables`]: 262,145 x64
/// entries of 12 bytes, or 393,217 ARM64 entries of 8 bytes and 4 bytes past
/// the size the directory states.
const PDATA_LEN: usize = 3_145_740;

/// Where `.pdata` maps, after `.rdata`.
const PDATA_AT: u32 = 0x5000;

/// Returns a PE32+ of `.text`, `.rdata` and a `.pdata` of [`PDATA_LEN`]
/// bytes naming one function throughout.
///
/// `.rdata` holds 64 import and 64 delay-load descriptors sharing one table
/// of 1,012 entries naming one name of 250 characters, and the unwind info
/// `09 00 00 00` with a handler, which every x64 entry names; an ARM64
/// entry packs a function of 4 bytes. `hidden` adds an export entry hidden
/// from the parse over the headers a `.hdr` row maps, so that the readers
/// take a copy of the file.
fn pdata_beside_tables(arm64: bool, hidden: bool) -> Vec<u8> {
    let mut rdata = vec![0u8; 0x3000];
    let (name, thunks, hint, delay, unwind) = (0x514, 0x520, 0x2500, 0x2600, 0x2e40);
    let rva = |at: usize| RDATA + u32::try_from(at).expect("fits");
    for k in 0..64 {
        descriptor(&mut rdata, k * 20, rva(thunks), rva(name), rva(thunks));
        let at = delay + k * 32;
        put32(&mut rdata, at, 1);
        put32(&mut rdata, at + 4, rva(name));
        put32(&mut rdata, at + 12, rva(thunks));
        put32(&mut rdata, at + 16, rva(thunks));
    }
    rdata[name..name + 6].copy_from_slice(b"X.dll\0");
    for k in 0..1_012 {
        put64(&mut rdata, thunks + 8 * k, u64::from(rva(hint)));
    }
    rdata[hint + 2..hint + 252].fill(b'B');
    rdata[unwind] = 9;
    put32(&mut rdata, unwind + 4, 0x1000);
    let mut pdata = vec![0u8; PDATA_LEN];
    let (entry, stated) = if arm64 {
        (8, PDATA_LEN - 4)
    } else {
        (12, PDATA_LEN)
    };
    for at in (0..stated).step_by(entry) {
        put32(&mut pdata, at, 0x1000);
        put32(&mut pdata, at + 4, if arm64 { 5 } else { 0x1006 });
        if !arm64 {
            put32(&mut pdata, at + 8, rva(unwind));
        }
    }
    let mut secs = vec![
        Sec::sound(".text", 0x1000, text(), CODE),
        Sec::sound(".rdata", RDATA, rdata, DATA),
        Sec::sound(".pdata", PDATA_AT, pdata, DATA),
    ];
    let mut dirs = vec![
        (IMPORT_DIR, RDATA, 65 * 20),
        (DELAY_DIR, rva(delay), 65 * 32),
        (
            EXCEPTION_DIR,
            PDATA_AT,
            u32::try_from(stated).expect("fits"),
        ),
    ];
    if hidden {
        secs.push(Sec::sound(".hdr", 0x40_0000, vec![0u8; 0x200], DATA));
        dirs.push((EXPORT_DIR, u32::from_le_bytes(*b"K.dl"), u32::from(b'l')));
    }
    let mut b = pe(&secs, &dirs);
    if hidden {
        put32(&mut b, PE_AT + 24 + OPTIONAL + 3 * 40 + 20, 0);
    }
    if arm64 {
        put16(&mut b, PE_AT + 4, 0xaa64);
    }
    b
}

/// Loads [`pdata_beside_tables`] within the heap bar and checks what its
/// tables read.
///
/// # Arguments
///
/// * `arm64`, `hidden` - As [`pdata_beside_tables`] takes them.
/// * `end` - The end of the one function, relative to the image base.
/// * `handlers` - The handlers the exception table registers.
/// * `allowance` - What the tables were allowed.
/// * `imports` - The imports read: 64,768, or none once the allowance
///   left refuses the import table.
///
/// # Returns
///
/// The program loaded.
fn pdata_within_the_bar(
    arm64: bool,
    hidden: bool,
    end: u64,
    handlers: usize,
    allowance: TableAllowance,
    imports: usize,
) -> Program {
    let p = within_the_heap_bar(pdata_beside_tables(arm64, hidden));
    assert_eq!(p.function_ranges, [(IMAGE_BASE + 0x1000, IMAGE_BASE + end)]);
    assert_eq!(p.headers.exception_handlers.len(), handlers);
    assert_eq!(p.headers.table_allowance, allowance);
    assert_eq!(of_kind(&p, SymbolKind::Import).len(), imports);
    assert!(p.headers.delay_imports.is_empty());
    p
}

/// An x64 exception table of 262,145 entries beside full import tables
/// loads within the heap bar.
///
/// Every entry names one function and its handler. The table's heap is
/// charged to the allowance the tables share, which starves the delay-load
/// table. The reader grew the functions and handlers by doubling and the
/// load copied the functions into the function ranges, outside the
/// allowance: 42,213,517 bytes held for a file of 3,160,064.
#[test]
fn an_x64_exception_table_is_charged_to_the_tables_allowance() {
    let _serial = serial();
    pdata_within_the_bar(
        false,
        false,
        0x1006,
        262_145,
        TableAllowance {
            file: 158_003,
            rows: 8,
            copy: 0,
            exceptions: 89_623,
        },
        64_768,
    );
}

/// The same table beside the copy of the file the readers take loads
/// within the heap bar.
///
/// A hidden export entry makes the readers take the copy. The copy and the
/// table are both charged, which leaves too little for the import table,
/// named as starved by the three shares the allowance lost. The copy was
/// charged but the table was not: 45,375,527 bytes held for a file of
/// 3,160,576; charged, the import table was called implausible.
#[test]
fn an_x64_exception_table_beside_the_copy_of_the_file_is_charged() {
    let _serial = serial();
    let p = pdata_within_the_bar(
        false,
        true,
        0x1006,
        262_145,
        TableAllowance {
            file: 158_028,
            rows: 11,
            copy: 27_013,
            exceptions: 89_623,
        },
        0,
    );
    assert_eq!(p.headers.implausible_imports, Some(41_382));
    let note = "import table not read: its 41382+ descriptors and entries pass the 41381 the tables read before it left of the one symbol per 20 file bytes (158028), less 11 for the section rows and 27013 for the copy of the file the tables are read from and 89623 for the exception table, shared by the import, delay-load and export tables";
    let summary = p.summary();
    assert!(summary.contains(note), "{summary}");
}

/// An ARM64 exception table of 393,217 packed entries beside full import
/// tables loads within the heap bar.
///
/// Every entry names one function. The table's heap is charged to the
/// allowance. The reader grew the functions by doubling and the load copied
/// them, outside the allowance: 29,630,549 bytes held for a file of
/// 3,160,064.
#[test]
fn an_arm64_exception_table_is_charged_to_the_tables_allowance() {
    let _serial = serial();
    pdata_within_the_bar(
        true,
        false,
        0x1004,
        0,
        TableAllowance {
            file: 158_003,
            rows: 8,
            copy: 0,
            exceptions: 53_774,
        },
        64_768,
    );
}

/// Returns a PE32+ of `.text`, a `.pdata` of `entries` x64 entries and
/// `rows` section rows each named `/4`, beside the copy of the file.
///
/// The rows map no file bytes, nested so that every row is open in the
/// section index at once, and a string table names them 256 `A`s.
///
/// Entry `k` names the function at `0x1000 + 2k`, one byte long, whose
/// unwind info `09 00 00 00` registers a handler. A hidden export entry
/// over the headers a `.hdr` row maps makes the readers take the copy.
fn pdata_beside_rows(rows: u32, entries: usize) -> Vec<u8> {
    let mut pdata = vec![0u8; entries * 12 + 8];
    let unwind = PDATA_AT + u32::try_from(entries * 12).expect("fits");
    for k in 0..entries {
        let begin = 0x1000 + 2 * u32::try_from(k).expect("fits");
        put32(&mut pdata, k * 12, begin);
        put32(&mut pdata, k * 12 + 4, begin + 1);
        put32(&mut pdata, k * 12 + 8, unwind);
    }
    pdata[entries * 12] = 9;
    put32(&mut pdata, entries * 12 + 4, 0x1000);
    let stated = u32::try_from(entries * 12).expect("fits");
    let mut secs = vec![
        Sec::sound(".text", 0x1000, text(), CODE),
        Sec::sound(".pdata", PDATA_AT, pdata, DATA),
        Sec::sound(".hdr", 0x40_0000, vec![0u8; 0x200], DATA),
    ];
    let start = 0x0100_0000;
    secs.extend((0..rows).map(|k| Sec {
        name: "/4",
        rva: start + 0x10 * k,
        data: Vec::new(),
        vsize: 0x10 * (2 * rows - 2 * k),
        raw_size: Some(0),
        chars: DATA,
    }));
    let dirs = [
        (EXCEPTION_DIR, PDATA_AT, stated),
        (EXPORT_DIR, u32::from_le_bytes(*b"K.dl"), u32::from(b'l')),
    ];
    let mut b = pe(&secs, &dirs);
    put32(&mut b, PE_AT + 24 + OPTIONAL + 2 * 40 + 20, 0);
    let at = u32::try_from(b.len()).expect("fits");
    put32(&mut b, PE_AT + 12, at);
    b.extend(261u32.to_le_bytes());
    b.extend([b'A'; 256]);
    b.push(0);
    b
}

/// An x64 exception table of 200,000 entries beside 40,003 nested named
/// section rows and the copy of the file loads within the heap bar, its
/// first entries read and the cut named.
///
/// The rows and the copy spend most of the allowance the file grants, and
/// the table's entries were kept whole past the rest: 32,352,617 bytes held
/// for the 4,002,053-byte file, 8.08 per file byte.
#[test]
fn exception_entries_past_what_the_rows_leave_are_cut_within_the_heap_bar() {
    let _serial = serial();
    let b = pdata_beside_rows(40_000, 200_000);
    assert_eq!(b.len(), 4_002_053);
    let p = within_the_heap_bar(b);
    assert_eq!(p.sections.len(), 40_003);
    assert_eq!(p.function_ranges.len(), 136_223);
    assert_eq!(p.headers.exception_handlers.len(), 136_223);
    assert_eq!(p.headers.table_allowance.exceptions, 46_572);
    let note = "exception table: the first 136223 of 200000 entries are read, as many as fit at 16 heap bytes (40 with a handler) in 117 per symbol of 200102 for the file less 119325 for the section rows and 34205 for the copy of it";
    assert!(
        p.headers.lenient.iter().any(|w| w == note),
        "{:?}",
        p.headers.lenient
    );
}

/// An x64 exception table of one function and 1,170 chunks whose unwind
/// info is chained, `21 00 00 00` and the function's entry, reserves one
/// extent an entry.
///
/// The count that reserved the tables took every entry for a function as
/// well as each chained one for a chunk, so the exception table was charged
/// 2,341 extents, 320 symbols, for the 1,171 it holds.
#[test]
fn chained_unwind_entries_are_counted_as_they_are_read() {
    const CHUNKS: usize = 1_170;
    let _serial = serial();
    let mut xdata = vec![0u8; 0x20];
    xdata[0] = 1;
    xdata[0x10] = 0x21;
    put32(&mut xdata, 0x14, 0x1000);
    put32(&mut xdata, 0x18, 0x1006);
    put32(&mut xdata, 0x1c, RDATA);
    let mut pdata = vec![0u8; 12 * (1 + CHUNKS)];
    put32(&mut pdata, 0, 0x1000);
    put32(&mut pdata, 4, 0x1006);
    put32(&mut pdata, 8, RDATA);
    for k in 1..=CHUNKS {
        let begin = 0x1100 + 2 * u32::try_from(k).expect("fits");
        put32(&mut pdata, 12 * k, begin);
        put32(&mut pdata, 12 * k + 4, begin + 1);
        put32(&mut pdata, 12 * k + 8, RDATA + 0x10);
    }
    let len = u32::try_from(pdata.len()).expect("fits");
    let secs = [
        Sec::sound(".text", 0x1000, text(), CODE),
        Sec::sound(".xdata", RDATA, xdata, DATA),
        Sec::sound(".pdata", PDATA_AT, pdata, DATA),
    ];
    let p = load(pe(&secs, &[(EXCEPTION_DIR, PDATA_AT, len)]));
    assert_eq!(
        p.function_ranges,
        [(IMAGE_BASE + 0x1000, IMAGE_BASE + 0x1006)]
    );
    let chunks = &p.headers.chained_chunks;
    assert_eq!(chunks.len(), 1_170);
    assert_eq!(chunks[0], (IMAGE_BASE + 0x1102, IMAGE_BASE + 0x1103));
    assert_eq!(chunks[1_169], (IMAGE_BASE + 0x1a24, IMAGE_BASE + 0x1a25));
    assert_eq!(p.headers.table_allowance.exceptions, 161);
}

/// Returns a PE32+ of `.text`, `.rdata` and a `.pdata` of 1,000 x64 entries.
///
/// `.rdata` holds `rdata`, the directory of `slot` at its start; entry `k`
/// names the function at `0x1000 + 2k`, one byte long.
fn beside_pdata(rdata: Vec<u8>, slot: usize) -> Vec<u8> {
    let at = RDATA + u32::try_from(rdata.len()).expect("fits");
    let mut pdata = vec![0u8; 12_000];
    for k in 0..1_000 {
        let begin = 0x1000 + 2 * u32::try_from(k).expect("fits");
        put32(&mut pdata, 12 * k, begin);
        put32(&mut pdata, 12 * k + 4, begin + 1);
    }
    let secs = [
        Sec::sound(".text", 0x1000, text(), CODE),
        Sec::sound(".rdata", RDATA, rdata, DATA),
        Sec::sound(".pdata", at, pdata, DATA),
    ];
    pe(&secs, &[(slot, RDATA, 40), (EXCEPTION_DIR, at, 12_000)])
}
/// An import table past the allowance beside an exception table is called
/// implausible against the allowance before the exception table's share,
/// and its note names only what shrank that allowance.
///
/// The note named the exception table's share among what shrank the limit
/// it printed, which that share had not shrunk.
#[test]
fn an_implausible_import_note_names_the_limit_it_was_judged_by() {
    let _serial = serial();
    let mut rdata = vec![0u8; 0x1_0000];
    let (name, hint, thunks) = (0x40, 0x50, 0x100);
    let rva = |at: usize| RDATA + u32::try_from(at).expect("fits");
    descriptor(&mut rdata, 0, rva(thunks), rva(name), rva(thunks));
    rdata[name..name + 6].copy_from_slice(b"X.dll\0");
    rdata[hint + 2] = b'B';
    for at in (thunks..rdata.len()).step_by(8) {
        put64(&mut rdata, at, u64::from(rva(hint)));
    }
    let p = load(beside_pdata(rdata, IMPORT_DIR));
    assert_eq!(p.function_ranges.len(), 1_000);
    assert_eq!(p.headers.implausible_imports, Some(3_961));
    let note = "import table implausible (3961+ descriptors and entries, past the limit of 3960, one symbol per 20 file bytes (3968), less 8 for the section rows, shared by the import, delay-load and export tables): not read";
    let summary = p.summary();
    assert!(summary.contains(note), "{summary}");
    assert!(!summary.contains("for the exception table"), "{summary}");
}

/// An export table past the allowance beside an exception table is called
/// implausible against the allowance before the exception table's share,
/// and its note names only what shrank that allowance.
///
/// The note named the exception table's share among what shrank the
/// allowance it printed, which that share had not shrunk.
#[test]
fn an_implausible_export_note_names_the_allowance_it_was_judged_by() {
    let _serial = serial();
    let mut rdata = vec![0u8; 0x4000];
    put32(&mut rdata, 20, 4_000);
    put32(&mut rdata, 28, RDATA + 0x100);
    for k in 0..4_000 {
        put32(&mut rdata, 0x100 + 4 * k, 0x1000);
    }
    let mut b = beside_pdata(rdata, EXPORT_DIR);
    put16(&mut b, PE_AT + 22, 0x2022);
    assert_eq!(b.len(), 30_208);
    let p = load(b);
    assert_eq!(p.function_ranges.len(), 1_000);
    assert_eq!(
        p.headers.implausible_exports,
        Some(ExportsUnread::Symbols {
            wanted: 4_000,
            allowance: 1_502
        })
    );
    let note = "export table implausible (4000 symbols, past the 1502 of one symbol per 20 file bytes (1510), less 8 for the section rows, shared by the import, delay-load and export tables): not read";
    let summary = p.summary();
    assert!(summary.contains(note), "{summary}");
    assert!(!summary.contains("for the exception table"), "{summary}");
}

/// An x64 entry whose unwind info is chained, `21 00 00 00`, but whose
/// chained entry runs past the end of the file is a chunk, as its flag
/// says and as Windows reads it, not a function start.
///
/// The unwind info was parsed whole to tell a chunk, and a parse cut short
/// by the end of the file left the entry a function.
#[test]
fn a_chained_unwind_entry_past_the_file_is_a_chunk() {
    let _serial = serial();
    let mut xdata = vec![0u8; 0x200];
    xdata[0] = 1;
    xdata[0x1fc] = 0x21;
    let mut pdata = vec![0u8; 24];
    put32(&mut pdata, 0, 0x1000);
    put32(&mut pdata, 4, 0x1006);
    put32(&mut pdata, 8, 0x3000);
    put32(&mut pdata, 12, 0x1100);
    put32(&mut pdata, 16, 0x1101);
    put32(&mut pdata, 20, 0x31fc);
    let secs = [
        Sec::sound(".text", 0x1000, text(), CODE),
        Sec::sound(".pdata", 0x2000, pdata, DATA),
        Sec::sound(".xdata", 0x3000, xdata, DATA),
    ];
    let b = pe(&secs, &[(EXCEPTION_DIR, 0x2000, 24)]);
    assert_eq!(b.len(), 0xa00);
    let p = load(b);
    assert_eq!(
        p.function_ranges,
        [(IMAGE_BASE + 0x1000, IMAGE_BASE + 0x1006)]
    );
    assert_eq!(
        p.headers.chained_chunks,
        [(IMAGE_BASE + 0x1100, IMAGE_BASE + 0x1101)]
    );
}
