//! Discovery sums the sizes a file states without overflowing, and reads
//! unwind entries that name each other without looping.
//!
//! An ELF whose function symbols claim more bytes together than the address
//! space holds is read, and its sizes are summed saturating, never past
//! `u64::MAX` (a mutation of a corpus library found the sum trap under
//! overflow checks). A PE32+ `.pdata` entry whose odd unwind address names
//! itself, or two that name each other, loads (the `nested` fuzz target found
//! goblin following that chain forever), and so does an x64 or ARM64
//! directory of many entries behind a section table of every row the header
//! can count. A directory that runs past the end of the file keeps the
//! entries the file holds, and unwind info in a section's alignment slack is
//! read.

use std::path::PathBuf;

use borer_engine::analysis::Analysis;
use borer_engine::program::Program;

use super::{CODE, DATA, IMAGE_BASE, PE_AT, Sec, elfgen, load, pe, put16, put32, serial, text};

/// The exception directory's slot.
const EXCEPTION_DIR: usize = 3;

/// Where `.pdata` maps.
const PDATA: u32 = 0x2000;

/// Where `.xdata` maps.
const XDATA: u32 = 0x3000;

/// Entries in the test's `.pdata`, each two bytes of `.text`.
const ENTRY_COUNT: usize = 26;

/// How long a load may take before the test calls it a hang, in seconds.
const BOUND_SECS: u64 = 10;

/// Returns the address of `.pdata` entry `k`, relative to the image base.
fn slot(k: usize) -> u32 {
    PDATA + 12 * u32::try_from(k).expect("few entries")
}

/// Returns entry `k`'s function as `(start, end)` virtual addresses.
fn extent(k: usize) -> (u64, u64) {
    let start = IMAGE_BASE + 0x1000 + 2 * u64::try_from(k).expect("few entries");
    (start, start + 2)
}

/// Returns each entry's unwind address.
///
/// Entry 0 names itself, 1 and 2 name each other, 3 names 4 whose info at
/// [`XDATA`] is chained, 5 names an address past the directory, 6 an
/// address inside it that starts no entry, 7 reaches chained info after
/// eight hops and 16 after nine.
fn unwind_addresses() -> [u32; ENTRY_COUNT] {
    let mut unwind = [0; ENTRY_COUNT];
    unwind[0] = slot(0) | 1;
    unwind[1] = slot(2) | 1;
    unwind[2] = slot(1) | 1;
    unwind[3] = slot(4) | 1;
    unwind[4] = XDATA;
    unwind[5] = slot(ENTRY_COUNT) | 1;
    unwind[6] = (slot(1) + 4) | 1;
    for k in (7..15).chain(16..25) {
        unwind[k] = slot(k + 1) | 1;
    }
    unwind[15] = XDATA;
    unwind[25] = XDATA;
    unwind
}

/// Unwind entries whose indirections never end load within the bound.
///
/// Those that loop, leave the directory or run past eight hops are each a
/// function with no unwind info; chains of one to eight hops reach the
/// chained info they name.
///
/// # Panics
///
/// When the load takes longer than [`BOUND_SECS`], a refused entry is not a
/// function range, or the chained chunks are not the entries that reach
/// [`XDATA`] within eight hops.
#[test]
fn unwind_entries_naming_each_other_load_without_looping() {
    let _held = serial();
    let pdata = entries(&unwind_addresses());
    let mut xdata = vec![0u8; 16];
    xdata[0] = 1 | (4 << 3);
    let size = u32::try_from(pdata.len()).expect("fits");
    let bytes = pe(
        &[
            Sec::sound(".text", 0x1000, text(), CODE),
            Sec::sound(".pdata", PDATA, pdata, DATA),
            Sec::sound(".xdata", XDATA, xdata, DATA),
        ],
        &[(EXCEPTION_DIR, PDATA, size)],
    );
    let (send, done) = std::sync::mpsc::channel();
    std::thread::spawn(move || send.send(load(bytes)).expect("the test waits"));
    let p = done
        .recv_timeout(std::time::Duration::from_secs(BOUND_SECS))
        .expect("the load ends within the bound");
    for k in [0, 1, 2, 5, 6, 16] {
        assert!(
            p.function_ranges.contains(&extent(k)),
            "entry {k}: {:x?}",
            p.function_ranges
        );
    }
    let chained: Vec<_> = [3, 4]
        .into_iter()
        .chain(7..16)
        .chain(17..ENTRY_COUNT)
        .map(extent)
        .collect();
    assert_eq!(p.headers.chained_chunks, chained);
}
/// Section rows that map no file bytes, ahead of the one holding the
/// exception directory: the table then has every row a header can count.
pub(super) const EMPTY_ROWS: usize = 65_534;

/// Entries in that exception directory.
const MANY_ENTRIES: usize = 500_000;

/// Loads `bytes` on its own thread, as a hang would not end.
///
/// # Panics
///
/// When the load takes longer than [`BOUND_SECS`].
pub(super) fn load_within_the_bound(bytes: Vec<u8>) -> Program {
    let (send, done) = std::sync::mpsc::channel();
    std::thread::spawn(move || send.send(load(bytes)).expect("the test waits"));
    done.recv_timeout(std::time::Duration::from_secs(BOUND_SECS))
        .expect("the load ends within the bound")
}

/// Returns [`EMPTY_ROWS`] section rows that map no file bytes, then one
/// `.pdata` at [`PDATA`] holding `data`.
pub(super) fn behind_empty_rows(data: Vec<u8>) -> Vec<Sec> {
    let mut secs: Vec<Sec> = (0..EMPTY_ROWS)
        .map(|_| Sec::sound(".e", PDATA, Vec::new(), DATA))
        .collect();
    secs.push(Sec::sound(".pdata", PDATA, data, DATA));
    secs
}

/// Where the handler data of the many entries' shared unwind info starts.
///
/// [`PDATA`] past twelve bytes for each of [`MANY_ENTRIES`], then the
/// info's four header bytes and its handler's address.
const MANY_HANDLER_DATA: u64 = 0x1_405b_ad88;

/// A directory of [`MANY_ENTRIES`] behind [`EMPTY_ROWS`] empty section rows
/// loads within the bound, each entry's unwind info read.
///
/// goblin maps each entry's unwind address by scanning every row, so the
/// load cost entries times rows, minutes for a file of a few megabytes.
/// The shared info registers an exception handler, so every entry whose
/// info was read registers one.
///
/// # Panics
///
/// When the load takes longer than [`BOUND_SECS`], an entry is not a
/// function range, or an entry's handler is not registered.
#[test]
fn many_unwind_entries_behind_many_sections_load_within_the_bound() {
    let _held = serial();
    let xdata = slot(MANY_ENTRIES);
    let mut data = vec![0u8; MANY_ENTRIES * 12 + 8];
    for k in 0..MANY_ENTRIES {
        let start = 0x10_0000 + 2 * u32::try_from(k).expect("fits");
        put32(&mut data, k * 12, start);
        put32(&mut data, k * 12 + 4, start + 2);
        put32(&mut data, k * 12 + 8, xdata);
    }
    data[MANY_ENTRIES * 12] = 1 | (1 << 3);
    put32(&mut data, MANY_ENTRIES * 12 + 4, 0x10_0000);
    let size = u32::try_from(MANY_ENTRIES * 12).expect("fits");
    let p = load_within_the_bound(pe(
        &behind_empty_rows(data),
        &[(EXCEPTION_DIR, PDATA, size)],
    ));
    let first = IMAGE_BASE + 0x10_0000;
    assert!(p.function_ranges.contains(&(first, first + 2)));
    assert!(
        p.function_ranges.len() >= MANY_ENTRIES,
        "{}",
        p.function_ranges.len()
    );
    let handlers = &p.headers.exception_handlers;
    assert_eq!(handlers.len(), MANY_ENTRIES);
    assert_eq!(handlers[0].data, MANY_HANDLER_DATA);
}

/// `IMAGE_FILE_MACHINE_ARM64`.
const ARM64: u16 = 0xaa64;

/// An ARM64 directory of [`MANY_ENTRIES`] behind [`EMPTY_ROWS`] empty
/// section rows loads within the bound, each entry's `.xdata` record read.
///
/// Every entry names one record of one code word, which states a length of
/// four bytes; an entry whose record is not read states no length and is
/// skipped, so the count of function ranges proves each was read.
///
/// # Panics
///
/// When the load takes longer than [`BOUND_SECS`] or an entry is not a
/// function range.
#[test]
fn many_arm64_unwind_entries_behind_many_sections_load_within_the_bound() {
    let _held = serial();
    let xdata = PDATA + 8 * u32::try_from(MANY_ENTRIES).expect("fits");
    let mut data = vec![0u8; MANY_ENTRIES * 8 + 8];
    for k in 0..MANY_ENTRIES {
        put32(
            &mut data,
            k * 8,
            0x10_0000 + 4 * u32::try_from(k).expect("fits"),
        );
        put32(&mut data, k * 8 + 4, xdata);
    }
    put32(&mut data, MANY_ENTRIES * 8, 1 | (1 << 27));
    let size = u32::try_from(MANY_ENTRIES * 8).expect("fits");
    let mut bytes = pe(&behind_empty_rows(data), &[(EXCEPTION_DIR, PDATA, size)]);
    put16(&mut bytes, PE_AT + 4, ARM64);
    let p = load_within_the_bound(bytes);
    let first = IMAGE_BASE + 0x10_0000;
    assert!(p.function_ranges.contains(&(first, first + 4)));
    assert_eq!(p.function_ranges.len(), MANY_ENTRIES);
}

/// Unwind info with no codes, handler or chain, at [`XDATA`].
fn plain_xdata() -> Sec {
    let mut xdata = vec![0u8; 16];
    xdata[0] = 1;
    Sec::sound(".xdata", XDATA, xdata, DATA)
}

/// Returns a `.pdata` of one entry per unwind address, entry `k` the
/// function [`extent`] names.
fn entries(unwind: &[u32]) -> Vec<u8> {
    let mut pdata = vec![0u8; unwind.len() * 12];
    for (k, &at) in unwind.iter().enumerate() {
        let (start, end) = extent(k);
        put32(
            &mut pdata,
            k * 12,
            u32::try_from(start - IMAGE_BASE).expect("fits"),
        );
        put32(
            &mut pdata,
            k * 12 + 4,
            u32::try_from(end - IMAGE_BASE).expect("fits"),
        );
        put32(&mut pdata, k * 12 + 8, at);
    }
    pdata
}

/// Where the `.pdata` of the tests that place it last maps.
const LAST_PDATA: u32 = 0x4000;

/// An exception directory whose stated size runs past the end of the file
/// still yields the entries the file holds.
///
/// goblin's iterator slices the whole stated directory, which panics, and
/// the load then kept no entry at all.
///
/// # Panics
///
/// When an entry the file holds is not a function range.
#[test]
fn an_exception_directory_past_the_end_of_the_file_keeps_its_entries() {
    let _held = serial();
    let bytes = pe(
        &[
            Sec::sound(".text", 0x1000, text(), CODE),
            plain_xdata(),
            Sec::sound(".pdata", LAST_PDATA, entries(&[XDATA, XDATA]), DATA),
        ],
        &[(EXCEPTION_DIR, LAST_PDATA, 12 * 0x1000)],
    );
    let p = load(bytes);
    assert!(
        p.function_ranges.contains(&extent(0)),
        "{:x?}",
        p.function_ranges
    );
    assert!(p.function_ranges.contains(&extent(1)));
}

/// Unwind info in the bytes a section's raw size leaves short of the file
/// alignment is read, as the Windows loader maps them.
///
/// The section states 0x150 raw bytes in a file aligned to 0x200, and the
/// chained info sits at 0x180 of it.
///
/// # Panics
///
/// When the entry is not a chained chunk.
#[test]
fn unwind_info_in_a_sections_alignment_slack_is_read() {
    let _held = serial();
    let mut xdata = vec![0u8; 0x200];
    xdata[0x180] = 1 | (4 << 3);
    let bytes = pe(
        &[
            Sec::sound(".text", 0x1000, text(), CODE),
            Sec::sound(".pdata", PDATA, entries(&[XDATA + 0x180]), DATA),
            Sec {
                raw_size: Some(0x150),
                ..Sec::sound(".xdata", XDATA, xdata, DATA)
            },
        ],
        &[(EXCEPTION_DIR, PDATA, 12)],
    );
    let p = load(bytes);
    assert_eq!(p.headers.chained_chunks, [extent(0)]);
}
/// Two function symbols of 2^63 bytes each load and are discovered
/// without the sum of their sizes overflowing.
///
/// # Panics
///
/// When the image does not load, the sum overflows, or the entry is not
/// discovered.
#[test]
fn function_sizes_past_the_address_space_sum_without_overflow() {
    let _held = serial();
    let mut symtab = vec![0u8; 24];
    for k in 0..2u64 {
        symtab.extend(elfgen::sym_sized(1, 0x12, 1, 0x1000 + k, 1 << 63));
    }
    let code = vec![0xc3; 0x10];
    let mut secs = vec![
        elfgen::Sec::new(".text", elfgen::PROGBITS, elfgen::AX, 0x1000, code),
        elfgen::Sec::new(".symtab", elfgen::SYMTAB, 0, 0x2000, symtab),
        elfgen::Sec::new(".strtab", elfgen::STRTAB, 0, 0x3000, b"\0f\0".to_vec()),
    ];
    secs[1].link = 3;
    secs[1].info = 1;
    secs[1].entsize = 24;
    let bytes = elfgen::build(elfgen::ET_EXEC, elfgen::EM_X86_64, 0x1000, &secs);
    let p = Program::from_bytes(PathBuf::from("sizes.elf"), bytes).expect("the image loads");
    assert!(p.function_ranges.len() >= 2, "{:?}", p.function_ranges);
    let a = Analysis::compute(&p);
    assert!(a.function(0x1000).is_some());
}
