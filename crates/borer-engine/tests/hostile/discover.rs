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
//!
//! The address bits discovery keeps are sized by the code the file holds:
//! not per walker thread, not by a section's stated memory size, and not
//! once per section that maps the same file bytes. A base relocation table
//! of more than a million entries is read to its last word, a block whose
//! stated size runs past the table keeps what the table holds on any host,
//! and a table of millions of distinct words costs discovery less than four
//! bytes of heap per byte of file.

use std::num::NonZeroUsize;
use std::path::PathBuf;

use borer_engine::analysis::Analysis;
use borer_engine::program::Program;
use borer_engine::progress::Workers;

use super::{
    BASE_RELOC_DIR, CODE, DATA, HEADERS, IMAGE_BASE, OPTIONAL, PE_AT, Sec, elfgen, load, measured,
    pe, pe32, put16, put32, put64, serial, text,
};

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

/// Bytes of code in [`a_walker_allocates_nothing_image_sized`].
const WIDE_CODE: usize = 16 << 20;

/// Builds a PE whose one `.text` is [`WIDE_CODE`] bytes of `int3` with an
/// entry calling `callees` functions of one `ret` each, enough for the
/// walks of their wave to spread over every core.
fn wide_text(callees: usize) -> Program {
    let mut code = vec![0xcc; WIDE_CODE];
    let mut at = 0;
    for k in 0..callees {
        let rel =
            i32::try_from(0x1_0000 + k * 16).expect("fits") - i32::try_from(at + 5).expect("fits");
        code[at] = 0xe8; // ASM: call rel32
        code[at + 1..at + 5].copy_from_slice(&rel.to_le_bytes());
        code[0x1_0000 + k * 16] = 0xc3; // ASM: ret
        at += 5;
    }
    code[at] = 0xc3; // ASM: ret
    let bytes = pe(&[Sec::sound(".text", 0x1000, code, CODE)], &[]);
    Program::from_bytes(PathBuf::from("wide.exe"), bytes).expect("the image loads")
}

/// Discovering a large `.text` holds no address set per walker thread
/// sized by the code, and its peak does not grow with the lanes.
///
/// What the pass keeps for the whole image is a few bits per byte of code.
/// A walker's set of the addresses its walk decoded was a bit per byte of
/// code each, made anew for every thread of every wave: 2 MiB a thread
/// here, 32 MiB a thread on a 256 MiB `.text`.
///
/// # Panics
///
/// When discovery on one lane holds more than ten bits per byte of code,
/// eight lanes hold [`LANES_SLACK`] bytes more than one, or a callee is
/// missed.
#[test]
fn a_walker_allocates_nothing_image_sized() {
    let _held = serial();
    let p = wide_text(256);
    let heap = |lanes: usize| {
        let cap = Workers(NonZeroUsize::new(lanes).expect("lanes"));
        let (a, extra) = measured(|| cap.within(|| Analysis::compute(&p)));
        assert!(
            a.function(IMAGE_BASE + 0x1000 + 0x1_0000 + 255 * 16)
                .is_some()
        );
        extra
    };
    let (one, eight) = (heap(1), heap(8));
    println!("analysis heap: {one} on one lane, {eight} on eight, {WIDE_CODE} bytes of code");
    assert!(
        one < WIDE_CODE / 8 * 10,
        "discovering {WIDE_CODE} bytes of code held {one} bytes of heap"
    );
    assert!(
        eight < one + LANES_SLACK,
        "eight lanes held {eight} bytes, one lane {one}"
    );
}

/// Most bytes eight walker lanes may hold beyond one in
/// [`a_walker_allocates_nothing_image_sized`]: their channels and batches,
/// far under one bit per byte of its code.
const LANES_SLACK: usize = 1 << 20;

/// Sections that map the same file bytes many times over, and a section
/// stating gigabytes of memory over a few bytes of file, size the
/// discovery's address bits by the file, not by what the table claims.
///
/// The aliased image keeps `.text`'s bits and finds the functions the
/// sound image finds there.
///
/// # Panics
///
/// When the analysis of either image holds more than a few bytes of heap
/// per byte of file beyond the analysis of the sound image, or finds other
/// functions in `.text`.
#[test]
fn a_section_table_that_overstates_code_sizes_no_bits() {
    let _held = serial();
    let code = || {
        let mut c = vec![0xcc; 1 << 20];
        c[0] = 0xc3; // ASM: ret
        c
    };
    let sound = pe(&[Sec::sound(".text", 0x1000, code(), CODE)], &[]);
    let len = sound.len();
    let alias = |k: u32| Sec {
        vsize: 1 << 20,
        raw_size: Some(1 << 20),
        ..Sec::sound(".text", 0x1000 + k * 0x10_0000, Vec::new(), CODE)
    };
    let secs: Vec<Sec> = std::iter::once(Sec::sound(".text", 0x1000, code(), CODE))
        .chain((1..14).map(alias))
        .collect();
    let mut aliased = pe(&secs, &[]);
    let rows = PE_AT + 4 + 20 + OPTIONAL;
    for k in 1..14 {
        put32(
            &mut aliased,
            rows + k * 40 + 20,
            u32::try_from(HEADERS).expect("fits"),
        );
    }
    let vast = pe(
        &[Sec {
            vsize: 0x0f00_0000,
            ..Sec::sound(".text", 0x1000, code(), CODE)
        }],
        &[],
    );
    let heap = |bytes: Vec<u8>| {
        let p = Program::from_bytes(PathBuf::from("table.exe"), bytes).expect("the image loads");
        let code = p.sections.iter().filter(|s| s.executable).count();
        assert_eq!(
            code,
            if p.sections.len() == 14 { 14 } else { 1 },
            "every row is mapped"
        );
        let (a, extra) = measured(|| Analysis::compute(&p));
        let text = IMAGE_BASE + 0x1000..IMAGE_BASE + 0x10_1000;
        let entries: Vec<u64> = a.functions.iter().map(|f| f.entry).collect();
        let inside = entries
            .into_iter()
            .filter(|e| text.contains(e))
            .collect::<Vec<u64>>();
        (extra, inside)
    };
    let ((base, found), (aliased, in_aliased), (vast, in_vast)) =
        (heap(sound), heap(aliased), heap(vast));
    assert_eq!(found, vec![IMAGE_BASE + 0x1000]);
    assert_eq!((&in_aliased, &in_vast), (&found, &found));
    println!("analysis heap: sound {base}, aliased {aliased}, vast {vast}, file {len}");
    assert!(
        aliased < base + 4 * len,
        "aliased sections held {aliased} bytes, the sound image {base}"
    );
    assert!(
        vast < base + 4 * len,
        "a vast section held {vast} bytes, the sound image {base}"
    );
}

/// A base relocation table of more than a million entries in one page
/// block yields its last word too, each word once.
///
/// The reader stopped at 2^20 words and said nothing, so discovery took the
/// first 1,048,576 of these 1,048,577 entries for the whole table and never
/// saw the word only the last one names.
#[test]
fn a_base_relocation_table_past_a_million_words_is_read_whole() {
    let _serial = serial();
    const RELOC: u32 = 0x2000;
    const BLOCK: usize = 8 + 2 * 1_048_577;
    let mut reloc = vec![0u8; BLOCK];
    put32(&mut reloc, 0, 0x1000);
    put32(&mut reloc, 4, u32::try_from(BLOCK).expect("fits"));
    for at in (8..BLOCK).step_by(2) {
        put16(&mut reloc, at, 0xa008);
    }
    put16(&mut reloc, BLOCK - 2, 0xa010);
    let p = load(pe(
        &[
            Sec::sound(".text", 0x1000, text(), CODE),
            Sec::sound(".reloc", RELOC, reloc, DATA),
        ],
        &[(BASE_RELOC_DIR, RELOC, u32::try_from(BLOCK).expect("fits"))],
    ));
    assert_eq!(
        p.relocated_words(),
        vec![IMAGE_BASE + 0x1008, IMAGE_BASE + 0x1010]
    );
}

/// A base relocation block whose stated size runs four gigabytes past the
/// table keeps the entries the table holds and ends the walk, on a 32-bit
/// host as on a 64-bit one.
///
/// The reader added the size to a `usize` offset: a 32-bit build (wasm)
/// wrapped `12 + 0xffff_fffc` to 8 and panicked, and with the sum checked
/// it dropped the block a 64-bit build kept, so the words named depended
/// on the host.
#[test]
fn a_base_relocation_block_past_the_table_keeps_its_entries_on_any_host() {
    let _serial = serial();
    const RELOC: u32 = 0x2000;
    let mut reloc = vec![0u8; 0x40];
    put32(&mut reloc, 0, 0x1000);
    put32(&mut reloc, 4, 12);
    put16(&mut reloc, 8, 0xa008);
    put32(&mut reloc, 12, 0x1000);
    put32(&mut reloc, 16, 0xffff_fffc);
    put16(&mut reloc, 20, 0xa010);
    let p = load(pe(
        &[
            Sec::sound(".text", 0x1000, text(), CODE),
            Sec::sound(".reloc", RELOC, reloc, DATA),
        ],
        &[(BASE_RELOC_DIR, RELOC, 0x40)],
    ));
    assert_eq!(
        p.relocated_words(),
        vec![IMAGE_BASE + 0x1008, IMAGE_BASE + 0x1010]
    );
}

/// Discovery over two million distinct relocated words stays under the
/// heap bar and seeds functions from the relocated words alone.
///
/// It holds less than four bytes of heap per file byte beyond the same
/// image without the table.
///
/// Each of 512 blocks names every byte of one page of `.data`; three
/// relocated words there point at functions, and a fourth word on the page
/// past the table's points at one only the image without the table, which
/// reads every word as a pointer, finds. Discovery
/// held each word in a list, a hash set and a spill tree at once, and read
/// the table a second time for its relocation seeds: about 20 bytes per
/// byte of table.
#[test]
fn a_table_of_millions_of_distinct_relocations_keeps_discovery_small() {
    let _held = serial();
    const PAGES: u32 = 512;
    const DATA_RVA: u32 = 0x2000;
    const BLOCK: usize = 8 + 2 * 4096;
    let reloc_rva = DATA_RVA + (PAGES + 1) * 0x1000;
    let mut reloc = vec![0u8; BLOCK * 512];
    for (k, block) in reloc.chunks_exact_mut(BLOCK).enumerate() {
        let page = DATA_RVA + u32::try_from(k).expect("fits") * 0x1000;
        put32(block, 0, page);
        put32(block, 4, u32::try_from(BLOCK).expect("fits"));
        for off in 0..4096u16 {
            put16(block, 8 + usize::from(off) * 2, 0xa000 | off);
        }
    }
    let size = u32::try_from(reloc.len()).expect("fits");
    let mut code = text();
    let mut data = vec![0u8; 0x20_1000];
    for (k, slot) in [0, 8, 16, 0x20_0000].into_iter().enumerate() {
        code[6 + k * 6..12 + k * 6].copy_from_slice(&[0x55, 0x48, 0x89, 0xe5, 0x5d, 0xc3]); // ASM: push rbp; mov rbp, rsp; pop rbp; ret
        put64(
            &mut data,
            slot,
            IMAGE_BASE + 0x1006 + 6 * u64::try_from(k).expect("fits"),
        );
    }
    let image = |dirs: &[(usize, u32, u32)]| {
        pe(
            &[
                Sec::sound(".text", 0x1000, code.clone(), CODE),
                Sec::sound(".data", DATA_RVA, data.clone(), DATA),
                Sec::sound(".reloc", reloc_rva, reloc.clone(), DATA),
            ],
            dirs,
        )
    };
    let heap = |bytes: Vec<u8>| {
        let p = load(bytes);
        let words = p.relocated_words().len();
        let (a, extra) = measured(|| Analysis::compute(&p));
        let entries: Vec<u64> = a.functions.iter().map(|f| f.entry).collect();
        (words, extra, entries)
    };
    let tabled = image(&[(BASE_RELOC_DIR, reloc_rva, size)]);
    let len = tabled.len();
    let (none, base, plain) = heap(image(&[]));
    let (words, extra, found) = heap(tabled);
    println!("analysis heap: no table {base}, table {extra}, file {len}");
    assert_eq!((none, words), (0, 512 * 4096));
    let seeded = [0x1000, 0x1006, 0x100c, 0x1012].map(|rva| IMAGE_BASE + rva);
    assert_eq!(found, seeded);
    assert_eq!(plain, [seeded.as_slice(), &[IMAGE_BASE + 0x1018]].concat());
    assert!(
        extra < base + 4 * len,
        "{words} relocated words held {extra} bytes, the image without them {base}"
    );
}

/// A relocated operand in an entry section that is not marked executable
/// still names its target.
///
/// The walker decodes the section that holds the entry whatever its flags,
/// but the relocation sites kept only addresses inside executable sections:
/// the patched `push 0x403000` read as a constant and its string lost the
/// reference.
#[test]
fn a_relocated_operand_in_a_data_entry_section_names_its_target() {
    let _held = serial();
    let mut code = vec![0xcc; 0x200];
    code[..6].copy_from_slice(&[0x68, 0x00, 0x30, 0x40, 0x00, 0xc3]); // ASM: push 0x403000; ret
    let mut strings = vec![0u8; 0x200];
    strings[..22].copy_from_slice(b"a relocated string    ");
    let mut reloc = vec![0u8; 0x200];
    put32(&mut reloc, 0, 0x1000);
    put32(&mut reloc, 4, 12);
    put16(&mut reloc, 8, 0x3001);
    let p = Program::from_bytes(
        PathBuf::from("data_entry.dll"),
        pe32(
            &[
                Sec::sound(".data", 0x1000, code, 0xc000_0040),
                Sec::sound(".rdata", 0x3000, strings, DATA),
                Sec::sound(".reloc", 0x4000, reloc, DATA),
            ],
            &[(BASE_RELOC_DIR, 0x4000, 12)],
        ),
    )
    .expect("the image loads");
    assert_eq!(p.relocated_words(), vec![0x40_1001]);
    let a = Analysis::compute(&p);
    let sites: Vec<u64> = a.xrefs_to(0x40_3000).iter().map(|r| r.va).collect();
    assert_eq!(sites, vec![0x40_1000]);
}
