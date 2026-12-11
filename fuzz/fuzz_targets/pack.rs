//! Reads arbitrary input as a choice of image, prototypes stated at an
//! import's slot or thunks and a pack, fits the pack's `[imports]` rows to
//! the image, then decompiles its one caller, lists its calls and writes
//! the pack imports report.
//!
//! Every image's caller calls `fake.dll!Foo` through its slot and through
//! each of two thunks that jump through it. The first byte picks the image
//! (`% 3`: x86-64, 32-bit x86 with the slot called first, 32-bit x86 with
//! the thunks called first) and where the prototypes go (`/ 3 % 4`: the
//! first thunk, the slot, the second thunk, or both thunks). The rest is
//! text: its first line, or its first two lines for both thunks, when they
//! read as prototypes, are stated there (`set_type`), and the lines after
//! them are the pack.

#![no_main]

use std::sync::{Arc, OnceLock};

use borer_engine::analysis::decompile::decompile;
use borer_engine::analysis::packimports::pack_imports_tsv;
use borer_engine::analysis::protos::Proto;
use borer_engine::analysis::render::calls_tsv;
use borer_engine::analysis::{Analysis, Overlay};
use borer_engine::pack::{Pack, Packs};
use borer_engine::program::{Arch, BinaryFormat, Program, Section, Symbol, SymbolKind};
use libfuzzer_sys::fuzz_target;

/// Where each image's caller enters.
const ENTRY: u64 = 0x40_1000;

/// The first thunk that jumps through the slot.
const THUNK: u64 = 0x40_1040;

/// The second thunk that jumps through the slot.
const THUNK2: u64 = 0x40_1050;

/// The address-table slot of `fake.dll!Foo`.
const SLOT: u64 = 0x40_2000;

/// Where the prototypes go, by the pick's placement: the first line's
/// address, then the second line's when there is one.
const PLACES: [&[u64]; 4] = [&[THUNK], &[SLOT], &[THUNK2], &[THUNK, THUNK2]];

/// Returns an image whose caller at [`ENTRY`] is `caller` and whose code
/// at [`THUNK`] and [`THUNK2`] is `thunks`, beside a page holding the slot.
///
/// # Arguments
///
/// * `arch` - The instruction set.
/// * `caller` - The caller's bytes, under 0x40 of them.
/// * `thunks` - The two thunks' bytes, each under 0x10 of them.
fn image(arch: Arch, caller: &[u8], thunks: [&[u8]; 2]) -> Program {
    let mut bytes = vec![0xccu8; 0x2000];
    bytes[..caller.len()].copy_from_slice(caller);
    bytes[0x40..0x40 + thunks[0].len()].copy_from_slice(thunks[0]);
    bytes[0x50..0x50 + thunks[1].len()].copy_from_slice(thunks[1]);
    bytes[0x1000..].fill(0);
    let sections = vec![
        Section::mapped(".text", ENTRY, 0, 0x1000, false, true),
        Section::mapped(".rdata", SLOT, 0x1000, 0x1000, false, false),
    ];
    let mut p = Program::raw(bytes, arch, 0x40_0000, Some(ENTRY), sections);
    p.format = BinaryFormat::Pe;
    p.symbols = vec![Symbol {
        name: "fake.dll!Foo".to_owned(),
        addr: SLOT,
        kind: SymbolKind::Import,
    }];
    p
}

/// Returns the three images, built once.
fn images() -> &'static [Program; 3] {
    static IMAGES: OnceLock<[Program; 3]> = OnceLock::new();
    IMAGES.get_or_init(|| {
        let x86_thunk: &[u8] = &[0xff, 0x25, 0x00, 0x20, 0x40, 0x00]; // ASM: jmp [0x402000]
        [
            image(
                Arch::X86_64,
                &[
                    0xb9, 0x01, 0x00, 0x00, 0x00, // ASM: mov ecx,1
                    0xba, 0x02, 0x00, 0x00, 0x00, // ASM: mov edx,2
                    0xff, 0x15, 0xf0, 0x0f, 0x00, 0x00, // ASM: call [rip+0xff0]
                    0xb9, 0x01, 0x00, 0x00, 0x00, // ASM: mov ecx,1
                    0xe8, 0x26, 0x00, 0x00, 0x00, // ASM: call 0x401040
                    0xb9, 0x01, 0x00, 0x00, 0x00, // ASM: mov ecx,1
                    0xe8, 0x2c, 0x00, 0x00, 0x00, // ASM: call 0x401050
                    0xc3, // ASM: ret
                ],
                [
                    &[0xff, 0x25, 0xba, 0x0f, 0x00, 0x00], // ASM: jmp [rip+0xfba]
                    &[0xff, 0x25, 0xaa, 0x0f, 0x00, 0x00], // ASM: jmp [rip+0xfaa]
                ],
            ),
            image(
                Arch::X86,
                &[
                    0x6a, 0x02, // ASM: push 2
                    0x6a, 0x01, // ASM: push 1
                    0xff, 0x15, 0x00, 0x20, 0x40, 0x00, // ASM: call [0x402000]
                    0x6a, 0x02, // ASM: push 2
                    0x6a, 0x01, // ASM: push 1
                    0xe8, 0x2d, 0x00, 0x00, 0x00, // ASM: call 0x401040
                    0x6a, 0x01, // ASM: push 1
                    0xe8, 0x36, 0x00, 0x00, 0x00, // ASM: call 0x401050
                    0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
                    0xc3, // ASM: ret
                ],
                [x86_thunk, x86_thunk],
            ),
            image(
                Arch::X86,
                &[
                    0x6a, 0x02, // ASM: push 2
                    0x6a, 0x01, // ASM: push 1
                    0xe8, 0x37, 0x00, 0x00, 0x00, // ASM: call 0x401040
                    0x6a, 0x01, // ASM: push 1
                    0xe8, 0x40, 0x00, 0x00, 0x00, // ASM: call 0x401050
                    0x6a, 0x02, // ASM: push 2
                    0x6a, 0x01, // ASM: push 1
                    0xff, 0x15, 0x00, 0x20, 0x40, 0x00, // ASM: call [0x402000]
                    0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
                    0xc3, // ASM: ret
                ],
                [x86_thunk, x86_thunk],
            ),
        ]
    })
}

fuzz_target!(|data: &[u8]| {
    let Some((&pick, rest)) = data.split_first() else {
        return;
    };
    let places = PLACES[usize::from(pick / 3) % PLACES.len()];
    let text = String::from_utf8_lossy(rest);
    let mut lines = text.splitn(places.len() + 1, '\n');
    let stated: Vec<&str> = lines.by_ref().take(places.len()).collect();
    let Ok((pack, _)) = Pack::parse(lines.next().unwrap_or(""), "fuzz.borer") else {
        return;
    };
    let p = &images()[usize::from(pick) % 3];
    let a = Analysis::compute_with(p, Arc::new(Packs { packs: vec![pack] }));
    let mut o = Overlay::default();
    for (&at, line) in places.iter().zip(stated) {
        if let Ok(proto) = Proto::parse(line) {
            o.prototypes.insert(at, proto);
        }
    }
    _ = decompile(p, &a, &o, ENTRY);
    _ = calls_tsv(p, &a, &o, "Foo");
    _ = pack_imports_tsv(&a.pack_imports, p, &a.packs);
});
