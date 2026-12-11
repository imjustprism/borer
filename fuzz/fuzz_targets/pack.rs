//! Reads arbitrary input as a choice of image, a prototype stated at an
//! import's thunk and a pack, fits the pack's `[imports]` rows to the
//! image, then decompiles its one caller, lists its calls and writes the
//! pack imports report.
//!
//! The first byte picks the image: an x86-64 call through the slot of
//! `fake.dll!Foo`, a 32-bit x86 call through it, or a 32-bit x86 call
//! through the thunk that jumps through it. The rest is text: its first
//! line, when it reads as a prototype, is stated at the thunk (`set_type`),
//! and the lines after it are the pack.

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

/// The thunk that jumps through the slot.
const THUNK: u64 = 0x40_1020;

/// The address-table slot of `fake.dll!Foo`.
const SLOT: u64 = 0x40_2000;

/// Returns an image whose caller at [`ENTRY`] is `caller` and whose code
/// at [`THUNK`] is `thunk`, beside a page holding the slot.
///
/// # Arguments
///
/// * `arch` - The instruction set.
/// * `caller` - The caller's bytes, under 0x20 of them.
/// * `thunk` - The thunk's bytes.
fn image(arch: Arch, caller: &[u8], thunk: &[u8]) -> Program {
    let mut bytes = vec![0xccu8; 0x2000];
    bytes[..caller.len()].copy_from_slice(caller);
    bytes[0x20..0x20 + thunk.len()].copy_from_slice(thunk);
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
        let x86_thunk = [0xff, 0x25, 0x00, 0x20, 0x40, 0x00]; // ASM: jmp [0x402000]
        [
            image(
                Arch::X86_64,
                &[
                    0xb9, 0x01, 0x00, 0x00, 0x00, // ASM: mov ecx,1
                    0xba, 0x02, 0x00, 0x00, 0x00, // ASM: mov edx,2
                    0xff, 0x15, 0xf0, 0x0f, 0x00, 0x00, // ASM: call [rip+0xff0]
                    0xc3, // ASM: ret
                ],
                &[0xff, 0x25, 0xda, 0x0f, 0x00, 0x00], // ASM: jmp [rip+0xfda]
            ),
            image(
                Arch::X86,
                &[
                    0x6a, 0x02, // ASM: push 2
                    0x6a, 0x01, // ASM: push 1
                    0xff, 0x15, 0x00, 0x20, 0x40, 0x00, // ASM: call [0x402000]
                    0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
                    0xc3, // ASM: ret
                ],
                &x86_thunk,
            ),
            image(
                Arch::X86,
                &[
                    0x6a, 0x02, // ASM: push 2
                    0x6a, 0x01, // ASM: push 1
                    0xe8, 0x17, 0x00, 0x00, 0x00, // ASM: call 0x401020
                    0x8b, 0x44, 0x24, 0x04, // ASM: mov eax,[esp+4]
                    0xc3, // ASM: ret
                ],
                &x86_thunk,
            ),
        ]
    })
}

fuzz_target!(|data: &[u8]| {
    let Some((&pick, rest)) = data.split_first() else {
        return;
    };
    let text = String::from_utf8_lossy(rest);
    let (stated, pack) = text.split_once('\n').unwrap_or(("", &text));
    let Ok((pack, _)) = Pack::parse(pack, "fuzz.borer") else {
        return;
    };
    let p = &images()[usize::from(pick) % 3];
    let a = Analysis::compute_with(p, Arc::new(Packs { packs: vec![pack] }));
    let mut o = Overlay::default();
    if let Ok(proto) = Proto::parse(stated) {
        o.prototypes.insert(THUNK, proto);
    }
    _ = decompile(p, &a, &o, ENTRY);
    _ = calls_tsv(p, &a, &o, "Foo");
    _ = pack_imports_tsv(&a.pack_imports, p, &a.packs);
});
