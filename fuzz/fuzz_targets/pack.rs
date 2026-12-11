//! Reads arbitrary text as a pack and fits its `[imports]` rows to a
//! small PE-shaped image whose one function calls the
//! import `fake.dll!Foo` through its address-table slot: then decompiles
//! that function, lists its calls and writes the pack imports report.

#![no_main]

use std::sync::{Arc, OnceLock};

use borer_engine::analysis::decompile::decompile;
use borer_engine::analysis::packimports::pack_imports_tsv;
use borer_engine::analysis::render::calls_tsv;
use borer_engine::analysis::{Analysis, Overlay};
use borer_engine::pack::{Pack, Packs};
use borer_engine::program::{Arch, BinaryFormat, Program, Section, Symbol, SymbolKind};
use libfuzzer_sys::fuzz_target;

/// Where the image's one function enters.
const ENTRY: u64 = 0x40_1000;

/// The address-table slot the function calls through.
const SLOT: u64 = 0x40_2000;

/// Returns the image the rows are fitted to, built once: `mov ecx,1;
/// mov edx,2; call [SLOT]; ret` beside a page holding the slot.
fn image() -> &'static Program {
    static IMAGE: OnceLock<Program> = OnceLock::new();
    IMAGE.get_or_init(|| {
        let mut bytes = vec![0u8; 0x2000];
        bytes[..5].copy_from_slice(&[0xb9, 0x01, 0x00, 0x00, 0x00]); // ASM: mov ecx,1
        bytes[5..10].copy_from_slice(&[0xba, 0x02, 0x00, 0x00, 0x00]); // ASM: mov edx,2
        bytes[10..16].copy_from_slice(&[0xff, 0x15, 0xf0, 0x0f, 0x00, 0x00]); // ASM: call [rip+0xff0]
        bytes[16] = 0xc3; // ASM: ret
        let sections = vec![
            Section::mapped(".text", ENTRY, 0, 0x1000, false, true),
            Section::mapped(".rdata", SLOT, 0x1000, 0x1000, false, false),
        ];
        let mut p = Program::raw(bytes, Arch::X86_64, 0x40_0000, Some(ENTRY), sections);
        p.format = BinaryFormat::Pe;
        p.symbols = vec![Symbol {
            name: "fake.dll!Foo".to_owned(),
            addr: SLOT,
            kind: SymbolKind::Import,
        }];
        p
    })
}

fuzz_target!(|data: &[u8]| {
    let text = String::from_utf8_lossy(data);
    let Ok((pack, _)) = Pack::parse(&text, "fuzz.borer") else {
        return;
    };
    let p = image();
    let a = Analysis::compute_with(p, Arc::new(Packs { packs: vec![pack] }));
    let o = Overlay::default();
    _ = decompile(p, &a, &o, ENTRY);
    _ = calls_tsv(p, &a, &o, "Foo");
    _ = pack_imports_tsv(&a.pack_imports, p, &a.packs);
});
