//! An import whose slot many thunks jump through: what the project states
//! for it is found with work and reads that do not grow with the thunks.

use crate::analysis::decompile::decompile;
use crate::analysis::edit::{Edit, Force, commit, plan};
use crate::analysis::protos::Proto;
use crate::analysis::reads::{Field, recording};
use crate::analysis::{Analysis, Overlay};
use crate::program::{Arch, BinaryFormat, Program, Section, Symbol, SymbolKind};

/// Where the caller enters.
const ENTRY: u64 = 0x40_1000;

/// Where the first thunk enters; each next one is 8 bytes on.
const THUNKS: u64 = 0x40_2000;

/// Where the exported function that calls every thunk enters, so each
/// thunk is a function of the program.
const REACH: u64 = 0x40_3000;

/// The address-table slot of `fake.dll!Foo`.
const SLOT: u64 = 0x40_5000;

/// Returns the entry of thunk `i`.
///
/// # Arguments
///
/// * `i` - The thunk's index, from 0.
fn thunk(i: usize) -> u64 {
    THUNKS + 8 * u64::try_from(i).expect("an index fits")
}

/// Returns the 32-bit displacement from the instruction ending at `next`
/// to [`SLOT`].
///
/// # Arguments
///
/// * `next` - The address after the instruction.
fn to_slot(next: u64) -> [u8; 4] {
    u32::try_from(SLOT - next)
        .expect("the slot is near")
        .to_le_bytes()
}

/// Returns an x86-64 PE image with many thunks of one import.
///
/// Its caller at [`ENTRY`] calls `fake.dll!Foo` through its slot `calls`
/// times, `mov ecx,1` before each, and its `thunks` thunks each jump
/// through the slot, called in turn by the exported function at
/// [`REACH`].
///
/// # Arguments
///
/// * `thunks` - How many thunks, at most 512.
/// * `calls` - How many calls, at most 360.
fn many(thunks: usize, calls: usize) -> Program {
    let mut bytes = vec![0xcc_u8; 0x4000];
    bytes.resize(0x5000, 0);
    let mut code = vec![0x48, 0x83, 0xec, 0x28]; // ASM: sub rsp,0x28
    for _ in 0..calls {
        code.extend([0xb9, 0x01, 0x00, 0x00, 0x00]); // ASM: mov ecx,1
        let next = ENTRY + u64::try_from(code.len() + 6).expect("fits");
        code.extend([0xff, 0x15]); // ASM: call [rip+disp]
        code.extend(to_slot(next));
    }
    code.extend([0x48, 0x83, 0xc4, 0x28, 0xc3]); // ASM: add rsp,0x28; ret
    bytes[..code.len()].copy_from_slice(&code);
    let off = |at: u64| usize::try_from(at - ENTRY).expect("fits");
    let mut reach = Vec::new();
    for i in 0..thunks {
        let at = off(thunk(i));
        bytes[at..at + 2].copy_from_slice(&[0xff, 0x25]); // ASM: jmp [rip+disp]
        bytes[at + 2..at + 6].copy_from_slice(&to_slot(thunk(i) + 6));
        let next = REACH + u64::try_from(reach.len() + 5).expect("fits");
        let rel = u32::try_from(next - thunk(i)).expect("near").wrapping_neg();
        reach.push(0xe8); // ASM: call thunk
        reach.extend(rel.to_le_bytes());
    }
    reach.push(0xc3); // ASM: ret
    bytes[off(REACH)..off(REACH) + reach.len()].copy_from_slice(&reach);
    let mut p = Program::raw(
        bytes,
        Arch::X86_64,
        0x40_0000,
        Some(ENTRY),
        vec![
            Section::mapped(".text", ENTRY, 0, 0x4000, false, true),
            Section::mapped(".rdata", SLOT, 0x4000, 0x1000, false, false),
        ],
    );
    p.format = BinaryFormat::Pe;
    p.symbols = vec![
        Symbol {
            name: "fake.dll!Foo".to_owned(),
            addr: SLOT,
            kind: SymbolKind::Import,
        },
        Symbol {
            name: "reach".to_owned(),
            addr: REACH,
            kind: SymbolKind::Export,
        },
    ];
    p
}

/// Returns an overlay stating each `(thunk index, prototype)`.
///
/// # Arguments
///
/// * `stated` - The thunks and the prototypes stated at them.
fn stating(stated: &[(usize, &str)]) -> Overlay {
    let mut o = Overlay::default();
    for &(i, text) in stated {
        o.prototypes
            .insert(thunk(i), Proto::parse(text).expect("a prototype"));
    }
    o
}

/// A text whose callee has tens of thunks reads as many keys whatever
/// their count.
///
/// Past the keyed few, the prototypes are one whole read, and the caller
/// of 200 calls decompiles.
#[test]
fn a_text_reads_as_much_whatever_the_thunk_count() {
    let read = |thunks: usize| {
        let p = many(thunks, 200);
        let a = Analysis::compute(&p);
        let o = Overlay::default();
        let (text, read) = recording(|| decompile(&p, &a, &o, ENTRY).expect("decompiles"));
        assert!(text.contains("Foo(1);"), "{text}");
        (read.len(), read.whole(Field::Prototypes))
    };
    assert_eq!(read(40), (READ_KEYS, true));
    assert_eq!(read(400), (READ_KEYS, true));
}

/// The keys the caller's text in
/// [`a_text_reads_as_much_whatever_the_thunk_count`] reads.
const READ_KEYS: usize = 414;

/// A prototype stated at one thunk among tens is the import's.
#[test]
fn a_prototype_at_one_of_many_thunks_is_the_import_s() {
    let p = many(40, 3);
    let a = Analysis::compute(&p);
    let text = decompile(&p, &a, &stating(&[(17, "int Foo(void)")]), ENTRY).expect("decompiles");
    assert_eq!(
        text,
        "// sub_401000 @ 0x401000: 9 instructions, 4 blocks\n// signature: void sub_401000()\nextern int Foo(void);\n\nFoo();\nFoo();\nFoo();\n"
    );
}

/// Two thunks among tens stating different prototypes state nothing.
#[test]
fn two_differing_thunks_among_many_state_nothing() {
    let p = many(40, 3);
    let a = Analysis::compute(&p);
    let o = stating(&[(5, "int Foo(void)"), (30, "int Foo(int a, int b, int c)")]);
    let text = decompile(&p, &a, &o, ENTRY).expect("decompiles");
    assert_eq!(
        text,
        decompile(&p, &a, &Overlay::default(), ENTRY).expect("decompiles")
    );
    assert!(!text.contains("extern "), "{text}");
}

/// An edit of the prototype at one thunk among tens lets go of the text of
/// a caller that calls through the slot.
#[test]
fn an_edit_at_one_of_many_thunks_lets_go_of_a_slot_caller() {
    let p = many(40, 3);
    let a = Analysis::compute(&p);
    let mut o = Overlay::default();
    let bare = decompile(&p, &a, &o, ENTRY).expect("decompiles");
    assert!(!bare.contains("extern "), "{bare}");
    let proto = Proto::parse("int Foo(void)").expect("a prototype");
    let at_33 = [Edit::Proto {
        entry: thunk(33),
        proto,
    }];
    let made = plan(&p, &a, &o, &at_33, Force::Refuse).expect("planned");
    commit(&p, &a, &mut o, &made).expect("committed");
    let after = decompile(&p, &a, &o, ENTRY).expect("decompiles");
    assert!(after.contains("\nextern int Foo(void);\n"), "{after}");
}
