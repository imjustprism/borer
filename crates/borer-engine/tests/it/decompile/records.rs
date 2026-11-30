//! Export records of functions that round their stack pointer down.
//!
//! A slot addressed through the stack pointer after the rounding has no
//! stated home, and one addressed through the frame pointer set before it
//! keeps its offset from the canonical frame address.
//!
//! A function whose registers became variables keeps each statement line
//! on the block whose code spells it, and a line two blocks spell stands
//! for none.

use borer_engine::analysis::decompile::export::records::{Block, DefLine, Home, Record};
use borer_engine::analysis::decompile::export::{Library, export, export_recorded};
use borer_engine::analysis::{Analysis, Overlay};
use borer_engine::program::Arch;
use std::collections::{BTreeMap, BTreeSet};

use crate::{common, raw};

/// Returns the record of the function at 0x401000 of `code`.
///
/// # Arguments
///
/// * `arch` - The instruction set.
/// * `code` - The function's bytes.
fn record(arch: Arch, code: &[u8]) -> Record {
    recorded(arch, code).1
}

/// Returns the text an export of `code` writes and the record of its
/// function at 0x401000.
///
/// # Arguments
///
/// * `arch` - The instruction set.
/// * `code` - The function's bytes.
#[expect(
    clippy::expect_used,
    reason = "a test that has no record has nothing to check"
)]
fn recorded(arch: Arch, code: &[u8]) -> (String, Record) {
    let p = raw::image(arch, code, &[]);
    let a = Analysis::compute(&p);
    let (mut text, mut records) = (String::new(), Vec::new());
    let mut each = |_, r: Record| {
        records.push(r);
        Ok(())
    };
    let o = Overlay::default();
    export_recorded(
        &p,
        &a,
        &o,
        Library::Include,
        None,
        &mut |t| {
            text.push_str(t);
            Ok(())
        },
        &mut each,
    )
    .expect("the sinks take everything");
    let r = records
        .into_iter()
        .find(|r| r.entry == 0x401000)
        .expect("a record of the function");
    (text, r)
}

/// Returns the lines `from..=to` of a definition, each on `block`.
///
/// # Arguments
///
/// * `from` - The first line, from 1.
/// * `to` - The last line.
/// * `block` - The block's start.
fn each_on(from: usize, to: usize, block: u64) -> BTreeMap<DefLine, u64> {
    (from..=to).map(|l| (DefLine(l), block)).collect()
}

/// Returns one block, listed whole, with its instruction starts.
///
/// # Arguments
///
/// * `start` - The block's start.
/// * `starts` - Its instruction starts.
fn whole(start: u64, starts: &[u64]) -> BTreeMap<u64, Block> {
    let b = Block {
        starts: starts.to_vec(),
        cut: false,
    };
    BTreeMap::from([(start, b)])
}

/// Returns the home of the variable `name` the record declares.
///
/// # Arguments
///
/// * `r` - The record.
/// * `name` - The variable's name.
fn home<'r>(r: &'r Record, name: &str) -> Option<&'r Home> {
    r.variables.iter().find(|v| v.name == name).map(|v| &v.home)
}

/// x86-64: a slot past `and rsp, -32` has no home, one through `rbp` has.
///
/// `[rsp+8]` is no place the lift knows (`local_38` has no home), while
/// `[rbp-8]`, through the frame pointer set before the rounding, is 24
/// bytes below the canonical frame address.
#[test]
fn x64_slots_past_a_realigned_stack_pointer_have_no_home() {
    let code = [
        0x55, // ASM: push rbp
        0x48, 0x89, 0xe5, // ASM: mov rbp, rsp
        0x48, 0x83, 0xe4, 0xe0, // ASM: and rsp, -32
        0x48, 0x83, 0xec, 0x40, // ASM: sub rsp, 0x40
        0x89, 0x44, 0x24, 0x08, // ASM: mov [rsp+8], eax
        0x89, 0x4d, 0xf8, // ASM: mov [rbp-8], ecx
        0x48, 0x8d, 0x4c, 0x24, 0x08, // ASM: lea rcx, [rsp+8]
        0x48, 0x8d, 0x55, 0xf8, // ASM: lea rdx, [rbp-8]
        0xe8, 0x05, 0x00, 0x00, 0x00, // ASM: call 0x401026
        0x48, 0x89, 0xec, // ASM: mov rsp, rbp
        0x5d, // ASM: pop rbp
        0xc3, // ASM: ret
        0x31, 0xc0, // ASM: xor eax, eax
        0xc3, // ASM: ret
    ];
    let r = record(Arch::X86_64, &code);
    assert_eq!(home(&r, "local_38"), Some(&Home::Unknown), "{r:?}");
    assert_eq!(home(&r, "local_8"), Some(&Home::Cfa(-24)), "{r:?}");
}

/// 32-bit x86: a slot past `and esp, -8` has no home, one through `ebp` has.
///
/// `[esp+4]` has no home, while `[ebp-4]`, through the frame pointer set
/// before the rounding, is 12 bytes below the canonical frame address.
#[test]
fn x86_slots_past_a_realigned_stack_pointer_have_no_home() {
    let code = [
        0x55, // ASM: push ebp
        0x89, 0xe5, // ASM: mov ebp, esp
        0x83, 0xe4, 0xf8, // ASM: and esp, -8
        0x83, 0xec, 0x20, // ASM: sub esp, 0x20
        0x89, 0x44, 0x24, 0x04, // ASM: mov [esp+4], eax
        0x89, 0x4d, 0xfc, // ASM: mov [ebp-4], ecx
        0x8d, 0x44, 0x24, 0x04, // ASM: lea eax, [esp+4]
        0x50, // ASM: push eax
        0x8d, 0x45, 0xfc, // ASM: lea eax, [ebp-4]
        0x50, // ASM: push eax
        0xe8, 0x04, 0x00, 0x00, 0x00, // ASM: call 0x401022
        0x89, 0xec, // ASM: mov esp, ebp
        0x5d, // ASM: pop ebp
        0xc3, // ASM: ret
        0x31, 0xc0, // ASM: xor eax, eax
        0xc3, // ASM: ret
    ];
    let r = record(Arch::X86, &code);
    let realigned: Vec<&Home> = r
        .variables
        .iter()
        .filter(|v| v.name != "local_4" && v.name.starts_with("local_"))
        .map(|v| &v.home)
        .collect();
    assert!(
        !realigned.is_empty() && realigned.iter().all(|h| **h == Home::Unknown),
        "{r:?}"
    );
    assert_eq!(home(&r, "local_4"), Some(&Home::Cfa(-12)), "{r:?}");
}

/// x86-64: a slot a `push` writes past `and rsp, -32` has no home.
///
/// `rax` is saved by the push across the call and read back through
/// `[rsp]`'s pop, neither of which addresses the slot through a memory
/// operand, so the push itself must mark it.
#[test]
fn x64_a_slot_pushed_past_a_realigned_stack_pointer_has_no_home() {
    let code = [
        0x55, // ASM: push rbp
        0x48, 0x89, 0xe5, // ASM: mov rbp, rsp
        0x48, 0x83, 0xe4, 0xe0, // ASM: and rsp, -32
        0x50, // ASM: push rax
        0xe8, 0x08, 0x00, 0x00, 0x00, // ASM: call 0x401016
        0x59, // ASM: pop rcx
        0x01, 0xc8, // ASM: add eax, ecx
        0x48, 0x89, 0xec, // ASM: mov rsp, rbp
        0x5d, // ASM: pop rbp
        0xc3, // ASM: ret
        0x31, 0xc0, // ASM: xor eax, eax
        0xc3, // ASM: ret
    ];
    let r = record(Arch::X86_64, &code);
    let locals: Vec<&Home> = r
        .variables
        .iter()
        .filter(|v| v.name.starts_with("local_"))
        .map(|v| &v.home)
        .collect();
    assert!(
        !locals.is_empty() && locals.iter().all(|h| **h == Home::Unknown),
        "{r:?}"
    );
}

/// A recorded export writes the plain export's bytes over the shared
/// fixture.
///
/// The fixture's functions hold loops, jump-table and compare-ladder
/// switches, calls and an assert ([`common::fixture`]), so tracing the text
/// for the records is shown to be an observation only.
#[test]
fn a_recorded_export_writes_the_plain_bytes_over_the_shared_fixture() {
    let p = common::fixture();
    let a = Analysis::compute(&p);
    let o = Overlay::default();
    let some: BTreeSet<u64> = a.functions.iter().map(|f| f.entry).collect();
    assert!(some.len() > 30, "{} functions", some.len());
    let (mut plain, mut traced, mut records) = (String::new(), String::new(), 0usize);
    let g = export(&p, &a, &o, Library::Include, Some(&some), &mut |t| {
        plain.push_str(t);
        Ok(())
    })
    .expect("the sink takes everything");
    let h = export_recorded(
        &p,
        &a,
        &o,
        Library::Include,
        Some(&some),
        &mut |t| {
            traced.push_str(t);
            Ok(())
        },
        &mut |_, _| {
            records += 1;
            Ok(())
        },
    )
    .expect("the sinks take everything");
    assert!(
        g.written > 30 && records == h.written,
        "{} {} {records}",
        g.written,
        h.written
    );
    assert_eq!(h.head("t") + traced.as_str(), g.head("t") + plain.as_str());
}

/// 32-bit x86: a field copy whose loaded register became a variable keeps
/// its four statement lines and its return on the one block.
///
/// The body is `var1 = ...;`, two stores of it, a field copy and
/// `return a1;`, lines 5 to 9, all spelled by the block at 0x401000.
#[test]
fn x86_a_copy_through_a_variable_keeps_its_lines_on_its_block() {
    let code = [
        0x8b, 0x44, 0x24, 0x04, // ASM: mov eax, [esp+4]
        0x8b, 0x48, 0x14, // ASM: mov ecx, [eax+0x14]
        0x8b, 0x49, 0x04, // ASM: mov ecx, [ecx+4]
        0x89, 0x48, 0x0c, // ASM: mov [eax+0xc], ecx
        0x8b, 0x49, 0x0c, // ASM: mov ecx, [ecx+0xc]
        0x89, 0x48, 0x30, // ASM: mov [eax+0x30], ecx
        0x8b, 0x88, 0x84, 0x08, 0x00, 0x00, // ASM: mov ecx, [eax+0x884]
        0x89, 0x88, 0x7c, 0x08, 0x00, 0x00, // ASM: mov [eax+0x87c], ecx
        0xc3, // ASM: ret
    ];
    let (text, r) = recorded(Arch::X86, &code);
    assert_eq!(r.lines, each_on(5, 9, 0x401000), "{text}");
    let starts = [
        0x401000, 0x401004, 0x401007, 0x40100a, 0x40100d, 0x401010, 0x401013, 0x401019, 0x40101f,
    ];
    assert_eq!(r.blocks, whole(0x401000, &starts), "{text}");
}

/// x86-64: two loads kept in `rax` and stored through `rdi` become two
/// variables, and their five statement lines stay on the one block.
///
/// The body is `var1 = ...;`, its store, `var2 = ...;`, its store and
/// `return var2;`, lines 6 to 10.
#[test]
fn x64_lines_whose_register_became_variables_keep_their_block() {
    let code = [
        0x48, 0x8b, 0x47, 0x28, // ASM: mov rax, [rdi+0x28]
        0x48, 0x8b, 0x40, 0x08, // ASM: mov rax, [rax+8]
        0x48, 0x89, 0x47, 0x18, // ASM: mov [rdi+0x18], rax
        0x8b, 0x40, 0x14, // ASM: mov eax, [rax+0x14]
        0x89, 0x47, 0x60, // ASM: mov [rdi+0x60], eax
        0xc3, // ASM: ret
    ];
    let (text, r) = recorded(Arch::X86_64, &code);
    assert_eq!(r.lines, each_on(6, 10, 0x401000), "{text}");
    let starts = [0x401000, 0x401004, 0x401008, 0x40100c, 0x40100f, 0x401012];
    assert_eq!(r.blocks, whole(0x401000, &starts), "{text}");
}

/// 32-bit x86: `return sub_401010(1);` is spelled by the call's block and
/// by the return's, so it stands for neither and the record names no
/// block.
#[test]
fn x86_a_return_of_a_call_two_blocks_spell_stands_for_none() {
    let code = [
        0x6a, 0x01, // ASM: push 1
        0xe8, 0x09, 0x00, 0x00, 0x00, // ASM: call 0x401010
        0x83, 0xc4, 0x04, // ASM: add esp, 4
        0xc3, // ASM: ret
        0xcc, 0xcc, 0xcc, 0xcc, 0xcc, // ASM: int3 padding
        0x8b, 0x44, 0x24, 0x04, // ASM: mov eax, [esp+4]
        0x40, // ASM: inc eax
        0xc3, // ASM: ret
    ];
    let (text, r) = recorded(Arch::X86, &code);
    assert!(text.contains("return sub_401010(1);"), "{text}");
    assert!(r.lines.is_empty() && r.blocks.is_empty(), "{text}\n{r:?}");
}
