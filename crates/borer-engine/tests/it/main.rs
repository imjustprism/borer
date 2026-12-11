//! The engine's integration tests as one binary: every file here is a
//! module, so the engine is linked once for all of them instead of once
//! per file. `dogfood` and `bench` stay binaries of their own, since the
//! gate and the benchmark run them by name, and so does `hostile`, whose
//! counting allocator measures a process's whole heap.

#![expect(clippy::disallowed_methods, reason = "the tests read their own files")]
#[path = "../common/mod.rs"]
mod common;
#[path = "../common/decompiled.rs"]
mod decompiled;
#[path = "../common/drawn.rs"]
mod drawn;
#[path = "../common/elfgen.rs"]
mod elfgen;
#[path = "../common/fixture_pack.rs"]
mod fixture_pack;
#[path = "../common/gotos.rs"]
mod gotos;
#[path = "../common/machogen.rs"]
mod machogen;
mod minidump;
#[path = "../common/raw.rs"]
mod raw;

mod a32;
mod a32_decompile;
mod a32_emulate;
mod a32_lift;
mod a32_noreturn;
mod a32_tails;
mod a64;
mod a64_decompile;
mod a64_emulate;
mod a64_joins;
mod a64_lift;
mod abi;
mod analysis;
mod answer;
mod arguments;
mod asserts;
mod block_answer;
mod bounds;
mod bundle;
mod calls;
mod capabilities;
mod carve;
mod cfg;
mod clr;
mod clr_il;
mod com;
mod cpuid;
mod decoded;
mod decompile;
mod disasm_view;
mod discovery;
mod dwarf;
mod edit;
mod eh;
mod elf;
mod emptystr;
mod emulate_calls;
mod engine;
mod families;
mod find;
mod fixups;
mod float_results;
mod folds;
mod go;
mod groundtruth;
mod hashing;
mod hkey;
mod idioms;
mod indirect;
mod iocs;
mod layout;
mod libsig;
mod line_blocks;
mod linear;
mod listing;
mod lsda;
mod macho;
mod masked;
mod memo;
mod metadata;
mod negfields;
mod next;
mod noise;
mod objc;
mod offers;
mod opcodes;
mod packs;
mod param_types;
mod progress;
mod project;
mod protection;
mod protos;
mod rdtsc;
mod regression;
mod reloc;
mod replay_rows;
mod replayed;
mod returns;
mod riprel;
mod rv;
mod rv_decompile;
mod rv_emulate;
mod rv_lift;
mod script;
mod search;
mod search_form;
mod session;
mod shapes;
mod stated;
mod strings;
mod structure;
mod syscalls;
mod tells;
mod templates;
mod textcheck;
mod toolchain;
mod triage;
mod typelib;
mod types;
mod unchecked;
mod unit;
mod validate;
mod view;
mod view_lines;
mod view_peek;
mod view_said;
mod void_results;
mod wire_tables;
mod x86;
