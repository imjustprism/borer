//! Parsing a command line into a [`Query`]: the commands, their flags and
//! arguments, and the usage each prints when a word is wrong.

use anyhow::{Context as _, anyhow, bail};
use borer_engine::analysis::Analysis;
use borer_engine::layout::{self, Layout};
use borer_engine::program::Program;
use borer_engine::text::quoted;

use super::CLASS_ROWS;
use crate::params::{Detail, SearchKind};
use crate::state::env_pack_files;

/// Usage text printed by `help` and on argument errors.
pub(super) const USAGE: &str = "usage: borer <command> <binary> [args...]
commands:
  info <binary>                            summary: format, arch, sections, symbols
  functions <binary> [filter] [offset] [limit]  discovered functions (100 a page, max 300; \"\" for no filter)
  function <binary> <address|name>         one function's ranges, blocks and edges
  summary <binary> <address|name>          one-call function triage
  symbols <binary> [filter] [offset] [limit]  imports, exports and locals (50 a page, max 1000)
  hexdump <binary> <address|name> [length]  bytes at a virtual address or name, or at off:<n> in the file (default 64, max 4096)
  entropy <binary> [threshold]             high-entropy regions (default 7.2)
  search <binary> <pattern> [text] [offset]  AOB hex with ?? wildcards and 4? nibbles, or a substring; 500 a page
  fstrings <binary> <address|name>         string literals one function references, or the user strings a .NET method loads
  findstr <binary> <filter>                functions referencing a matching string
  disasm <binary> <address|name> [count]   disassemble at a virtual address or name, from the start of the instruction it is inside (default 32, max 256)
  disasmfn <binary> <address|name>         a whole function, block by block
  decompile <binary> <address|name> [skeleton|full] [offset] [limit]  structured pseudo-C (skeleton: flow and calls only); 300 lines a page, a limit past the last line for all
  class <binary> <class|method address>    class layout from its methods' field accesses
  fieldrefs <binary> <offset> [filter] [skip] [limit]  every instruction touching [reg+offset]; filter names the function (100 a page, max 500)
  vslot <binary> <slot> [filter] [limit]   classes whose virtual at a slot returns a constant (a wire id, a type tag); filter names the class (max 2000)
  index <binary>                           decompile every function once into the cache that grep reads
  grep <binary> <text> [filter] [offset] [limit]  pseudo-C lines containing the text program-wide, or matching it when written re:<expression> ((?i) inside ignores case); filter names the function (100 a page, max 500)
  schema <binary> <function|class>         the record a deserializer reads off its stream: fields, widths, nesting, repeats
  schemas <binary> <slot> [filter] [limit]  every class with a constant at a slot and the record it decodes: a protocol as one table (max 2000)
  encode <binary> <function|class>         what a serializer writes onto its stream: fields in wire order, widths, the object field each came from
  encodes <binary> <slot> [filter] [limit]  every class with a constant at a slot and what it encodes: the outbound protocol as one table (max 2000)
  senders <binary> <slot> [filter] [limit]  every class with a constant at a slot and the functions constructing it: who sends each command (max 2000)
  protocol <binary> <slot> [filter] [limit]  every class with a constant at a slot with its senders, its handler, what it encodes and what it decodes on one row (max 2000)
  hooks <binary> <slot> [filter] [limit]   every class with a constant at a slot with the addresses a binding hooks: encoder, decoder, handler, send call sites (max 2000)
  dispatchers <binary> [filter] [limit]    functions switching on an opcode read off a stream (jump table or compare chain) with two or more cases reading on from it; decompiles at most 4000 candidates (max 2000)
  opcodes <binary> <function> [filter] [limit]  one dispatcher's opcodes: each handler and the record it reads, the instruction reading the opcode, how the case is picked, what is unsure (max 2000)
  opsends <binary> [filter] [limit]        functions writing a constant opcode first and then fields through the same writer, with what they write after it; decompiles at most 4000 candidates (max 2000)
  shape <binary> <function> [limit]        every function running the same code over other operands, with the strings and data that differ (max 2000)
  messages <binary> [filter] [limit]       every class that registered a wire id, with its named fields and the functions testing for the id (max 200)
  about <binary> <name>                    everything known about one name from every table: attribute, class, message routes, wire, function
  snapshot <binary> <out>                  write the program's commands, packet layouts, attributes, message routes and ids by stable name to a file
  changes <binary> <snapshot>              what changed since a snapshot: commands, layouts, attributes, routes and ids added, removed or changed
  map <binary> [namespace] [limit]         the program's namespaces with their classes by role (pack [roles] lines, else role words in class names); a namespace lists its classes (max 5000)
  attrs <binary> [filter] [limit]          every typed attribute the program registers (a pack names the registrar): code, name, type, access, default, users; one exact match lists every user with the definition global (max 200)
  ports <binary> [filter] [limit]          every message every port accepts and the function it is dispatched to (a pack names the accept helpers); filter names the component or the message (max 5000)
  anchors <binary> <manifest>              re-derive every pinned fact in a manifest (field, vconst, function, encode, decode lines) and report held, moved, changed or gone; fails unless all held
  xrefs <binary> <address|name>            cross-references to an address
  cfg <binary> <address|name>              function control-flow graph (mermaid)
  callgraph <binary> <address|name> [callers|callees]  callgraph (mermaid, max 30); callers walks what reaches it
  strings <binary> [filter] [offset] [limit]    printable strings (100 a page, max 500; \"\" for no filter)
  crypto <binary>                          known crypto/hash constants
  hashes <binary>                          md5, sha256, imphash, authentihash and tlsh: what malware feeds are searched by
  sig <binary> <address|name>              the shortest byte signature matching the code once, its moving bytes wildcarded: pattern, code and mask
  yara <binary> <function>[,<function>...]  a YARA rule from the functions' signatures and the strings they reference
  names <binary> <ida|ghidra|binja|x64dbg> [out]  borer's names and comments as an IDAPython, Ghidra or Binary Ninja script or an x64dbg database
  diff <binary> <other>                    the functions another build changed, added or removed; a fingerprint sidecar as other is the earlier build, so the diff is what <binary> changed since
  addr <binary> <va|rva:<n>|off:<n>>       one place as virtual address, relative address, file offset and section; `function` names the function holding it
  encoded <binary> [filter]                base64 and hex strings that decode to text or a known file
  qt <binary>                              Qt classes from moc metadata: signals, slots, properties
  triage <binary>                          one call: what it is, what it hides, where to read
  taint <binary> <addr>[,reg]              follow a value forward: what carries it, what it reaches
  layout <binary> <addr>[,reg]             propose a struct from what a function does through a pointer
  why <binary> <address|name>              what is at an address, and where each fact came from
  solve <binary> <addr>[,aN]               find an argument value that changes the answer
  partial <binary> <address>               a counted loop comparing a few bits of a product: lattice, not more samples
  flat <binary> [address]                  functions whose control flow was flattened into a switch
  vm <binary> [address]                    find the VM dispatch loops, or describe one's handlers
  devirt <binary> <address>[,steps=N,...]  run a virtualized function and recover its virtual program; steps=N pushes past a long bootstrap
  unpack <binary> <address>[,steps=N] [out]  run the unpacker; with out, write the materialized image
  oracle <binary> <address|name>           run a checksum on the standard probe and name it
  emulate <binary> <spec>                  run code and read it back; spec: addr[,reg=v,aN=v,w<addr>=<hex>,stop=<addr>,steps=<n>,trace=<n>,origin=<v>,dump=<addr>:<len>]; aN is the decompiler's aN, a1 the first
  run <binary> <function>[,steps=N]/<input>[;<input>...]  call a function on typed inputs (each: comma-separated 5, -1, \"text\", hex:0102, out:16) and check its decompiled text gives the same
  blame <binary> <function>[,count=N][,steps=N]  the first text cleanup pass that breaks a function: the input it differs on and whether leaving it out alone repairs it
  certify <binary> <function>[,count=N][,steps=N]  how far a function's decompilation was checked: lifted blocks proved vs lift or tested, the text's agreement on checked inputs, and a grade; *[filter][,offset=N][,limit=N] grades a page of functions
  hidden <binary> [filter]                 strings the program generates instead of storing
  read <binary> <address|name> [kind] [count]  typed values (u8..u64, f32, f64, ptr, cstr, wstr; default 1, max 256); off:<n> reads by file offset
  fingerprint <binary> [out]               function fingerprints; with out, write the sidecar borer://diff reads
  doctor [offline]                         the local setup, one line each: version and commit, toolchain, symbol cache and server (offline skips the server), index cache, .mcp.json
  setup [--apply] [--replace|--remove]     register this binary as the MCP server borer with every agent client installed (Claude Code, Claude Desktop, Cursor, Windsurf, Devin Desktop, VS Code and Insiders, Gemini CLI, Antigravity, Codex CLI, Zed, OpenCode, pi, Copilot CLI, Grok Build, Cline, Roo Code, Kilo Code, Continue, Amp, Qwen Code, Kiro, Factory Droid, Kimi Code, Junie, Augment, Warp, LM Studio); an entry whose program is gone is replaced, --replace replaces any other, --remove takes borer out; a dry run that shows each file and entry unless --apply, which keeps a .bak of each file it changes
  update [--check]                         install the latest release over this binary, checked against its SHA256SUMS; --check only says whether one is out (a command line run at a terminal also checks once a day and says so on stderr; not under CI, and BORER_NO_UPDATE_CHECK=1 turns it off); with GH_TOKEN or GITHUB_TOKEN set, it asks GitHub's API as that token's user
  version                                  print the version (also --version, -V)
  tools                                    every MCP tool with its four annotation hints and what it touches (files, network, another process, the session), as JSON: the facts guard and registry entries are generated from
  fetch-pdb <binary> [server]              fetch the companion PDB the debug record names over https from a public symbol server (default msdl, or BORER_SYMBOL_SERVER) into the local cache, kept only if its guid+age match; reload to apply
  pack <file>                              read a pack and report its name, its keys by section and what borer does not read
  pack-keys                                every key a pack can set, with its default and meaning
  packs <binary>                           the packs borer knows and whether each loads for the binary: the named ones, and every pack-directory pack whose [match] lines all hold
  export <binary> [--c <out.c> [--library] [--records] [--only <addrs>]] [--h <out.h>] [--ct <out.ct>] [--rcnet <out.rcnet>] | --split <dir>  --c: every function, or the comma-separated entries after --only, as one C file: the includes, each type, prototype, table and global once at the top (the project's set_type structs and typed prototypes included), then every body leaves first; library functions (a signature named them) are left out unless --library; --records also writes <out>.records.jsonl beside it, one JSON line per definition after a format line naming the C file's length and FNV-1a hash (a records file whose check fails describes another export): its head's line in the C file, name, entry, each parameter and declared local with its type, position and home (a register, an offset from the canonical frame address, the stack pointer just before the call, or unknown), and each line's basic block with the block's instruction starts, addresses as 0x-hex strings; the format is docs/records.md; a function over 4096 basic blocks is written as a comment saying it was cut. --h, --ct, --rcnet: the mod SDK (vtable and RTTI classes with the fields their methods access, the project's set_type structs and typed globals, singletons, named globals and functions; typed prototypes are in --c) as a C++ header with offset asserts and image-relative addresses, a Cheat Engine table of the globals and their fields, a ReClass.NET project of the layouts; each guessed field says it is unsure; --split <dir> [--library] [--only <addrs>]: the C as one file per source file its asserts cite (src/, the rest in src/_unattributed.c, sharing src/_decls.h), the mod SDK as one header per class (include/, sharing include/_sdk.h), and MAP.tsv: each class's header, the source file most of its methods' asserts cite, the evidence and counts
  export-pack <binary> <name> [project] [all]the names a project file gave (and with all, the names borer recovered) as a pack that finds the same functions in another build by their first bytes
  sigmake <out> <name> <library>...         the functions of static libraries or objects (.lib, .obj, .a, .o, Rust .rlib) as a pack of signatures, the relocated bytes masked, that names them in any program linked with them; an <out> ending in .bsig is a compact set like the ones borer ships
  script <binary> <file> [args...]           run a Rhai script in a sandbox: it reads functions, strings, bytes and xrefs, prints, and proposes names and comments; --save <project> writes them for export-pack
  scenario <binary> <function> <a2=5,...>    decompile under assumptions: branches and switches on the fixed parameters fold and only the code that can run is written
  scenarios <binary> <function> <a2=0..32>   a scenario per value of one parameter (a range, or values joined by |), the ones that behave alike grouped with their calls and returns
  types <binary> [project] [filter] [offset] [limit]  user-defined types a project states and where each is applied (50 a page, max 500; \"\" for no filter)
  set-type <binary> <project> struct <name> [replace] [size] <off:name[:type]>...  define a struct in the project, or merge the fields by offset into the struct or the recovered class of that name (replace drops its other fields; a field without a type keeps the one it had); or set-type <binary> <project> enum <name> [size] <name:value>...; or set-type <binary> <project> typedef <name> <type>; or set-type <binary> <project> apply <address|name> <type>, so decompile names that global's fields or constants; an offset, a size and a value are 0x-hex or decimal
  verify <binary> [function|all] [limit] [seed]check the lifter against the emulator (arm64 code against the arm64 machine) block by block from seeded states; lists every register, stack slot, store and branch they disagree on and fails if any (default all, 2000 functions)
  verify <binary> <function|all> <limit> <seed> text  check the text's statements instead (x86 and x64 only): each block's, replayed under the lifter's witness, against the emulator from three seeded states; lists every claim the machine does not bear out and fails on any but lane roughness
  verify <binary> <function|all> <limit> <seed> mir  the same check as the first form, every lifted value read through MIR: lowered to width-explicit ops and run by the MIR evaluator
options:
  --pack <file>                            run the analysis with a pack (repeatable; BORER_PACKS lists more, for the MCP server too)
  --no-auto-packs                          load only the packs --pack and BORER_PACKS name, not the pack directories' (BORER_AUTO_PACKS=0 does the same)
  --no-pdb                                 do not apply the companion PDB the debug record names, where one is on disk
  --project <file>                         apply a project file's names, comments and types, as save_project writes it (refused when saved for another build)
  --arch <x86|x64|arm64>                   read the binary as raw code or a memory dump of that architecture, its headers unread
  --base <address>                         with --arch: where the file's first byte maps (default 0)
  --entry <address>                        with --arch: the entry (default the first executable byte)
  --regions <va@off:len[:rwx],...>         with --arch, instead of --base: map these parts of the file at these addresses (max 256)
no arguments starts the MCP stdio server";

/// A command word, by what it needs before it runs.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Command {
    /// `pack-keys`: every key a pack can set; no binary.
    PackKeys,
    /// `tools`: every MCP tool's safety facts as JSON; no binary.
    Tools,
    /// `pack <file>`: a pack's report for its author; no binary.
    Pack,
    /// `sigmake <out> <name> <library>...`: a signature pack from libraries; no binary.
    Sigmake,
    /// `packs <binary>`: which packs fit, before any is loaded.
    Packs,
    /// `doctor [offline]`: the local setup, one line per item; no binary.
    Doctor,
    /// `setup [--apply] [--replace|--remove]`: register this binary with
    /// the installed agent clients, or take it out; no binary.
    Setup,
    /// `update [--check]`: install the latest release over this binary; no binary.
    Update,
    /// `fetch-pdb <binary> [server]`: fetch the companion PDB the debug
    /// record names; no query.
    FetchPdb,
    /// Everything else: a query against the binary with the packs that fit it.
    Query(Query),
}

impl Command {
    /// Parses a command word.
    ///
    /// # Arguments
    ///
    /// * `word` - The first argument after the options.
    ///
    /// # Returns
    ///
    /// The command, or `None` when no command has that word.
    pub(super) fn parse(word: &str) -> Option<Self> {
        Some(match word {
            "pack-keys" => Self::PackKeys,
            "tools" => Self::Tools,
            "pack" => Self::Pack,
            "sigmake" => Self::Sigmake,
            "packs" => Self::Packs,
            "doctor" => Self::Doctor,
            "setup" => Self::Setup,
            "update" => Self::Update,
            "fetch-pdb" => Self::FetchPdb,
            query => Self::Query(Query::parse(query)?),
        })
    }

    /// The most arguments the command reads after its word, or after the
    /// binary for a query, as the usage text lists them.
    ///
    /// Some commands ignored what came after the arguments they read and
    /// others refused it, so `info x junk` answered as if `junk` were not
    /// there while `index x junk` was an error.
    ///
    /// # Returns
    ///
    /// The count, or `None` for a command that reads any number
    /// (`sigmake`, `script`, `set-type`).
    pub(super) fn most_args(self) -> Option<usize> {
        match self {
            Self::PackKeys | Self::Tools => Some(0),
            Self::Pack | Self::Packs | Self::Doctor | Self::Setup | Self::Update => Some(1),
            Self::FetchPdb => Some(2),
            Self::Sigmake => None,
            Self::Query(q) => q.most_args(),
        }
    }

    /// Whether the command reads a binary that `--arch`, `--base`,
    /// `--entry` and `--regions` could say how to map.
    pub(super) const fn maps_a_binary(self) -> bool {
        match self {
            Self::Query(_) | Self::Packs => true,
            Self::PackKeys
            | Self::Tools
            | Self::Pack
            | Self::Sigmake
            | Self::Doctor
            | Self::Setup
            | Self::Update
            | Self::FetchPdb => false,
        }
    }
}

/// A query against one binary, by its command word; the order is the usage text's.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Query {
    /// `info`: format, arch, sections, symbols.
    Info,
    /// `functions [filter] [offset] [limit]`: the discovered functions, a page at a time.
    Functions,
    /// `function <address|name>`: one function's ranges, blocks and edges.
    Function,
    /// `summary <address|name>`: one-call function triage.
    Summary,
    /// `symbols [filter] [offset] [limit]`: imports, exports and locals, a page at a time.
    Symbols,
    /// `hexdump <address|name> [length]`: bytes at a virtual address or name.
    Hexdump,
    /// `entropy [threshold]`: high-entropy regions.
    Entropy,
    /// `search <pattern> [text|bytes] [offset]`: AOB hex with `??` wildcards and `4?` nibbles, or a substring.
    Search,
    /// `fstrings <address|name>`: the string literals one function references.
    Fstrings,
    /// `findstr <filter>`: the functions referencing a matching string.
    Findstr,
    /// `disasm <address|name> [count]`: instructions at a virtual address or name.
    Disasm,
    /// `disasmfn <address|name>`: a whole function, block by block.
    Disasmfn,
    /// `decompile <address|name> [skeleton|full] [offset] [limit]`: structured
    /// pseudo-C, paged by line as the `decompile` tool pages it.
    Decompile,
    /// `class <class|method address>`: a class layout from its methods' field accesses.
    Class,
    /// `fieldrefs <offset> [filter] [skip] [limit]`: every instruction touching `[reg+offset]`.
    Fieldrefs,
    /// `vslot <slot> [filter] [limit]`: the classes whose virtual at a slot returns a constant.
    Vslot,
    /// `index`: decompile every function once into the cache `grep` reads.
    Index,
    /// `grep <text> [filter] [offset] [limit]`: pseudo-C lines containing the text program-wide.
    Grep,
    /// `shape <function> [limit]`: every function running the same code over other operands.
    Shape,
    /// `messages [filter] [limit]`: every class that registered a wire id.
    Messages,
    /// `about <name>`: everything known about one name from every table.
    About,
    /// `snapshot <out>`: the program's commands, layouts, attributes, routes and ids by stable name, to a file.
    Snapshot,
    /// `changes <snapshot>`: what changed since a snapshot.
    Changes,
    /// `map [namespace] [limit]`: the program's namespaces with their classes by role.
    Map,
    /// `attrs [filter] [limit]`: every typed attribute the program registers.
    Attrs,
    /// `ports [filter] [limit]`: every message every port accepts and its handler.
    Ports,
    /// `anchors <manifest>`: re-derive every pinned fact in a manifest; fails unless all held.
    Anchors,
    /// `xrefs <address|name>`: cross-references to an address.
    Xrefs,
    /// `cfg <address|name>`: a function's control-flow graph as mermaid.
    Cfg,
    /// `callgraph <address|name> [callers|callees]`: a callgraph as mermaid; a `callers` walk may start from an import or a data symbol, by what references it.
    Callgraph,
    /// `strings [filter] [offset] [limit]`: printable strings in both encodings, since an ASCII-only sweep misses every wide literal.
    Strings,
    /// `crypto`: known crypto and hash constants.
    Crypto,
    /// `qt`: Qt classes from moc metadata.
    Qt,
    /// `triage`: what it is, what it hides, where to read.
    Triage,
    /// `taint <addr>[,reg]`: follow a value forward.
    Taint,
    /// `layout <addr>[,reg]`: propose a struct from what a function does through a pointer.
    Layout,
    /// `why <address|name>`: what is at an address, and where each fact came from.
    Why,
    /// `solve <addr>[,aN]`: find an argument value that changes the answer.
    Solve,
    /// `partial <address>`: a counted loop comparing a few bits of a product.
    Partial,
    /// `flat [address]`: functions whose control flow was flattened into a switch.
    Flat,
    /// `vm [address]`: the VM dispatch loops found, or one loop's handlers.
    Vm,
    /// `devirt <address>[,steps=N,...]`: the virtual program a virtualized function runs.
    Devirt,
    /// `unpack <address>[,steps=N] [out]`: the unpacker's report, or with `out` the image it materialized written to a file, since a tool reads a file and an image inside one emulator run is only a report.
    Unpack,
    /// `oracle <address|name>`: run a checksum on the standard probe and name it.
    Oracle,
    /// `emulate <spec>`: run code and read it back.
    Emulate,
    /// `run <function>/<inputs>`: call a function on typed inputs and check its text on them.
    Run,
    /// `hidden [filter]`: strings the program generates instead of storing.
    Hidden,
    /// `read <address|name> [kind] [count]`: typed values.
    Read,
    /// `export [--c <out.c> [--library] [--only <addrs>]] [--h|--ct|--rcnet <out>] | --split <dir>`: those functions, or every one, as one C file, leaves first; the mod SDK as a C++ header, Cheat Engine table or ReClass.NET project; or both split per source file and per class.
    Export,
    /// `export-pack <name> [project] [all]`: the names a project file gave as a pack that finds the same functions in another build.
    ExportPack,
    /// `script <file> [args...]`: run a Rhai script in a sandbox; `--save <project>` writes its names and comments.
    Script,
    /// `scenario <function> <a2=5,...>`: decompile under assumptions.
    Scenario,
    /// `scenarios <function> <a2=0..32>`: a scenario per value of one parameter.
    Scenarios,
    /// `types [project] [filter] [offset] [limit]`: the user types a project states, and where each is applied.
    Types,
    /// `set-type <project> struct <name> [replace] [size] <off:name[:type]>... | enum <name> [size] <name:value>... | typedef <name> <type> | apply <address|name> <type>`: define or apply a user type, or state fields of a struct or a class, written to the project.
    SetType,
    /// The commands [`super::extras`] runs: `hashes`, `sig`, `yara`,
    /// `names`, `diff`, `addr` and `encoded`.
    Extra(super::extras::Extra),
    /// The commands [`super::wire`] runs: the record a decoder reads and an
    /// encoder writes, per message class or per opcode, and who sends each.
    Wire(super::wire::Wire),
    /// `verify [function|all] [limit] [seed] [text|mir]`: check the lifter, or with `text` the text's statements, against the emulator, with `mir` reading the lifted values through MIR; fails on any disagreement.
    Verify,
}

impl Query {
    /// Parses a query's command word.
    ///
    /// # Arguments
    ///
    /// * `word` - The command word.
    ///
    /// # Returns
    ///
    /// The query, or `None` when no query has that word.
    pub(super) fn parse(word: &str) -> Option<Self> {
        Some(match word {
            "info" => Self::Info,
            "functions" => Self::Functions,
            "function" => Self::Function,
            "summary" => Self::Summary,
            "symbols" => Self::Symbols,
            "hexdump" => Self::Hexdump,
            "entropy" => Self::Entropy,
            "search" => Self::Search,
            "fstrings" => Self::Fstrings,
            "findstr" => Self::Findstr,
            "disasm" => Self::Disasm,
            "disasmfn" => Self::Disasmfn,
            "decompile" => Self::Decompile,
            "class" => Self::Class,
            "fieldrefs" => Self::Fieldrefs,
            "vslot" => Self::Vslot,
            "index" => Self::Index,
            "grep" => Self::Grep,
            "shape" => Self::Shape,
            "messages" => Self::Messages,
            "about" => Self::About,
            "snapshot" => Self::Snapshot,
            "changes" => Self::Changes,
            "map" => Self::Map,
            "attrs" => Self::Attrs,
            "ports" => Self::Ports,
            "anchors" => Self::Anchors,
            "xrefs" => Self::Xrefs,
            "cfg" => Self::Cfg,
            "callgraph" => Self::Callgraph,
            "strings" => Self::Strings,
            "crypto" => Self::Crypto,
            "qt" => Self::Qt,
            "triage" => Self::Triage,
            "taint" => Self::Taint,
            "layout" => Self::Layout,
            "why" => Self::Why,
            "solve" => Self::Solve,
            "partial" => Self::Partial,
            "flat" => Self::Flat,
            "vm" => Self::Vm,
            "devirt" => Self::Devirt,
            "unpack" => Self::Unpack,
            "oracle" => Self::Oracle,
            "emulate" => Self::Emulate,
            "run" => Self::Run,
            "hidden" => Self::Hidden,
            "read" => Self::Read,
            "export" => Self::Export,
            "export-pack" => Self::ExportPack,
            "script" => Self::Script,
            "scenario" => Self::Scenario,
            "scenarios" => Self::Scenarios,
            "types" => Self::Types,
            "set-type" => Self::SetType,
            "verify" => Self::Verify,
            other => super::wire::Wire::parse(other)
                .map(Self::Wire)
                .or_else(|| super::extras::Extra::parse(other).map(Self::Extra))?,
        })
    }

    /// The most arguments the query reads after the binary, as the usage
    /// text lists them ([`Command::most_args`]).
    ///
    /// # Returns
    ///
    /// The count, or `None` for a query that reads any number.
    pub(super) fn most_args(self) -> Option<usize> {
        Some(match self {
            Self::Info | Self::Index | Self::Crypto | Self::Qt | Self::Triage => 0,
            Self::Extra(extra) => extra.most_args(),
            Self::Wire(cmd) => cmd.most_args(),
            Self::Function
            | Self::Summary
            | Self::Entropy
            | Self::Fstrings
            | Self::Findstr
            | Self::Disasmfn
            | Self::Class
            | Self::About
            | Self::Snapshot
            | Self::Changes
            | Self::Anchors
            | Self::Xrefs
            | Self::Cfg
            | Self::Taint
            | Self::Layout
            | Self::Why
            | Self::Solve
            | Self::Partial
            | Self::Flat
            | Self::Vm
            | Self::Devirt
            | Self::Oracle
            | Self::Emulate
            | Self::Run
            | Self::Hidden => 1,
            Self::Hexdump
            | Self::Disasm
            | Self::Shape
            | Self::Messages
            | Self::Map
            | Self::Attrs
            | Self::Ports
            | Self::Callgraph
            | Self::Unpack
            | Self::Scenario
            | Self::Scenarios => 2,
            Self::Functions
            | Self::Search
            | Self::Vslot
            | Self::Strings
            | Self::Symbols
            | Self::Read
            | Self::ExportPack => 3,
            Self::Export => 11,
            Self::Decompile | Self::Fieldrefs | Self::Grep | Self::Types | Self::Verify => 4,
            Self::Script | Self::SetType => return None,
        })
    }

    /// Returns the index of the first argument whose words beginning `--`
    /// the query's own parser reads, the command being argument 0.
    ///
    /// Each query answers here, so one whose parser reads a flag cannot be
    /// left out: the option filter refused `export --split` while a list
    /// apart from the parser lacked it.
    ///
    /// # Returns
    ///
    /// `None` for a query that reads no word beginning `--`.
    pub(super) const fn own_flags_from(self) -> Option<usize> {
        match self {
            Self::Export => Some(2),
            Self::Script => Some(3),
            Self::Info
            | Self::Functions
            | Self::Function
            | Self::Summary
            | Self::Symbols
            | Self::Hexdump
            | Self::Entropy
            | Self::Search
            | Self::Fstrings
            | Self::Findstr
            | Self::Disasm
            | Self::Disasmfn
            | Self::Decompile
            | Self::Class
            | Self::Fieldrefs
            | Self::Vslot
            | Self::Index
            | Self::Grep
            | Self::Shape
            | Self::Messages
            | Self::About
            | Self::Snapshot
            | Self::Changes
            | Self::Map
            | Self::Attrs
            | Self::Ports
            | Self::Anchors
            | Self::Xrefs
            | Self::Cfg
            | Self::Callgraph
            | Self::Strings
            | Self::Crypto
            | Self::Qt
            | Self::Triage
            | Self::Taint
            | Self::Layout
            | Self::Why
            | Self::Solve
            | Self::Partial
            | Self::Flat
            | Self::Vm
            | Self::Devirt
            | Self::Unpack
            | Self::Oracle
            | Self::Emulate
            | Self::Run
            | Self::Hidden
            | Self::Read
            | Self::ExportPack
            | Self::Scenario
            | Self::Scenarios
            | Self::Types
            | Self::SetType
            | Self::Extra(_)
            | Self::Wire(_)
            | Self::Verify => None,
        }
    }
}

/// Which way `callgraph` walks.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub(super) enum Direction {
    /// What the function calls.
    #[default]
    Callees,
    /// What reaches the function.
    Callers,
}

impl Direction {
    /// Parses `callgraph`'s direction word.
    ///
    /// # Arguments
    ///
    /// * `word` - `callers`, `callees` or nothing.
    ///
    /// # Errors
    ///
    /// For any other word.
    pub(super) fn parse(word: Option<&str>) -> anyhow::Result<Self> {
        match word {
            None | Some("callees") => Ok(Self::Callees),
            Some("callers") => Ok(Self::Callers),
            Some(other) => bail!(
                "unknown direction {}: use callers, callees, or nothing",
                quoted(other)
            ),
        }
    }
}

/// Parses `decompile`'s detail word into the server's [`Detail`].
///
/// # Arguments
///
/// * `word` - `skeleton`, `full` or nothing.
///
/// # Errors
///
/// For any other word.
pub(super) fn detail(word: Option<&str>) -> anyhow::Result<Detail> {
    match word {
        None | Some("full") => Ok(Detail::Full),
        Some("skeleton") => Ok(Detail::Skeleton),
        Some(other) => bail!(
            "unknown detail {}: use skeleton, full, or nothing",
            quoted(other)
        ),
    }
}

/// Reads `decompile`'s words after the function: an optional detail word,
/// then the line to start from and the lines to show, as the `decompile`
/// tool's `offset` and `limit` page.
///
/// A word that is a number opens the page, so `decompile <binary> f 300`
/// reads the second page; an empty word is the default.
///
/// # Arguments
///
/// * `words` - The arguments after the function.
///
/// # Returns
///
/// The detail, the offset and the limit; zero for the limit is every line.
///
/// # Errors
///
/// For a first word that is neither a detail word nor a number, or an
/// offset or limit that is not a number.
pub(super) fn decompile_args(
    words: &[String],
) -> anyhow::Result<(Detail, Option<u32>, Option<u32>)> {
    let paging = |w: &String| w.is_empty() || w.parse::<u32>().is_ok();
    let (detail, page) = match words.split_first() {
        Some((first, rest)) if !paging(first) => (detail(Some(first))?, rest),
        Some(_) | None => (Detail::Full, words),
    };
    let number = |i: usize, what: &str| -> anyhow::Result<Option<u32>> {
        page.get(i)
            .filter(|w| !w.is_empty())
            .map(|w| {
                w.parse::<u32>()
                    .map_err(|_| anyhow!("decompile {what} {} is not a number", quoted(w)))
            })
            .transpose()
    };
    Ok((detail, number(0, "offset")?, number(1, "limit")?))
}

/// Reads `search`'s words after the pattern: `text`, `bytes` or a page
/// offset, in any order.
///
/// `bytes` names the default and does not undo a `text` beside it; the
/// first number is the offset.
///
/// # Arguments
///
/// * `words` - The arguments after the pattern.
///
/// # Returns
///
/// What to search for, and where the page starts.
///
/// # Errors
///
/// For a word that is none of the three.
pub(super) fn search_args(words: &[String]) -> anyhow::Result<(SearchKind, usize)> {
    let mut kind = SearchKind::Bytes;
    let mut offset = None;
    for word in words {
        match word.as_str() {
            "text" => kind = SearchKind::Text,
            "bytes" => {}
            other => match other.parse::<usize>() {
                Ok(n) => {
                    offset.get_or_insert(n);
                }
                Err(_) => bail!(
                    "search takes `text`, `bytes` or a page offset after the pattern, not {}",
                    quoted(other)
                ),
            },
        }
    }
    Ok((kind, offset.unwrap_or(0)))
}

/// Returns a positional argument.
///
/// # Arguments
///
/// * `args` - The command line, the command first and the binary second.
/// * `i` - The argument's index; a command's first argument is 2.
/// * `missing` - The error when the line is shorter, `<command> needs <what>`.
///
/// # Errors
///
/// With `missing`, when the line has no argument `i`.
pub(super) fn arg<'a>(
    args: &'a [String],
    i: usize,
    missing: &'static str,
) -> anyhow::Result<&'a str> {
    args.get(i).map(String::as_str).context(missing)
}

/// Reads an optional numeric argument.
///
/// # Arguments
///
/// * `args` - The command line.
/// * `i` - The argument's index.
/// * `default` - The value when the line is shorter.
/// * `what` - The argument as the message names it, `<command> <argument>`.
///
/// # Errors
///
/// When the argument is not a number, naming it: the parser's own
/// `invalid digit found in string` did not say which argument it meant.
pub(super) fn num_arg<T: std::str::FromStr>(
    args: &[String],
    i: usize,
    default: T,
    what: &str,
) -> anyhow::Result<T> {
    args.get(i).map_or(Ok(default), |s| {
        s.parse()
            .map_err(|_| anyhow::anyhow!("{what} {} is not a number", quoted(s)))
    })
}

/// Returns a positional argument that names a file, refusing an empty one.
///
/// An empty path reached the file system, whose message did not say the
/// path was empty.
///
/// # Arguments
///
/// * `args` - The command line.
/// * `i` - The argument's index.
/// * `missing` - The error when the line is shorter, `<command> needs <what>`.
///
/// # Errors
///
/// With `missing`, when the line has no argument `i` or it is empty.
pub(super) fn path_arg<'a>(
    args: &'a [String],
    i: usize,
    missing: &'static str,
) -> anyhow::Result<&'a str> {
    let path = arg(args, i, missing)?;
    if path.is_empty() {
        bail!("{missing}; the path is empty");
    }
    Ok(path)
}

/// What `export` was asked to write.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct ExportArgs<'a> {
    /// The C file of every function, from `--c`.
    pub(super) c: Option<&'a str>,
    /// The mod files, from `--h`, `--ct` and `--rcnet`, in the order given.
    pub(super) mods: Vec<(borer::export::ModFile, &'a str)>,
    /// Whether library code goes into the C file (`--library`).
    pub(super) library: borer_engine::analysis::decompile::export::Library,
    /// Whether each definition's record goes beside the C file
    /// (`--records`).
    pub(super) records: borer_engine::analysis::decompile::export::Records,
    /// The entries `--only` names; `None` writes every function.
    pub(super) only: Option<Vec<u64>>,
    /// The directory `--split` writes one C file per source file and one
    /// header per class into.
    pub(super) split: Option<&'a str>,
}

/// Reads `export`'s arguments after the binary.
///
/// They are `--c <out.c>` with `--library` to write library code too and
/// `--only <addrs>` to write those entries, and the mod files
/// `--h <out.h>`, `--ct <out.ct>` and `--rcnet <out.rcnet>`; or
/// `--split <dir>` alone, with `--library` and `--only`.
///
/// # Arguments
///
/// * `args` - The command line, the command first and the binary second.
///
/// # Returns
///
/// The files to write and how.
///
/// # Errors
///
/// When no file is named, a file flag has no path after it, `--library`
/// or `--only` comes without `--c`, `--only` has no address, an address
/// does not parse, a word is none of these, a flag is given twice, two
/// flags name one file, or `--split` comes with another file.
pub(super) fn export_args(args: &[String]) -> anyhow::Result<ExportArgs<'_>> {
    use borer::export::ModFile;
    use borer_engine::analysis::decompile::export::{Library, Records};
    let mut out = ExportArgs {
        c: None,
        mods: Vec::new(),
        library: Library::Skip,
        records: Records::Skip,
        only: None,
        split: None,
    };
    let mut rest = args.iter().skip(2);
    let mut given = std::collections::BTreeSet::new();
    while let Some(word) = rest.next() {
        let flag = word.as_str();
        if !given.insert(flag) {
            bail!("{flag} is given twice");
        }
        if let Some((kind, _)) = ModFile::ALL
            .iter()
            .find(|(_, ext)| flag.strip_prefix("--") == Some(ext))
        {
            out.mods.push((*kind, file_after(rest.next(), flag)?));
            continue;
        }
        match flag {
            "--library" => out.library = Library::Include,
            "--records" => out.records = Records::Write,
            "--only" => out.only = Some(only_addrs(rest.next())?),
            "--c" => out.c = Some(file_after(rest.next(), flag)?),
            "--split" => out.split = Some(file_after(rest.next(), flag)?),
            other => bail!(
                "export takes --c <out.c> (with --library, --records and --only <addrs>), --h <out.h>, --ct <out.ct>, --rcnet <out.rcnet> and --split <dir>, not {}",
                quoted(other)
            ),
        }
    }
    if out.split.is_some() {
        if out.c.is_some() || !out.mods.is_empty() {
            bail!("--split writes the C files and the headers itself; name no other file with it");
        }
        if out.records == Records::Write {
            bail!("--records writes beside one C file; use it with --c <out.c>, not --split");
        }
        return Ok(out);
    }
    if out.c.is_none() {
        if out.mods.is_empty() {
            bail!(
                "export needs --c <out.c>, --h <out.h>, --ct <out.ct>, --rcnet <out.rcnet> or --split <dir>"
            );
        }
        if out.only.is_some() || out.library == Library::Include || out.records == Records::Write {
            bail!(
                "--library, --records and --only choose what --c writes; name --c <out.c> with them"
            );
        }
    }
    let mut seen = std::collections::BTreeSet::new();
    for path in out.c.iter().chain(out.mods.iter().map(|(_, path)| path)) {
        if !seen.insert(path.to_lowercase()) {
            bail!(
                "{} is named twice; give each file its own path",
                quoted(path)
            );
        }
    }
    Ok(out)
}

/// Reads the path after a file flag.
///
/// # Arguments
///
/// * `path` - The word after the flag, if any.
/// * `flag` - The flag, for the error.
///
/// # Errors
///
/// When the word is missing, empty, or another flag (a file named like one
/// is written `./--name`).
fn file_after<'a>(path: Option<&'a String>, flag: &str) -> anyhow::Result<&'a str> {
    path.filter(|p| !p.is_empty() && !p.starts_with("--"))
        .map(String::as_str)
        .with_context(|| format!("{flag} needs the file to write"))
}

/// Reads the addresses after `--only`.
///
/// # Arguments
///
/// * `list` - The comma-separated addresses, when the flag has a word
///   after it.
///
/// # Returns
///
/// The addresses, in the order given.
///
/// # Errors
///
/// When the word is missing or empty, or one address does not parse.
fn only_addrs(list: Option<&String>) -> anyhow::Result<Vec<u64>> {
    use borer_engine::analysis::parse_addr;
    let list = list
        .filter(|text| !text.is_empty())
        .context("--only needs addresses")?;
    let mut addrs = Vec::new();
    for part in list.split(',') {
        let addr = parse_addr(part)
            .with_context(|| format!("--only address {} is not a number", quoted(part)))?;
        addrs.push(addr);
    }
    if addrs.is_empty() {
        bail!("--only needs addresses");
    }
    Ok(addrs)
}

/// Reads a CLI listing's `[limit]` argument.
///
/// # Arguments
///
/// * `args` - The command line.
/// * `at` - Index of the limit argument.
/// * `default` - Rows when no limit is given.
/// * `max` - The cap on the limit.
///
/// # Errors
///
/// When the argument is not a number, or zero.
pub(super) fn cli_limit(
    args: &[String],
    at: usize,
    default: usize,
    max: usize,
) -> anyhow::Result<usize> {
    let limit = match args.get(at).filter(|l| !l.is_empty()) {
        Some(l) => l
            .parse::<usize>()
            .with_context(|| format!("limit {} is not a number", quoted(l)))?,
        None => default,
    };
    if limit == 0 {
        bail!("limit must be at least 1");
    }
    Ok(limit.min(max))
}

/// Reads a CLI listing's `[offset] [limit]` arguments.
///
/// The MCP tools page; the CLI printed the first hundred and stopped, so
/// a filter with more matches could not be read to the end from a shell.
///
/// # Arguments
///
/// * `args` - The command line.
/// * `at` - Index of the offset argument; the limit follows it.
/// * `default` - Rows when no limit is given.
/// * `max` - The cap on the limit.
///
/// # Errors
///
/// When either argument is not a number, or the limit is zero.
pub(super) fn cli_page(
    args: &[String],
    at: usize,
    default: usize,
    max: usize,
) -> anyhow::Result<(usize, usize)> {
    let offset = match args.get(at).filter(|o| !o.is_empty()) {
        Some(o) => o
            .parse::<usize>()
            .with_context(|| format!("offset {} is not a number", quoted(o)))?,
        None => 0,
    };
    Ok((offset, cli_limit(args, at + 1, default, max)?))
}

/// Reads a catalog's `[filter] [limit]` arguments, the two after the binary.
///
/// # Arguments
///
/// * `args` - The command line.
/// * `max` - The cap on the limit, and the limit when none is given.
///
/// # Errors
///
/// When the limit is not a number, or zero.
pub(super) fn filter_limit(args: &[String], max: usize) -> anyhow::Result<(&str, usize)> {
    Ok((
        args.get(2).map_or("", String::as_str),
        cli_limit(args, 3, max, max)?,
    ))
}

/// The arguments of the commands that read a constant off a vtable slot:
/// `<slot> [filter] [limit]`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(super) struct SlotQuery<'a> {
    /// The zero-based vtable slot.
    pub(super) slot: usize,
    /// A substring of the class name; empty keeps every class.
    pub(super) filter: &'a str,
    /// Rows at most, 1 to [`CLASS_ROWS`].
    pub(super) limit: usize,
}

impl<'a> SlotQuery<'a> {
    /// Reads the arguments after the binary.
    ///
    /// # Arguments
    ///
    /// * `args` - The command line.
    /// * `missing` - The error when no slot is given.
    ///
    /// # Errors
    ///
    /// When the slot is missing or not a number, or the limit is not a
    /// number or zero.
    pub(super) fn parse(args: &'a [String], missing: &'static str) -> anyhow::Result<Self> {
        let slot = arg(args, 2, missing)?
            .parse()
            .context("the slot is a zero-based index")?;
        Ok(Self {
            slot,
            filter: args.get(3).map_or("", String::as_str),
            limit: cli_limit(args, 4, CLASS_ROWS, CLASS_ROWS)?,
        })
    }
}

/// Returns the entry of the discovered function containing an address.
///
/// # Arguments
///
/// * `p` - The loaded program.
/// * `a` - The analysis.
/// * `va` - The address.
///
/// # Errors
///
/// When no discovered function contains `va`, saying so of an import's
/// slot ([`borer_engine::analysis::function_entry`]).
pub(super) fn entry_at(p: &Program, a: &Analysis, va: u64) -> anyhow::Result<u64> {
    borer_engine::analysis::function_entry(p, a, va).map_err(anyhow::Error::msg)
}

/// Returns the usage lines of one command: every line that opens with its
/// name, as `help <cmd>` and `<cmd> --help` print it.
///
/// # Arguments
///
/// * `usage` - The whole usage text.
/// * `cmd` - The command's name.
///
/// # Returns
///
/// The lines under a `usage:` header, or `None` when no line names the command.
pub(super) fn command_usage(usage: &str, cmd: &str) -> Option<String> {
    let lines: Vec<&str> = usage
        .lines()
        .filter(|l| {
            l.strip_prefix("  ")
                .is_some_and(|rest| rest.split_whitespace().next() == Some(cmd))
        })
        .collect();
    (!lines.is_empty()).then(|| format!("usage:\n{}", lines.join("\n")))
}

/// Splits `--pack <file>`, `--pack=<file>`, `--no-auto-packs` and
/// `--no-pdb` out of a command line.
///
/// # Arguments
///
/// * `args` - The command line after the program name.
///
/// # Returns
///
/// The other arguments in order, and how the binary loads: the pack files
/// (`BORER_PACKS`'s first, then the command line's), whether the pack
/// directories' packs may load by themselves, and whether a companion PDB
/// may apply; no raw layout, which the layout flags set.
///
/// # Errors
///
/// When `--pack` ends the line with no file after it.
pub(super) fn split_pack_args(
    args: &[String],
) -> anyhow::Result<(Vec<String>, super::session::Loading)> {
    let mut rest = Vec::with_capacity(args.len());
    let mut files = env_pack_files();
    let mut auto = borer::packs::auto_enabled();
    let mut pdb = true;
    let mut it = args.iter();
    while let Some(a) = it.next() {
        if a == "--no-pdb" {
            pdb = false;
        } else if a == "--no-auto-packs" {
            auto = false;
        } else if a == "--pack" {
            let file = it
                .next()
                .ok_or_else(|| anyhow::anyhow!("--pack needs a file"))?;
            files.push(file.clone());
        } else if let Some(file) = a.strip_prefix("--pack=") {
            files.push(file.to_owned());
        } else {
            rest.push(a.clone());
        }
    }
    let load = super::session::Loading {
        pack_files: files,
        pdb,
        layout: None,
        auto,
    };
    Ok((rest, load))
}

/// The raw layout and project flags of a command line, as given.
#[derive(Debug, Default)]
pub(super) struct RawFlags {
    /// `--arch`: the architecture the bytes map as.
    pub(super) arch: Option<String>,
    /// `--base`: where the whole file maps.
    pub(super) base: Option<String>,
    /// `--entry`: the entry address.
    pub(super) entry: Option<String>,
    /// `--regions`: the parts of the file mapped instead of the whole.
    pub(super) regions: Option<String>,
    /// `--project`: the project file whose names, comments and types a
    /// query applies, as `save_project` writes it.
    pub(super) project: Option<String>,
}

impl RawFlags {
    /// Takes the layout flags (`--arch`, `--base`, `--entry`,
    /// `--regions`) and `--project`, each `--flag value` or
    /// `--flag=value`, out of a command line.
    ///
    /// # Arguments
    ///
    /// * `args` - The command line after the program name.
    ///
    /// # Returns
    ///
    /// The other arguments in order, and the flags.
    ///
    /// # Errors
    ///
    /// When a flag ends the line with no value after it, or is given twice.
    pub(super) fn split(args: &[String]) -> anyhow::Result<(Vec<String>, RawFlags)> {
        let mut rest = Vec::with_capacity(args.len());
        let mut raw = RawFlags::default();
        let mut it = args.iter();
        while let Some(a) = it.next() {
            let (flag, inline) = a
                .split_once('=')
                .map_or((a.as_str(), None), |(f, v)| (f, Some(v)));
            let Some(slot) = raw.slot(flag) else {
                rest.push(a.clone());
                continue;
            };
            let value = match inline {
                Some(v) => v.to_owned(),
                None => it
                    .next()
                    .with_context(|| format!("{flag} needs a value"))?
                    .clone(),
            };
            if slot.replace(value).is_some() {
                bail!("{flag} is given twice");
            }
        }
        Ok((rest, raw))
    }

    /// Returns where a layout or project flag's value goes.
    ///
    /// # Arguments
    ///
    /// * `flag` - The flag as typed, before any `=`.
    ///
    /// # Returns
    ///
    /// The flag's slot, or `None` when the word is neither.
    pub(super) fn slot(&mut self, flag: &str) -> Option<&mut Option<String>> {
        match flag {
            "--arch" => Some(&mut self.arch),
            "--base" => Some(&mut self.base),
            "--entry" => Some(&mut self.entry),
            "--regions" => Some(&mut self.regions),
            "--project" => Some(&mut self.project),
            _ => None,
        }
    }

    /// Reads the layout the flags state.
    ///
    /// # Returns
    ///
    /// `None` when no layout flag was given.
    ///
    /// # Errors
    ///
    /// As [`layout::parse_arch`] and [`Layout::parse`].
    pub(super) fn layout(&self) -> anyhow::Result<Option<Layout>> {
        let arch = self.arch.as_deref().map(layout::parse_arch).transpose()?;
        Layout::parse(
            arch,
            self.base.as_deref(),
            self.entry.as_deref(),
            self.regions.as_deref(),
        )
    }
}

/// The refusal of a word that names no command: an option borer does not
/// know when it opens with a dash, else a command.
///
/// The whole usage text came with it, 4 KB of it, and a word in the
/// command's place was first loaded as the binary, so `--bogus info x`
/// said the file `info` was not there.
///
/// # Arguments
///
/// * `word` - The word.
pub(super) fn unknown_word(word: &str) -> String {
    if word.starts_with('-') {
        format!(
            "unknown option {}; the options are --pack <file>, --no-auto-packs and --no-pdb",
            quoted(word)
        )
    } else {
        format!(
            "unknown command {}; `borer help` lists the commands",
            quoted(word)
        )
    }
}

/// Refuses a word beginning `--` that a query does not read, before its
/// binary loads.
///
/// The options [`split_pack_args`] takes off the line and `--help` are gone
/// by then. The words from [`Query::own_flags_from`] on are the query's own
/// parser's, and every other word beginning `--` is refused;
/// `export`'s are read by [`export_args`] here, so no second list of its
/// flags can miss one: such a list lacked `--split`, and the usage line
/// `export <binary> --split <dir>` was refused.
///
/// # Arguments
///
/// * `q` - The query.
/// * `args` - The command line, the command first and the binary second.
///
/// # Errors
///
/// For a word beginning `--` the query does not read, one in the binary's
/// place of a query that reads its own (the binary is missing), or
/// `export`'s arguments after its binary as [`export_args`] refuses them.
pub(super) fn refuse_unknown_options(q: Query, args: &[String]) -> anyhow::Result<()> {
    if let Some((at, flag)) = args
        .iter()
        .enumerate()
        .take(q.own_flags_from().unwrap_or(usize::MAX))
        .skip(1)
        .find(|(_, a)| a.starts_with("--"))
    {
        if at == 1 && q.own_flags_from().is_some() {
            let word = args.first().map_or("", String::as_str);
            bail!(
                "{word} needs a binary path before {}\n{}",
                quoted(flag),
                command_usage(USAGE, word).unwrap_or_default()
            );
        }
        bail!("{}", unknown_word(flag));
    }
    if q == Query::Export && args.len() > 1 {
        export_args(args)?;
    }
    Ok(())
}
