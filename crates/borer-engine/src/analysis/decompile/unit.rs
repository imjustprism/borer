//! Translation-unit closure: every name a function's text uses, declared
//! in the text.
//!
//! A decompilation a reader compiles is a translation unit, not a lone
//! function. Its body calls other functions, indexes tables of them and
//! calls runtime helpers, and each of those names needs a declaration
//! before the body for the text to mean what the binary does. The closure
//! adds them after the header comments as CIR items ([`cir::Item`]), each
//! name once, in a fixed order:
//!
//! - a definition for each C library type name or debug information
//!   typedef the text or its signature spells (`FILE`, `uLong`), a
//!   `#define` for each constant it names (`SIGALRM`), and an `extern`
//!   for each C library data object it reads (`stderr`, `optind`), from
//!   the type library ([`crate::analysis::typelib::data_type`]);
//! - a prototype, `extern uint64_t h_is_odd(uint64_t);`, for each function
//!   the binary exports, from its ABI facts alone
//!   ([`prototype`](abi::function::prototype)), so two functions that call
//!   each other declare each other in either order; a runtime helper's
//!   prototype from the runtime table ([`crate::analysis::runtime`]); and the C library's
//!   declaration of a function or import it names, when the type library
//!   states it in C's own types;
//! - the body of each small leaf function the binary does not export, as
//!   a `static inline` definition on one line, within [`BODIES_MAX`]
//!   bodies of [`BODY_MAX`] bytes: nothing outside the unit defines them,
//!   and a body that names nothing but its own parameters and locals
//!   needs nothing more declared;
//! - each table of function addresses the text indexes in read-only data,
//!   an array of function designators initialized from the image.
//!
//! A name a call passes another argument count than its declaration
//! states stays undeclared in a function's own text: the declaration
//! would refuse the text rather than describe it. The whole-file export
//! declares such a callee by its own signature all the same and says in a
//! `// warn:` line how the text disagrees ([`own_prototype`]).

use super::*;
use crate::fxmap::FxHashSet;
use crate::program::SymbolKind;
use cir::{CTy, Item, Name, Proto};
use helper::Helper;
use std::sync::Arc;

/// Most bytes a function's body may take on its one line to be defined in
/// a unit that calls it.
const BODY_MAX: usize = 240;

/// Bytes a kept definition ([`definition`]) is charged in the memo.
///
/// A bound on its prototype and statement tree, which a body of at most
/// [`BODY_MAX`] bytes of text keeps to a dozen statements or so. The memo
/// lets results go by weight, so a bound that is too high only lets go
/// sooner.
const DEFINITION_WEIGHT: usize = 8 * 1024;

/// Most function bodies one unit defines.
const BODIES_MAX: usize = 8;

/// Most instructions a function may have for a unit to try defining it.
const BODY_INSTRUCTIONS_MAX: usize = 32;

/// The C keywords and constants a defined body may use besides its types.
pub(super) const C_WORDS: [&str; 16] = [
    "if", "else", "while", "for", "do", "switch", "case", "default", "break", "continue", "return",
    "goto", "sizeof", "nullptr", "true", "false",
];

/// The functions the C standard library's headers declare, separated by
/// spaces: a name a reader's compiler already knows with its own type.
const LIBC: &str = "\
     abort abs acos acosf acosh acosl asctime asin asinf asinh asinl assert atan atan2 atan2f \
     atanf atanh atanl atexit atof atoi atol atoll bsearch btowc cabs calloc cbrt ceil ceilf \
     ceill clearerr clock copysign cos cosf cosh coshf cosl ctime difftime div erf erfc exit \
     exp exp2 expf expl expm1 fabs fabsf fabsl fclose fdim feof ferror fflush fgetc fgetpos \
     fgets fgetwc fgetws floor floorf floorl fma fmax fmaxf fmin fminf fmod fmodf fmodl fopen \
     fprintf fputc fputs fputwc fputws fread free freopen frexp fscanf fseek fsetpos ftell \
     fwide fwprintf fwrite fwscanf getc getchar getenv gets getwc getwchar gmtime hypot ilogb \
     isalnum isalpha isblank iscntrl isdigit isgraph islower isprint ispunct isspace isupper \
     iswalnum iswalpha iswblank iswcntrl iswctype iswdigit iswgraph iswlower iswprint iswpunct \
     iswspace iswupper iswxdigit isxdigit labs ldexp ldexpf ldexpl ldiv llabs lldiv llrint \
     llround localeconv localtime log log10 log10f log1p log2 logb logf logl longjmp lrint \
     lround malloc mblen mbrlen mbrtowc mbsinit mbsrtowcs mbstowcs mbtowc memchr memcmp memcpy \
     memmove memset mktime modf modff nan nanf nearbyint nextafter perror pow powf powl printf \
     putc putchar puts putwc putwchar qsort quick_exit raise rand realloc remainder remove \
     remquo rename rewind rint round roundf scalbn scanf setbuf setjmp setlocale setvbuf signal \
     sin sinf sinh sinhf sinl snprintf sprintf sqrt sqrtf sqrtl srand sscanf strcat strchr \
     strcmp strcoll strcpy strcspn strerror strftime strlen strncat strncmp strncpy strpbrk \
     strrchr strspn strstr strtod strtof strtok strtol strtold strtoll strtoul strtoull strxfrm \
     swprintf swscanf system tan tanf tanh tanhf tanl time tmpfile tmpnam tolower toupper \
     towlower towupper trunc truncf ungetc ungetwc vfprintf vfwprintf vprintf vsnprintf \
     vsprintf vswprintf vwprintf wcrtomb wcscat wcschr wcscmp wcscoll wcscpy wcscspn wcsftime \
     wcslen wcsncat wcsncmp wcsncpy wcspbrk wcsrchr wcsrtombs wcsspn wcsstr wcstod wcstok \
     wcstol wcstombs wcstoul wcsxfrm wctob wctomb wmemchr wmemcmp wmemcpy wmemmove wmemset \
     wprintf wscanf";

/// The segment registers a Linux text reads its thread block through,
/// with the width of the block's first word: `fs` on x86-64, `gs` on x86.
const THREAD_BASES: [(&str, u8); 2] = [("fs", 64), ("gs", 32)];

/// Most type names one unit defines from the libraries and the debug
/// information, typedefs they name included.
const ALIASES_MAX: usize = 64;

/// Most entries a table of function addresses is written out with.
const TABLE_MAX: usize = 256;

/// The names a unit resolves, read once per program and names in force.
#[derive(Debug, Default)]
pub(super) struct Index {
    /// Each function's name as the text spells it, to its entry; the
    /// lowest entry of several that share a name.
    pub(super) functions: BTreeMap<String, u64>,
    /// The names more than one function is spelled as.
    pub(super) shared: BTreeSet<String>,
    /// The addresses the binary exports a symbol at.
    exported: BTreeSet<u64>,
    /// Each data symbol's name as the text spells it, to its address.
    pub(super) data: BTreeMap<String, u64>,
    /// The imports' names, as the text spells them.
    imports: BTreeSet<String>,
    /// The C names ([`c_name`]) the file shows never return
    /// ([`noreturn_names`]).
    noreturn: BTreeSet<String>,
}

/// Returns the [`Index`] of a program under the names in force, built once
/// through [`Analysis::derived`].
///
/// The index reads the names alone, so it is keyed without the passes and
/// choice points ([`Overlay::names_key`]): the texts a repair search builds
/// under other passes and choices share it, where each of them built the
/// whole index again. Building it reads every function's name, so it is
/// taken unnoted and a caller notes each name it looks up
/// ([`crate::analysis::reads::note_name`]), which a rename to or from that
/// name touches ([`crate::analysis::reads::Edit::touches`]); noted as
/// built, every decompile read every name and any rename let go of every
/// text.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `analysis` - Its functions.
/// * `overlay` - User names.
pub(super) fn index(program: &Program, analysis: &Analysis, overlay: &Overlay) -> Arc<Index> {
    crate::analysis::reads::unnoted(|| {
        analysis
            .derived
            .get_or_build_named("unit_index", overlay.names_key(), (), || {
                let mut ix = Index::default();
                for f in &analysis.functions {
                    let name = expr::bare(&name_of(analysis, overlay, f.entry)).into_owned();
                    match ix.functions.entry(name) {
                        std::collections::btree_map::Entry::Occupied(e) => {
                            ix.shared.insert(e.key().clone());
                        }
                        std::collections::btree_map::Entry::Vacant(e) => {
                            e.insert(f.entry);
                        }
                    }
                }
                for s in &program.symbols {
                    match s.kind {
                        SymbolKind::Import => {
                            ix.imports.insert(expr::bare(&s.name).into_owned());
                        }
                        SymbolKind::Export | SymbolKind::Local | SymbolKind::Data => {
                            if s.kind == SymbolKind::Export {
                                ix.exported.insert(s.addr);
                            }
                            if s.addr != 0 && analysis.function(s.addr).is_none() {
                                ix.data
                                    .entry(expr_render::data_name(&s.name))
                                    .or_insert(s.addr);
                            }
                        }
                        SymbolKind::Forwarder => {}
                    }
                }
                ix.noreturn = noreturn_names(program, analysis, overlay);
                ix
            })
    })
}

/// Returns the names a unit looks up in the [`Index`] to declare them: the
/// words of `text` and the entries of its function tables, each noted as
/// looked up ([`crate::analysis::reads::note_name`]).
///
/// # Arguments
///
/// * `text` - A finished decompilation.
/// * `tables` - Its function tables ([`designators`]).
fn looked(text: &str, tables: &[Table]) -> Vec<String> {
    let mut names = words(text);
    names.extend(tables.iter().flat_map(|t| t.entries.iter().cloned()));
    names
        .iter()
        .for_each(|n| crate::analysis::reads::note_name(n));
    names
}

/// Returns the entry of the function a text names `name`, under the names
/// in force ([`Index`]).
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `analysis` - Its functions.
/// * `overlay` - User names.
/// * `name` - The name as the text spells it.
///
/// # Returns
///
/// The entry of the one function so named, or `None` when none or
/// several are.
pub(super) fn function_named(
    program: &Program,
    analysis: &Analysis,
    overlay: &Overlay,
    name: &str,
) -> Option<u64> {
    let ix = index(program, analysis, overlay);
    crate::analysis::reads::note_name(name);
    if ix.shared.contains(name) {
        return None;
    }
    ix.functions.get(name).copied()
}

/// One function the unit declares: its prototype and, when the unit
/// defines it, its body.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Declared {
    /// The prototype.
    proto: Proto,
    /// The body, `None` for a function defined outside the unit.
    body: Option<cir::Body>,
}

/// Gives each function the unit declares outside it the pointer types
/// the text and the function's own text agree on ([`agreed_params`]).
///
/// # Arguments
///
/// * `decls` - The functions the unit declares, by name.
/// * `text` - The finished function.
/// * `scope` - The image, the analysis, the names in force and the
///   function.
fn retype_callees(
    decls: &mut BTreeMap<String, Declared>,
    text: &str,
    scope: (&Program, &Analysis, &Overlay, u64),
) {
    for (name, slots) in agreed_params(text, scope) {
        let Some(d) = decls.get_mut(&name).filter(|d| d.body.is_none()) else {
            continue;
        };
        for (i, ty) in slots {
            if let Some(p) = d.proto.params.get_mut(i) {
                p.0 = CTy::parse(&ty);
            }
        }
    }
}

/// A table of function addresses the text indexes.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Table {
    /// The text's spelling of its address, `((uint64_t*)0x4050)` or
    /// `&h_dispatch_ops`.
    spelled: String,
    /// What the text spells it as once declared.
    renamed: String,
    /// The array's name.
    name: String,
    /// The functions' names, in table order.
    entries: Vec<String>,
}

/// Declares, after the header comments, every function, runtime helper,
/// import and function table the text uses that no other line declares.
///
/// # Arguments
///
/// * `text` - A finished decompilation, before its helpers are defined
///   ([`helper::declare`]).
/// * `program` - The loaded image.
/// * `analysis` - Its functions.
/// * `overlay` - User names.
/// * `entry` - The decompiled function's entry.
///
/// # Returns
///
/// The text as a translation unit, or unchanged when it uses nothing
/// undeclared.
pub(super) fn close(
    text: &str,
    program: &Program,
    analysis: &Analysis,
    overlay: &Overlay,
    entry: u64,
) -> String {
    let ix = index(program, analysis, overlay);
    let own = expr::bare(&name_of(analysis, overlay, entry)).into_owned();
    let mut tables = designators(text, program, analysis, overlay, &ix);
    let names = looked(text, &tables);
    let mut decls: BTreeMap<String, Declared> = BTreeMap::new();
    let mut bodies = 0usize;
    for name in names {
        if name == own || decls.contains_key(&name) || Helper::parse(&name).is_some() {
            continue;
        }
        let define = bodies < BODIES_MAX;
        if let Some(d) = declaration(program, analysis, overlay, &ix, &name, define) {
            bodies += usize::from(d.body.is_some());
            decls.insert(name, d);
        }
    }
    let calls = identifier_arities(text, |w| decls.contains_key(w));
    decls.retain(|name, d| called_as_declared(text, &calls, name, &d.proto));
    retype_callees(&mut decls, text, (program, analysis, overlay, entry));
    let own_proto = text
        .lines()
        .find_map(|l| l.strip_prefix("// signature: "))
        .and_then(|sig| parse_proto(sig.trim(), &own));
    tables.retain(|t| {
        t.entries
            .iter()
            .all(|e| decls.contains_key(e) || (*e == own && own_proto.is_some()))
    });
    let mut items = library_items(
        text,
        program.format,
        &program.debug_typedefs,
        &ix,
        &own,
        &decls,
    );
    if tables.iter().any(|t| t.entries.contains(&own))
        && let Some(p) = &own_proto
    {
        items.push(Item::Extern(p.clone()));
    }
    items.extend(
        decls
            .values()
            .filter(|d| d.body.is_none())
            .map(|d| Item::Extern(d.proto.clone())),
    );
    items.extend(decls.values().filter_map(|d| {
        d.body
            .as_ref()
            .map(|b| Item::Inline(d.proto.clone(), b.clone()))
    }));
    for t in &tables {
        let tys: Vec<Option<CTy>> = t
            .entries
            .iter()
            .map(|e| {
                decls
                    .get(e)
                    .map(|d| &d.proto)
                    .or(own_proto.as_ref())
                    .and_then(pointer_ty)
            })
            .collect();
        let ty = tys
            .first()
            .cloned()
            .flatten()
            .filter(|first| tys.iter().all(|t| t.as_ref() == Some(first)));
        items.push(Item::Table {
            name: Name::of(&t.name),
            ty,
            entries: t.entries.iter().map(|e| Name::of(e)).collect(),
        });
    }
    if items.is_empty() {
        return text.to_owned();
    }
    let mut head = String::new();
    cir::print_items(&items, &mut head);
    let mut lines: Vec<String> = text
        .lines()
        .map(|l| {
            let mut l = l.to_owned();
            if !l.starts_with("//") {
                for t in &tables {
                    l = l.replace(&t.spelled, &t.renamed);
                }
            }
            l
        })
        .collect();
    let at = header_len(&lines);
    lines.splice(at..at, head.lines().map(str::to_owned));
    let mut out = lines.join("\n");
    out.push('\n');
    out
}

/// Returns the type names, constants and C library data objects a text
/// uses that it does not declare.
///
/// They are a definition ([`Item::Alias`]) for each
/// type name the library's headers define or the debug information
/// states as a typedef, and each typedef those name; C23's `nullptr` for
/// an older C ([`Item::Nullptr`]); on Linux the thread block's address a
/// segment register's reads are spelled from ([`Item::ThreadBase`]); a
/// `#define` for each constant the type library names by value
/// (`SIGALRM`, `O_RDWR`); then an `extern` for each object the library
/// exports (`extern FILE* stderr;`).
///
/// The signature line counts as code here: a reader compiles it as the
/// function's prototype, so a `FILE *stream` parameter needs `FILE`. A
/// type name is read only where a type stands ([`typed_words`]).
///
/// # Arguments
///
/// * `text` - The decompilation.
/// * `format` - The binary's format, which picks the library.
/// * `typedefs` - The debug information's typedefs, by name.
/// * `ix` - The program's names: an object must be data or an import.
/// * `own` - The function's own name.
/// * `decls` - The functions the unit declares.
///
/// # Returns
///
/// The type names first, in order of first use, then the constants, then
/// the objects.
fn library_items(
    text: &str,
    format: crate::program::BinaryFormat,
    typedefs: &BTreeMap<String, String>,
    ix: &Index,
    own: &str,
    decls: &BTreeMap<String, Declared>,
) -> Vec<Item> {
    let (types, declared) = typed_words(text);
    let declared: BTreeSet<String> = declared.into_iter().collect();
    let used = words(text);
    let objects: Vec<(&String, &'static str)> = used
        .iter()
        .filter(|w| {
            *w != own
                && !declared.contains(w.as_str())
                && !decls.contains_key(*w)
                && (ix.data.contains_key(*w) || ix.imports.contains(*w))
        })
        .filter_map(|w| crate::analysis::typelib::data_type(w, format).map(|t| (w, t)))
        .collect();
    let mut named: Vec<String> = Vec::new();
    let mut items: Vec<Item> = Vec::new();
    let mut pending: Vec<String> = types
        .into_iter()
        .chain(objects.iter().flat_map(|(_, t)| words(t)))
        .collect();
    pending.reverse();
    while let Some(w) = pending.pop() {
        if named.contains(&w) || declared.contains(&w) || named.len() >= ALIASES_MAX {
            continue;
        }
        named.push(w);
        let Some(w) = named.last() else { continue };
        if let Some(t) = crate::analysis::typelib::type_definition(w, format) {
            items.push(Item::Alias(CTy::parse(t), Name::of(w)));
        } else if let Some(t) = typedefs.get(w).filter(|_| !standard_type(w)) {
            let t = if t.starts_with("enum ") { "int" } else { t };
            items.push(Item::Alias(CTy::Named(t.to_owned()), Name::of(w)));
            pending.extend(untagged(words(t)).into_iter().rev());
        }
    }
    if used.iter().any(|w| w == "nullptr") {
        items.push(Item::Nullptr);
    }
    if format == crate::program::BinaryFormat::Elf {
        items.extend(
            THREAD_BASES
                .iter()
                .filter(|(seg, _)| {
                    used.iter().any(|w| w == seg) && !declared.iter().any(|w| w == seg)
                })
                .map(|(seg, bits)| Item::ThreadBase(Name::of(seg), *bits)),
        );
    }
    items.extend(
        used.iter()
            .filter(|w| {
                !declared.contains(w.as_str()) && !w.contains(|c: char| c.is_ascii_lowercase())
            })
            .filter_map(|w| {
                crate::analysis::typelib::value_of(w, format)
                    .map(|v| Item::Constant(Name::of(w), v))
            }),
    );
    items.extend(
        objects
            .into_iter()
            .map(|(w, t)| Item::Data(CTy::parse(t), Name::of(w))),
    );
    items
}

/// Returns the words a text spells types with and the names it declares:
/// the signature's result and parameter types and its parameters' names,
/// and each declaration's type and declared names.
///
/// A type name can be a variable's name elsewhere (`buffer`), so only a
/// word in a type's place reads as one.
///
/// # Arguments
///
/// * `text` - The decompilation.
///
/// # Returns
///
/// The type words in order of first use, each once, and the declared
/// names.
fn typed_words(text: &str) -> (Vec<String>, Vec<String>) {
    let mut types: Vec<String> = Vec::new();
    let mut names: Vec<String> = Vec::new();
    let mut declarator = |part: &str, typed: bool, named: bool| {
        let head = part.split(['=', '[']).next().unwrap_or(part);
        let mut ws = untagged(words(head));
        if named && let Some(name) = ws.pop() {
            names.push(name);
        }
        if typed {
            for w in ws {
                if !types.contains(&w) {
                    types.push(w);
                }
            }
        }
    };
    if let Some(sig) = text.lines().find_map(|l| l.strip_prefix("// signature: "))
        && let Some((head, rest)) = sig.split_once('(')
    {
        declarator(head, true, true);
        let inner = rest.trim_end().trim_end_matches(';');
        let inner = inner.strip_suffix(')').unwrap_or(inner);
        for p in split_arguments(inner)
            .into_iter()
            .filter(|p| !matches!(*p, "" | "void" | "..."))
        {
            declarator(p, true, param(p).1.is_some());
        }
    }
    for line in declarations(text).lines().filter(|l| !l.starts_with("//")) {
        let code = code_of(line).trim().trim_end_matches(';');
        for (k, part) in split_arguments(code).into_iter().enumerate() {
            declarator(part, k == 0, true);
        }
    }
    (types, names)
}

/// Tells whether a type name is one the C headers every text assumes
/// define (`size_t`, `uint32_t`, `bool`): a typedef the debug information
/// restates for it must not shadow theirs.
///
/// # Arguments
///
/// * `name` - The type's name.
fn standard_type(name: &str) -> bool {
    plain_type(name)
        || matches!(
            name,
            "bool"
                | "intmax_t"
                | "intptr_t"
                | "max_align_t"
                | "ptrdiff_t"
                | "uintmax_t"
                | "uintptr_t"
                | "wchar_t"
        )
}

/// Returns a type's words without the tags it names: `struct`, `union`
/// and `enum` and the word after each, which names a tag and not a type.
///
/// # Arguments
///
/// * `ws` - The words, in order.
fn untagged(ws: Vec<String>) -> Vec<String> {
    let mut out = Vec::with_capacity(ws.len());
    let mut tag = false;
    for w in ws {
        if std::mem::replace(&mut tag, matches!(w.as_str(), "struct" | "union" | "enum")) {
            continue;
        }
        if !tag {
            out.push(w);
        }
    }
    out
}

/// Returns the type of a pointer to a function, [`CTy::FnPtr`], or `None`
/// for a variadic one, which that type cannot spell.
///
/// # Arguments
///
/// * `p` - The function's prototype.
fn pointer_ty(p: &Proto) -> Option<CTy> {
    (!p.variadic).then(|| CTy::FnPtr {
        ret: Box::new(p.ret.clone()),
        params: p.params.iter().map(|(t, _)| t.clone()).collect(),
    })
}

/// Returns how the unit declares one name the text uses, when it names a
/// runtime helper, a function or an import the unit can declare.
///
/// A runtime helper gets its libgcc prototype, and a function or import
/// the C library names gets the library's. Of the program's own
/// functions, a small leaf the binary does not export is defined
/// ([`definition`]) and any other is declared from its ABI facts.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `analysis` - Its functions.
/// * `overlay` - User names.
/// * `ix` - The program's names.
/// * `name` - The name.
/// * `define` - Whether the unit may define one more body.
fn declaration(
    program: &Program,
    analysis: &Analysis,
    overlay: &Overlay,
    ix: &Index,
    name: &str,
    define: bool,
) -> Option<Declared> {
    let outside = |proto| Declared { proto, body: None };
    if let Some(proto) = crate::analysis::runtime::helper(name).map(|h| h.proto) {
        return parse_proto(proto, name).map(outside);
    }
    let function = ix.functions.get(name).copied();
    if function.is_none() && !ix.imports.contains(name) {
        return None;
    }
    if let Some(p) = library(name, program.format) {
        return Some(outside(p));
    }
    if implementation_named(name, program.format) {
        return None;
    }
    let e = function.filter(|&e| analysis.function(e).is_some_and(|f| f.thunk.is_none()))?;
    let internal = !ix.exported.contains(&e) && !ix.exported.contains(&abi::reached(analysis, e));
    if internal
        && define
        && let Some(d) = definition(program, analysis, overlay, e, name)
    {
        return Some(d);
    }
    abi::function::prototype(program, analysis, overlay, e).map(|p| outside(p.proto()))
}

/// Tells whether a name belongs to the C implementation.
///
/// The implementation declares it with a type of its own: a standard
/// library function, any function
/// the type library knows but cannot state in C's own types, or a name
/// C reserves for the implementation (one that starts with `_`).
///
/// A prototype from ABI facts alone would contradict that declaration
/// (`extern uint64_t _exit(uint64_t)` against `void _exit(int)`), so such
/// a name stays undeclared unless the type library states it plainly
/// ([`library`]).
///
/// # Arguments
///
/// * `name` - The function's name.
/// * `format` - The binary's format, which picks the platform.
pub(super) fn implementation_named(name: &str, format: crate::program::BinaryFormat) -> bool {
    name.starts_with('_')
        || LIBC.split_whitespace().any(|n| n == name)
        || crate::analysis::typelib::declared(name, format).is_some()
}

/// Returns the C library's prototype of a function, when the type library
/// states one in C's own types.
///
/// # Arguments
///
/// * `name` - The function's name.
/// * `format` - The binary's format, which picks the platform.
fn library(name: &str, format: crate::program::BinaryFormat) -> Option<Proto> {
    library_in(name, format, crate::analysis::typelib::Os::C)
}

/// Returns a platform library's prototype of a function, when the type
/// library states one for that platform in C's own types.
///
/// # Arguments
///
/// * `name` - The function's name.
/// * `format` - The binary's format, which picks the platform.
/// * `os` - The library the declaration must come from.
fn library_in(
    name: &str,
    format: crate::program::BinaryFormat,
    os: crate::analysis::typelib::Os,
) -> Option<Proto> {
    let d = crate::analysis::typelib::declared(name, format).filter(|d| d.os == os)?;
    std::iter::once(d.ret)
        .chain(d.params.iter().map(|p| p.ty))
        .all(plain_type)
        .then(|| Proto {
            ret: CTy::parse(d.ret),
            name: Name::of(name),
            params: d
                .params
                .iter()
                .map(|p| (CTy::parse(p.ty), Some(Name::of(p.name))))
                .collect(),
            variadic: d.variadic,
        })
}

/// Returns a small leaf function's definition: its prototype and body.
///
/// The body qualifies when it fits [`BODY_MAX`] and names nothing but its
/// parameters, its own locals, C's keywords and types, its labels and the
/// helpers the prelude defines: no call, no global, no layout of a
/// pointee, no vector type.
///
/// PERF: the definition is built once per function and name under the
/// names in force, through [`Analysis::derived`] ([`defined_body`]): the
/// unit of every caller defines its small callees, and each polished the
/// callee's text again.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `analysis` - Its functions.
/// * `overlay` - User names.
/// * `entry` - The function's entry.
/// * `name` - Its name as the text spells it.
fn definition(
    program: &Program,
    analysis: &Analysis,
    overlay: &Overlay,
    entry: u64,
    name: &str,
) -> Option<Declared> {
    analysis
        .function(entry)
        .filter(|f| f.entry == entry && f.instr_count <= BODY_INSTRUCTIONS_MAX)?;
    analysis
        .derived
        .get_or_build_item(
            "unit_definition",
            overlay.fingerprint(),
            (entry, name.to_owned()),
            || defined_body(program, analysis, overlay, entry, name),
            |d| d.as_ref().map_or(0, |_| DEFINITION_WEIGHT),
        )
        .as_ref()
        .clone()
}

/// Builds the definition [`definition`] returns, for a function small
/// enough to qualify.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `analysis` - Its functions.
/// * `overlay` - User names.
/// * `entry` - The function's entry.
/// * `name` - Its name as the text spells it.
fn defined_body(
    program: &Program,
    analysis: &Analysis,
    overlay: &Overlay,
    entry: u64,
    name: &str,
) -> Option<Declared> {
    let d = decompiled_cached(program, analysis, overlay, overlay.fingerprint(), entry);
    let d = d.as_ref().as_ref()?;
    let text = tables::inline_tables(
        &polish_at(
            Traced::new(d.text.clone(), None),
            overlay.passes,
            program,
            analysis,
            overlay,
            entry,
            &d.shown,
        ),
        program,
    );
    let notes_global = |l: &str| l.contains("// @ ") || l.contains("// TLS slot");
    if text.lines().any(|l| l.starts_with("// layout "))
        || text
            .lines()
            .filter(|l| !l.starts_with("//"))
            .any(notes_global)
        || vector::declare(&text, program) != text
    {
        return None;
    }
    let sig = text
        .lines()
        .find_map(|l| l.strip_prefix("// signature: "))?
        .trim();
    let proto = parse_proto(sig, name)?;
    let named: BTreeSet<&str> = proto
        .params
        .iter()
        .filter_map(|(_, n)| n.as_ref().map(Name::as_str))
        .chain(std::iter::once(name))
        .collect();
    let plain = words(sig)
        .iter()
        .all(|w| plain_type(w) || named.contains(w.as_str()));
    let own: BTreeSet<String> = words(sig)
        .into_iter()
        .chain(words(&declarations(&text)))
        .collect();
    let code: String = text
        .lines()
        .filter(|l| !l.starts_with("//"))
        .map(|l| code_of(l).trim_end())
        .filter(|l| !l.trim().is_empty())
        .fold(String::new(), |mut acc, l| {
            acc.push_str(l);
            acc.push('\n');
            acc
        });
    let closed = words(&code).iter().all(|w| {
        own.contains(w)
            || C_WORDS.contains(&w.as_str())
            || plain_type(w)
            || Helper::parse(w).is_some()
            || label_name(&format!("{w}:")).is_some()
    });
    let size: usize = code.lines().map(|l| l.trim().len() + 1).sum();
    (closed && plain && size <= BODY_MAX).then(|| Declared {
        body: Some(cir::build(&code)),
        proto,
    })
}

/// Reads a prototype from its spelling, `uint32_t f(uint64_t a1)`.
///
/// A signature that names two parameters alike (debug information can
/// hand a function an inlined callee's) keeps its types and loses its
/// names, which C would refuse.
///
/// # Arguments
///
/// * `sig` - The signature, parameter names optional.
/// * `name` - The function's name in it.
///
/// # Returns
///
/// The prototype, or `None` when the signature does not name `name`
/// before its parameters.
fn parse_proto(sig: &str, name: &str) -> Option<Proto> {
    let (head, rest) = sig.split_once('(')?;
    let ret = head.trim_end().strip_suffix(name)?.trim_end();
    if ret.is_empty()
        || ret.ends_with(is_ident_char) && !head.trim_end().ends_with(&format!(" {name}"))
    {
        return None;
    }
    let inner = rest.trim_end().trim_end_matches(';').strip_suffix(')')?;
    let mut params = Vec::new();
    let mut variadic = false;
    for p in split_arguments(inner) {
        match p {
            "" | "void" => {}
            "..." => variadic = true,
            _ => params.push(param(p)),
        }
    }
    let named: Vec<&Name> = params.iter().filter_map(|(_, n)| n.as_ref()).collect();
    if named
        .iter()
        .enumerate()
        .any(|(i, n)| named.iter().skip(i + 1).any(|m| m == n))
    {
        for (_, n) in &mut params {
            *n = None;
        }
    }
    Some(Proto {
        ret: CTy::parse(ret),
        name: Name::of(name),
        params,
        variadic,
    })
}

/// What a calling text says of the functions it calls, read in one pass
/// for every callee it declares ([`own_prototype`]).
#[derive(Debug, Default)]
pub(super) struct Caller<'t> {
    /// Each name's call argument counts in the code, declarations left out.
    arities: BTreeMap<&'t str, Vec<usize>>,
    /// The names whose call's value the code surely uses: a call that
    /// starts an assignment's right side or a returned value. A call in any
    /// other place (an operand, a cast to `void`, a comma expression) is
    /// not counted, as the check cannot tell.
    read: BTreeSet<&'t str>,
    /// The names whose call is the whole of a returned value
    /// (`return f(...);`).
    returned: BTreeSet<&'t str>,
    /// The caller's own result type, from its `// signature:`.
    ret: Option<CTy>,
    /// The lines that define a name: `#define` and `typedef`.
    defines: Vec<&'t str>,
    /// The caller's `// signature:` line.
    signature: Option<&'t str>,
}

impl<'t> Caller<'t> {
    /// Reads a calling text.
    ///
    /// # Arguments
    ///
    /// * `text` - The calling function's text.
    pub(super) fn of(text: &'t str) -> Self {
        let mut out = Self::default();
        for line in text.lines() {
            if line.starts_with("#define ") || line.starts_with("typedef ") {
                out.defines.push(line);
            }
            if let Some(own) = line.strip_prefix("// signature: ") {
                out.signature.get_or_insert(line);
                out.ret = out.ret.take().or_else(|| {
                    let head = own.split_once('(')?.0.trim_end();
                    let name = head.rsplit(|c: char| !is_ident_char(c)).next()?;
                    parse_proto(own.trim(), name).map(|p| p.ret)
                });
            }
            if ["//", "extern ", "static "]
                .iter()
                .any(|p| line.starts_with(p))
            {
                continue;
            }
            let code = code_of(line);
            let start = code.len() - code.trim_start().len();
            each_call(code, |at, w, n| {
                out.arities.entry(w).or_default().push(n);
                let before = code[start..at].trim_end();
                let assigned = before.ends_with('=')
                    && !["==", "!=", "<=", ">="].iter().any(|o| before.ends_with(o));
                if assigned || before == "return" {
                    out.read.insert(w);
                }
                let whole = matching_paren(code, at + w.len())
                    .is_some_and(|close| code[close + 1..].trim() == ";");
                if before == "return" && whole {
                    out.returned.insert(w);
                }
            });
        }
        out
    }
}

/// Returns the declaration of a callee from its own signature, and what in
/// the calling text contradicts it.
///
/// # Arguments
///
/// * `caller` - The calling function's text, read ([`Caller::of`]).
/// * `name` - The callee's name.
/// * `sig` - The callee's own `// signature:`, without the prefix.
/// * `format` - The binary's format, which picks the C library whose
///   type names (`FILE`, `time_t`) the declaration may define.
///
/// # Returns
///
/// `extern T name(...);`, after a `#define` for each C library type name
/// it uses that the text does not define, and every way the text and the
/// signature disagree: a call passes a count the signature does not take,
/// the signature returns nothing where the text reads a call's value, the
/// text returns a call's value as its own under another type. The engine
/// holds both; the declaration states the callee's. `None` when the
/// signature does not parse or names a type the text cannot spell.
pub(super) fn own_prototype(
    caller: &Caller<'_>,
    name: &str,
    sig: &str,
    format: crate::program::BinaryFormat,
) -> Option<(String, Vec<&'static str>)> {
    let proto = parse_proto(sig, name)?;
    let mut out = String::new();
    let mut aliased: Vec<&str> = Vec::new();
    for w in sig.split(|c: char| !is_ident_char(c)) {
        if let Some(t) = crate::analysis::typelib::type_definition(w, format)
            .filter(|_| !aliased.contains(&w) && !names_word(caller.defines.iter().copied(), w))
        {
            aliased.push(w);
            cir::print_items(&[Item::Alias(CTy::parse(t), Name::of(w))], &mut out);
        }
    }
    let known = |w: &str| {
        names_word(
            caller
                .defines
                .iter()
                .copied()
                .chain(caller.signature)
                .chain(out.lines()),
            w,
        )
    };
    if !types_known(sig, &proto, known) {
        return None;
    }
    let n = proto.params.len();
    let mut notes = Vec::new();
    if caller
        .arities
        .get(name)
        .is_some_and(|a| a.iter().any(|&a| a != n && !(proto.variadic && a > n)))
    {
        notes.push("a call passes another argument count than its signature takes");
    }
    if caller.read.contains(name) && proto.ret == CTy::parse("void") {
        notes.push("the text reads a result its signature does not return");
    }
    if caller.returned.contains(name) && caller.ret.as_ref().is_some_and(|r| *r != proto.ret) {
        notes.push("the text returns its result as another type");
    }
    cir::print_items(&[Item::Extern(proto)], &mut out);
    Some((out, notes))
}

/// Returns the POSIX library's declarations of the functions a text calls,
/// which its unit leaves to the platform's headers.
///
/// A function is declared when the type library states it for POSIX in
/// C's own types and every call passes the arguments it takes; one it
/// states otherwise stays undeclared.
///
/// # Arguments
///
/// * `text` - The function's text.
/// * `format` - The binary's format, which picks the platform.
///
/// # Returns
///
/// One `extern` line per function, in name order.
pub(super) fn platform_declarations(
    text: &str,
    format: crate::program::BinaryFormat,
) -> Vec<String> {
    use crate::analysis::typelib::{Os, declared};
    let calls = identifier_arities(text, |w| {
        declared(w, format).is_some_and(|d| d.os == Os::Posix)
    });
    calls
        .into_iter()
        .filter_map(|(name, arities)| {
            let p = library_in(name, format, Os::Posix)?;
            let n = p.params.len();
            if !arities.iter().all(|&a| a == n || p.variadic && a > n) {
                return None;
            }
            let mut out = String::new();
            cir::print_items(&[Item::Extern(p)], &mut out);
            Some(out.trim_end().to_owned())
        })
        .collect()
}

/// Returns a text with each `void` function it declares that the file
/// shows never returns declared `_Noreturn`, for the C export.
///
/// Only the names [`noreturn_names`] holds qualify, a fact of the file alone. Each
/// line stays a line.
///
/// # Arguments
///
/// * `text` - A function's finished text.
/// * `program`, `analysis`, `overlay` - The binary, its functions and the
///   names in force.
pub(super) fn noreturn_declarations(
    text: &str,
    program: &Program,
    analysis: &Analysis,
    overlay: &Overlay,
) -> String {
    let ix = index(program, analysis, overlay);
    let lines: Vec<String> = text
        .lines()
        .map(|l| {
            let named = l
                .strip_prefix("extern void ")
                .and_then(|r| r.split_once('('));
            match named.and_then(|(name, _)| c_name(program.format, name)) {
                Some(c) if ix.noreturn.contains(c) => {
                    format!("extern _Noreturn void {}", &l["extern void ".len()..])
                }
                _ => l.to_owned(),
            }
        })
        .collect();
    rejoin(&lines, text)
}

/// Returns the C names the file shows never return, each unambiguous in
/// the whole file.
///
/// Every bearer of a name is keyed by the spelling the text gives it: an
/// import's [`expr_render::import_spelling`], a function's [`name_of`], a
/// data symbol's [`expr_render::data_name`], a user's name as it is. A
/// name qualifies when it is in the engine's table of such functions
/// exactly and everything that bears it is an import slot of a C runtime
/// ([`crate::analysis::prototypes::is_c_runtime`]; an ELF or Mach-O import
/// names no module) whose raw name, past the module and the format's C
/// decoration ([`c_name`]), is that name with no demangling, or an import
/// thunk onto such a slot: no function of the program's own, no other
/// module's import, no C++ name that reads as it, no data symbol and no
/// name the user gave bears it.
///
/// # Arguments
///
/// * `program`, `analysis`, `overlay` - The binary, its functions and the
///   names in force.
fn noreturn_names(program: &Program, analysis: &Analysis, overlay: &Overlay) -> BTreeSet<String> {
    let c = |n: &str| c_name(program.format, n).map(str::to_owned);
    let mut bearers: BTreeMap<String, bool> = BTreeMap::new();
    let mut bear = |name: Option<String>, ok: bool| {
        if let Some(name) = name {
            *bearers.entry(name).or_insert(true) &= ok;
        }
    };
    let mut slots: BTreeMap<u64, String> = BTreeMap::new();
    let (imports, others): (Vec<_>, Vec<_>) = program
        .symbols
        .iter()
        .partition(|s| s.kind == SymbolKind::Import);
    for s in imports {
        let name = c(&expr_render::import_spelling(&s.name));
        let module = s.name.split_once('!').map(|(m, _)| m);
        let safe = module.is_none_or(crate::analysis::prototypes::is_c_runtime)
            && name.is_some()
            && c(crate::analysis::bare_name(&s.name)) == name;
        if let Some(n) = name.as_ref().filter(|_| safe) {
            slots.insert(s.addr, n.clone());
        }
        bear(name, safe);
    }
    let thunk_onto = |entry: u64, name: &Option<String>| {
        let slot = analysis.function(entry).and_then(|f| f.thunk);
        slot.and_then(|t| slots.get(&t)) == name.as_ref() && name.is_some()
    };
    for s in others {
        let name = c(&expr_render::data_name(&s.name));
        let ok = thunk_onto(s.addr, &name);
        bear(name, ok);
    }
    for f in &analysis.functions {
        let name = c(&expr::bare(&name_of(analysis, overlay, f.entry)));
        let ok = thunk_onto(f.entry, &name);
        bear(name, ok);
    }
    for n in overlay.names.values() {
        bear(c(n), false);
    }
    bearers
        .into_iter()
        .filter(|(name, ok)| *ok && crate::analysis::functions::helpers::listed_noreturn(name))
        .map(|(name, _)| name)
        .collect()
}

/// Returns the C name a symbol of the file spells: a Mach-O symbol's
/// without the `_` the platform puts before every C name, any other's as
/// it is.
///
/// # Arguments
///
/// * `format` - The binary's format.
/// * `name` - The symbol's name, as the text spells it.
///
/// # Returns
///
/// `None` for a Mach-O name without the leading `_`, which is no C name.
fn c_name(format: crate::program::BinaryFormat, name: &str) -> Option<&str> {
    if format == crate::program::BinaryFormat::MachO {
        name.strip_prefix('_')
    } else {
        Some(name)
    }
}

/// Tells whether the caller's text can spell every type a callee names.
///
/// Those are C's own types ([`plain_type`]), a tagged type (`struct X *`
/// needs no definition), and a name `known` accepts; the callee's own name
/// and its parameters' names, a function pointer's (`(*a3)`) included, are
/// no types.
///
/// # Arguments
///
/// * `sig` - The callee's signature.
/// * `proto` - The signature read, for the names that are no types.
/// * `known` - Tells whether the caller's text defines a name.
fn types_known(sig: &str, proto: &Proto, known: impl Fn(&str) -> bool) -> bool {
    let names: BTreeSet<&str> = std::iter::once(proto.name.as_str())
        .chain(
            proto
                .params
                .iter()
                .filter_map(|(_, n)| n.as_ref().map(Name::as_str)),
        )
        .chain(
            sig.match_indices("(*")
                .filter_map(|(at, _)| sig.get(at + 2..)?.split(|c: char| !is_ident_char(c)).next()),
        )
        .collect();
    let mut tagged = false;
    sig.split(|c: char| !is_ident_char(c))
        .filter(|w| !w.is_empty() && !names.contains(w))
        .all(|w| {
            let ok =
                tagged || matches!(w, "struct" | "union" | "enum") || plain_type(w) || known(w);
            tagged = matches!(w, "struct" | "union" | "enum");
            ok
        })
}

/// Tells whether any of some lines names a word as a whole identifier.
///
/// # Arguments
///
/// * `lines` - The lines.
/// * `w` - The word; an empty one is named nowhere.
fn names_word<'l>(mut lines: impl Iterator<Item = &'l str>, w: &str) -> bool {
    lines.any(|l| !word_positions(l, w).is_empty())
}

/// Reads one parameter: its type and the name after it, when it has one.
///
/// # Arguments
///
/// * `p` - One parameter, `uint64_t a1`, `const char *s` or `uint64_t`.
fn param(p: &str) -> (CTy, Option<Name>) {
    let p = p.trim();
    let name_at = p
        .char_indices()
        .rfind(|&(_, c)| !is_ident_char(c))
        .map_or(0, |(i, c)| i + c.len_utf8());
    let ty = p[..name_at].trim_end();
    let name = &p[name_at..];
    if ty.is_empty() || name.is_empty() || name.starts_with(|c: char| c.is_ascii_digit()) {
        (CTy::parse(p), None)
    } else {
        (CTy::parse(ty), Some(Name::of(name)))
    }
}

/// Tells whether a type is spelled in C's own types: the fixed-width
/// integers, the plain arithmetic types, `size_t` and `void`, and pointers
/// to them, `const` or not.
///
/// # Arguments
///
/// * `ty` - The type.
fn plain_type(ty: &str) -> bool {
    /// The base types and qualifiers a plain type is made of.
    const WORDS: [&str; 14] = [
        "void",
        "char",
        "short",
        "int",
        "long",
        "signed",
        "unsigned",
        "float",
        "double",
        "bool",
        "const",
        "size_t",
        "uint128_t",
        "int128_t",
    ];
    let words: Vec<&str> = ty
        .split(|c: char| c == '*' || c.is_whitespace())
        .filter(|w| !w.is_empty())
        .collect();
    !words.is_empty()
        && words.iter().all(|w| {
            WORDS.contains(w)
                || w.strip_prefix("uint")
                    .or_else(|| w.strip_prefix("int"))
                    .and_then(|r| r.strip_suffix("_t"))
                    .is_some_and(|bits| matches!(bits, "8" | "16" | "32" | "64"))
        })
}

/// Returns the tables of function addresses the text indexes.
///
/// A table is spelled as a data symbol's address, `&h_dispatch_ops`, or a
/// word-sized cast of a constant, `((uint64_t*)0x4050)`, and its words in
/// read-only data are function entries.
///
/// # Arguments
///
/// * `text` - The decompilation.
/// * `program` - The loaded image.
/// * `analysis` - Its functions.
/// * `overlay` - User names.
/// * `ix` - The program's names.
fn designators(
    text: &str,
    program: &Program,
    analysis: &Analysis,
    overlay: &Overlay,
    ix: &Index,
) -> Vec<Table> {
    let bits = if program.is_64 { 64 } else { 32 };
    let cast = format!("((uint{bits}_t*)0x");
    let mut found: BTreeMap<u64, (String, String, String)> = BTreeMap::new();
    let declared = words(&declarations(text));
    for line in text.lines().filter(|l| !l.starts_with("//")) {
        let line = code_of(line);
        for (at, _) in line.match_indices('&') {
            let rest = &line[at + 1..];
            let len = rest.find(|c: char| !is_ident_char(c)).unwrap_or(rest.len());
            let name = &rest[..len];
            if let Some(&addr) = ix.data.get(name)
                && !declared.iter().any(|d| d == name)
            {
                found
                    .entry(addr)
                    .or_insert_with(|| (format!("&{name}"), format!("&{name}"), name.to_owned()));
            }
        }
        for (at, _) in line.match_indices(&cast) {
            let rest = &line[at + cast.len()..];
            let digits = rest
                .find(|c: char| !c.is_ascii_hexdigit())
                .unwrap_or(rest.len());
            if !rest[digits..].starts_with(')') {
                continue;
            }
            let Ok(addr) = u64::from_str_radix(&rest[..digits], 16) else {
                continue;
            };
            let name = format!("g{bits}_{addr:x}");
            if mentions_ident(text, &name) {
                continue;
            }
            let spelled = format!("{cast}{})", &rest[..digits]);
            let renamed = format!("((uint{bits}_t*){name})");
            found.entry(addr).or_insert((spelled, renamed, name));
        }
    }
    found
        .into_iter()
        .filter_map(|(addr, (spelled, renamed, name))| {
            let entries = function_words(program, analysis, addr)?
                .into_iter()
                .map(|e| expr::bare(&name_of(analysis, overlay, e)).into_owned())
                .collect();
            Some(Table {
                spelled,
                renamed,
                name,
                entries,
            })
        })
        .collect()
}

/// Returns the run of function entries the words at `addr` hold.
///
/// The address must lie in data the program only reads: a section
/// neither writable nor executable, or the part of one the loader makes
/// read-only once it is relocated (`.data.rel.ro`).
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `analysis` - Its functions.
/// * `addr` - The table's address.
///
/// # Returns
///
/// The entries, at most [`TABLE_MAX`], or `None` when the first word is
/// no function entry or the data is writable.
fn function_words(program: &Program, analysis: &Analysis, addr: u64) -> Option<Vec<u64>> {
    let section = program.section_at(addr)?;
    let relro = section.name.starts_with(".data.rel.ro");
    if section.executable || section.writable && !relro {
        return None;
    }
    let size: u64 = if program.is_64 { 8 } else { 4 };
    let mut out = Vec::new();
    while out.len() < TABLE_MAX {
        let at = addr.checked_add(size.checked_mul(u64::try_from(out.len()).ok()?)?)?;
        let Some(word) = abi::bound(program, at) else {
            break;
        };
        if analysis.function(word).is_none_or(|f| f.entry != word) {
            break;
        }
        out.push(word);
    }
    (!out.is_empty()).then_some(out)
}

/// Returns the declaration lines of a text: those after its header
/// comments and before its first empty line.
///
/// # Arguments
///
/// * `text` - The decompilation.
fn declarations(text: &str) -> String {
    text.lines()
        .skip_while(|l| l.starts_with("//"))
        .take_while(|l| !l.is_empty())
        .collect::<Vec<_>>()
        .join("\n")
}

/// Declares each `g<bits>_<addr>` global a text's code names but does not
/// declare, as the text declares the globals it reads.
///
/// The declaration is `uint64_t g64_5b000; // @ 0x5b000`. A text spells a
/// global's address `&g64_5b000` where it passes or computes the address
/// and reads nothing through it, which declares nothing. The export adds
/// these so a definition compiles alone; `decompile` leaves them out, as
/// the address already says what it is. A width C has no integer of stays
/// undeclared, and a name inside a literal or a comment is no use
/// ([`words`]). A data symbol named by its address alone (`&handlers`)
/// stays undeclared: the file hoists a declaration above every body, and
/// another function reading the name bare would then read its address.
///
/// # Arguments
///
/// * `text` - The finished decompilation.
/// * `undeclared` - The words its code uses undeclared
///   ([`undeclared_words`]).
///
/// # Returns
///
/// The text with the declarations after its own, or unchanged.
pub(super) fn declare_globals(text: &str, undeclared: &[String]) -> String {
    let comments = text.lines().take_while(|l| l.starts_with("//")).count();
    let at = declarations_end(text).unwrap_or(comments);
    let lines: Vec<String> = undeclared
        .iter()
        .filter(|w| is_global_name(w))
        .filter_map(|w| {
            let (bits, addr) = w.strip_prefix('g')?.split_once('_')?;
            matches!(bits, "8" | "16" | "32" | "64")
                .then(|| format!("uint{bits}_t {w}; // @ 0x{addr}"))
        })
        .collect();
    if lines.is_empty() {
        return text.to_owned();
    }
    let mut all: Vec<&str> = text.lines().collect();
    all.splice(at..at, lines.iter().map(String::as_str));
    let mut out = all.join("\n");
    out.push('\n');
    out
}

/// Returns the identifiers a text's code uses ([`words`]) that none of its
/// declarations names.
///
/// The declarations are a line declaring a global (`// @ 0x`) or starting
/// `extern ` or `static `, the signature (the parameters), the lines
/// before the body (the locals, types and macros) and an inner block's
/// locals.
///
/// The declared names are gathered once into a set, so the cost is one
/// pass over the text however many words and declarations it holds.
///
/// # Arguments
///
/// * `text` - The text.
pub(super) fn undeclared_words(text: &str) -> Vec<String> {
    let comments = text.lines().take_while(|l| l.starts_with("//")).count();
    let head = declarations_end(text).unwrap_or(comments);
    let declared: FxHashSet<&str> = text
        .lines()
        .enumerate()
        .filter_map(|(i, l)| {
            let declares = (comments..head).contains(&i)
                || l.contains("// @ 0x")
                || ["extern ", "static "].iter().any(|p| l.starts_with(p))
                || block_local(l);
            l.strip_prefix("// signature: ")
                .or_else(|| declares.then(|| code_of(l)))
        })
        .flat_map(tokens)
        .collect();
    words(text)
        .into_iter()
        .filter(|w| !declared.contains(w.as_str()))
        .collect()
}

/// Tells whether a body line declares locals of an inner block
/// (`  uint32_t x, *y;`), and is no statement such as `return x;`.
///
/// # Arguments
///
/// * `line` - One line of the body.
fn block_local(line: &str) -> bool {
    vars::declaration(line.trim()).is_some_and(|(ty, _)| {
        !matches!(
            ty.split(' ').next(),
            Some("return" | "goto" | "case" | "else" | "do" | "break" | "continue")
        )
    })
}

/// Tells whether an exported file may declare a name of the binary's.
///
/// It may not when C or the prelude's headers already give the name a
/// meaning (a keyword of any C standard, `NULL`, a type, a C standard
/// library function, a macro of `<stdint.h>`, `<stdlib.h>` or
/// `<math.h>`), or when both a function and a data symbol bear it: the
/// text does not say which it names. A name a platform's headers declare
/// beyond the C standard library (POSIX `index` in `<string.h>`) is not
/// known here, so such a clash is still possible.
///
/// # Arguments
///
/// * `name` - The name as the text spells it.
/// * `ix` - The binary's names.
pub(super) fn declarable(name: &str, ix: &Index) -> bool {
    /// Macros the prelude's headers define beyond `<stdint.h>`'s limits.
    const MACROS: [&str; 14] = [
        "NULL",
        "EXIT_SUCCESS",
        "EXIT_FAILURE",
        "RAND_MAX",
        "MB_CUR_MAX",
        "NAN",
        "INFINITY",
        "HUGE_VAL",
        "HUGE_VALF",
        "HUGE_VALL",
        "SIZE_MAX",
        "offsetof",
        "isnan",
        "isinf",
    ];
    let limit = name
        .strip_prefix('U')
        .unwrap_or(name)
        .strip_prefix("INT")
        .is_some_and(|r| r.ends_with("_MAX") || r.ends_with("_MIN") || r.ends_with("_C"));
    let reserved = cir::KEYWORDS.contains(&name)
        || cir::LATER_KEYWORDS.contains(&name)
        || C_WORDS.contains(&name)
        || MACROS.contains(&name)
        || limit
        || name.starts_with("PTRDIFF_")
        || name.starts_with("M_")
        || standard_type(name)
        || LIBC.split_whitespace().any(|n| n == name);
    let ambiguous = ix.functions.contains_key(name) && ix.data.contains_key(name);
    !reserved && !ambiguous
}

/// Returns the identifiers a text's code uses, each once, in order of
/// first use: not the header comments, the comment ending a line, string
/// and character literals, or a member a `.` or `->` names.
///
/// # Arguments
///
/// * `text` - The text.
fn words(text: &str) -> Vec<String> {
    let mut seen: BTreeSet<&str> = BTreeSet::new();
    let mut out = Vec::new();
    for line in text.lines().filter(|l| !l.trim_start().starts_with("//")) {
        let code = code_of(line);
        let mut quote: Option<char> = None;
        let mut escaped = false;
        let mut start: Option<usize> = None;
        let mut before = ' ';
        for (i, c) in code
            .char_indices()
            .chain(std::iter::once((code.len(), ' ')))
        {
            if let Some(q) = quote {
                if escaped {
                    escaped = false;
                } else if c == '\\' {
                    escaped = true;
                } else if c == q {
                    quote = None;
                }
                continue;
            }
            if is_ident_char(c) {
                start.get_or_insert(i);
                continue;
            }
            if let Some(s) = start.take() {
                let w = &code[s..i];
                let member = before == '.' || code[..s].ends_with("->");
                if !member && !w.starts_with(|d: char| d.is_ascii_digit()) && seen.insert(w) {
                    out.push(w.to_owned());
                }
            }
            if c == '"' || c == '\'' {
                quote = Some(c);
            }
            if !c.is_whitespace() {
                before = c;
            }
        }
    }
    out
}

/// Returns the argument count of each call of `name` in a text.
///
/// # Arguments
///
/// * `text` - The text.
/// * `name` - The callee.
fn call_arities(text: &str, name: &str) -> Vec<usize> {
    let mut out = Vec::new();
    for line in text.lines().filter(|l| !l.starts_with("//")) {
        let code = code_of(line);
        out.extend(
            word_positions(code, name)
                .into_iter()
                .filter_map(|at| arity_at(code, at, name.len())),
        );
    }
    out
}

/// Tells whether every call of `name` in a text passes the arguments its
/// prototype takes: as many, or more for a variadic one.
///
/// # Arguments
///
/// * `text` - The text.
/// * `calls` - The argument counts of the identifiers' calls
///   ([`identifier_arities`]); a name that is no identifier is read from
///   the text ([`call_arities`]).
/// * `name` - The callee.
/// * `p` - Its prototype.
fn called_as_declared(
    text: &str,
    calls: &BTreeMap<&str, Vec<usize>>,
    name: &str,
    p: &Proto,
) -> bool {
    let fits = |n: &usize| *n == p.params.len() || p.variadic && *n > p.params.len();
    if is_ident(name) {
        calls.get(name).is_none_or(|ns| ns.iter().all(fits))
    } else {
        call_arities(text, name).iter().all(fits)
    }
}

/// Returns, by name, the argument counts of the calls of each identifier
/// `wanted` accepts.
///
/// One pass over the text reads what [`call_arities`] reads for each
/// name, since a whole-word occurrence of an identifier is a whole run of
/// identifier characters.
///
/// PERF: the unit read the whole text again for each name it declares.
///
/// # Arguments
///
/// * `text` - The text.
/// * `wanted` - Picks the callees.
fn identifier_arities(text: &str, wanted: impl Fn(&str) -> bool) -> BTreeMap<&str, Vec<usize>> {
    let mut out: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    for line in text.lines().filter(|l| !l.starts_with("//")) {
        each_call(code_of(line), |_, w, n| {
            if wanted(w) {
                out.entry(w).or_default().push(n);
            }
        });
    }
    out
}

/// Hands each call one line of code makes to `f`: where its name starts,
/// the name, and its argument count ([`arity_at`]).
///
/// # Arguments
///
/// * `code` - One line's code ([`code_of`]).
/// * `f` - Takes each call.
fn each_call<'c>(code: &'c str, mut f: impl FnMut(usize, &'c str, usize)) {
    let mut start: Option<usize> = None;
    for (i, c) in code
        .char_indices()
        .chain(std::iter::once((code.len(), ' ')))
    {
        if is_ident_char(c) {
            start.get_or_insert(i);
            continue;
        }
        let Some(s) = start.take() else { continue };
        let w = &code[s..i];
        if let Some(n) = arity_at(code, s, w.len()) {
            f(s, w, n);
        }
    }
}

/// Returns the argument count of the call a name at `at` makes, when the
/// name is no member and a parenthesized list follows it.
///
/// # Arguments
///
/// * `code` - One line's code ([`code_of`]).
/// * `at` - Where the name starts.
/// * `len` - The name's length in bytes.
fn arity_at(code: &str, at: usize, len: usize) -> Option<usize> {
    let open = at + len;
    let member = code[..at].ends_with('.') || code[..at].ends_with("->");
    if member || !code[open..].starts_with('(') {
        return None;
    }
    let close = matching_paren(code, open)?;
    let inner = code[open + 1..close].trim();
    Some(if inner.is_empty() {
        0
    } else {
        split_arguments(inner).len()
    })
}

/// Returns a line without the comment that ends it, outside string and
/// character literals.
///
/// # Arguments
///
/// * `line` - The line.
fn code_of(line: &str) -> &str {
    let mut quote: Option<char> = None;
    let mut escaped = false;
    for (i, c) in line.char_indices() {
        if let Some(q) = quote {
            if escaped {
                escaped = false;
            } else if c == '\\' {
                escaped = true;
            } else if c == q {
                quote = None;
            }
            continue;
        }
        match c {
            '"' | '\'' => quote = Some(c),
            '/' if line[i + 1..].starts_with('/') => return &line[..i],
            _ => {}
        }
    }
    line
}

#[cfg(test)]
mod tests {
    use super::{
        Caller, Index, Item, call_arities, code_of, declarable, declare_globals,
        implementation_named, library_items, own_prototype, param, parse_proto, plain_type,
        platform_declarations, undeclared_words, words,
    };

    /// A parameter whose last character outside a name is wider than a byte
    /// is read without slicing inside that character.
    ///
    /// # Panics
    ///
    /// When the parameter panics or is read otherwise.
    #[test]
    fn a_parameter_ending_in_a_wide_character_is_read() {
        assert!(param("int \u{15c}").1.is_none());
        assert!(param("char \u{15c}x").1.is_some());
    }

    /// A global the code names undeclared is declared after the text's own
    /// declarations; one only a literal spells is not, nor one declared.
    ///
    /// A data symbol named by its address alone stays undeclared, since
    /// the file would hoist the declaration above every body.
    ///
    /// # Panics
    ///
    /// When a declaration is written or left out otherwise.
    #[test]
    fn a_named_global_is_declared() {
        let text = "// f @ 0x10\nuint64_t var1;\nuint32_t g32_10; // @ 0x10\n\nvar1 = &g64_3000;\nputs(\"g64_4000\");\nreturn g32_10;\n";
        assert_eq!(
            declare_globals(text, &undeclared_words(text)),
            "// f @ 0x10\nuint64_t var1;\nuint64_t g64_3000; // @ 0x3000\nuint32_t g32_10; // @ 0x10\n\nvar1 = &g64_3000;\nputs(\"g64_4000\");\nreturn g32_10;\n"
        );
        let named = "// f @ 0x10\nuint64_t var1;\n\nvar1 = (uintptr_t)&handlers;\nreturn var1;\n";
        assert_eq!(declare_globals(named, &undeclared_words(named)), named);
    }

    /// A parameter, a local, a keyword or a name C's headers define is
    /// never declared for the binary.
    ///
    /// Nor is a name both a function and a data symbol bear.
    ///
    /// # Panics
    ///
    /// When a name is declarable otherwise.
    #[test]
    fn names_c_or_the_text_owns_are_not_declared() {
        let text = "// f @ 0x10\n// signature: uint32_t f(uint32_t count)\nuint32_t lock;\n\nreturn count + lock + NULL + other;\n";
        assert_eq!(undeclared_words(text), ["return", "NULL", "other"]);
        let ix = Index {
            functions: BTreeMap::from([("tick".to_owned(), 0x1000)]),
            data: BTreeMap::from([("tick".to_owned(), 0x4000), ("handlers".to_owned(), 0x4010)]),
            ..Index::default()
        };
        for name in [
            "tick",
            "NULL",
            "while",
            "memcpy",
            "INT32_MAX",
            "size_t",
            "EXIT_FAILURE",
            "inline",
            "bool",
            "true",
            "static_assert",
            "_Bool",
        ] {
            assert!(!declarable(name, &ix), "{name}");
        }
        assert!(declarable("handlers", &ix));
        assert!(declarable("other", &ix));
        let block = "// f @ 0x10\n// signature: void f(void)\n\nif (g()) {\n  uint32_t inner, *p;\n  inner = h(p);\n}\nreturn;\n";
        assert_eq!(undeclared_words(block), ["if", "g", "h", "return"]);
    }

    /// A text's undeclared words leave out each name a declaration line
    /// states, and twenty thousand calls to as many declared functions
    /// leave out every one of them, read in one pass.
    ///
    /// # Panics
    ///
    /// When a declared name is kept or an undeclared one lost.
    #[test]
    fn undeclared_words_leave_out_the_declared_names() {
        let small = "// f @ 0x10\nextern uint32_t g(uint32_t a1);\nuint8_t buf[4]; // @ 0x4000\n\nreturn g(h(buf[0]));\n";
        assert_eq!(undeclared_words(small), ["return", "h"]);
        let mut big = String::from("// f @ 0x10\n");
        for i in 0..20_000 {
            big.push_str(&format!("extern void sub_{i:x}(void);\n"));
        }
        big.push('\n');
        for i in 0..20_000 {
            big.push_str(&format!("sub_{i:x}();\n"));
        }
        big.push_str("other();\n");
        assert_eq!(undeclared_words(&big), ["other"]);
    }
    use crate::analysis::decompile::cir;
    use crate::program::BinaryFormat;
    use std::collections::BTreeMap;

    /// A text's identifiers leave out comments, literals and members.
    ///
    /// # Panics
    ///
    /// When a word is missing or one of those is read as a word.
    #[test]
    fn words_skip_comments_literals_and_members() {
        let text = "// signature: uint64_t f(uint64_t a1)\n\
                    uint64_t g; // @ 0x10 h_hidden\n\
                    return h_is_odd(a1 - 1) + p->op_add + s.op_sub + puts(\"op_mul(\");\n";
        assert_eq!(
            words(text),
            [
                "uint64_t", "g", "return", "h_is_odd", "a1", "p", "s", "puts"
            ]
        );
        assert_eq!(code_of("x = \"//\"; // c"), "x = \"//\"; ");
    }

    /// A signature reads into a prototype that prints back as written,
    /// and one that does not name the function is refused.
    ///
    /// # Panics
    ///
    /// When a prototype is misread.
    #[test]
    fn a_signature_reads_into_a_prototype() {
        let p = parse_proto("uint32_t op_add(uint64_t a1, const char *s)", "op_add").unwrap();
        assert_eq!(p.params.len(), 2);
        let mut out = String::new();
        cir::print_items(&[Item::Extern(p)], &mut out);
        assert_eq!(out, "extern uint32_t op_add(uint64_t a1, const char *s);\n");
        let p = parse_proto("char *f(void)", "f").unwrap();
        assert!(p.params.is_empty());
        let mut out = String::new();
        cir::print_items(&[Item::Extern(p)], &mut out);
        assert_eq!(out, "extern char *f(void);\n");
        assert!(parse_proto("uint64_t (*)(uint64_t)", "f").is_none());
        assert!(parse_proto("uint64_t xf(uint64_t)", "f").is_none());
        assert!(plain_type("const char *") && plain_type("uint64_t"));
        assert!(!plain_type("HANDLE") && !plain_type("FILE *"));
    }

    /// A signature naming two parameters alike keeps their types only.
    ///
    /// # Panics
    ///
    /// When a name survives.
    #[test]
    fn a_signature_with_a_repeated_name_loses_its_names() {
        let p = parse_proto("char *f(void *d, size_t n, void *d)", "f").unwrap();
        let mut out = String::new();
        cir::print_items(&[Item::Extern(p)], &mut out);
        assert_eq!(out, "extern char *f(void *, size_t, void *);\n");
    }

    /// A name the C implementation declares is recognized: a standard
    /// function, a reserved name and one the type library knows.
    ///
    /// # Panics
    ///
    /// When one is missed or a program's own name is taken for one.
    #[test]
    fn the_implementation_s_names_are_recognized() {
        for name in ["_exit", "exit", "sqrt", "__scrt_fastfail", "strlen"] {
            assert!(implementation_named(name, BinaryFormat::Pe), "{name}");
        }
        for name in ["h_is_odd", "op_add", "sub_401000"] {
            assert!(!implementation_named(name, BinaryFormat::Elf), "{name}");
        }
    }

    /// The C library's `stderr` a text reads is declared with the type
    /// the headers give it, and `FILE` before it, the signature's use of
    /// `FILE` counted; a PE's library names no such object.
    ///
    /// # Panics
    ///
    /// When a declaration is missing or made for the wrong platform.
    #[test]
    fn the_library_s_data_and_types_are_declared() {
        let mut ix = Index::default();
        ix.data.insert("stderr".to_owned(), 0x4040);
        let text = "// signature: int f(FILE *s, time_t t)\n\
                    \n\
                    fputs(\"x\", *(uint64_t*)&stderr);\n";
        let mut out = String::new();
        let items = library_items(
            text,
            BinaryFormat::Elf,
            &BTreeMap::new(),
            &ix,
            "f",
            &BTreeMap::new(),
        );
        cir::print_items(&items, &mut out);
        assert_eq!(
            out,
            "#define FILE struct _IO_FILE\n#define time_t long\nextern FILE* stderr;\n"
        );
        assert!(
            library_items(
                text,
                BinaryFormat::Pe,
                &BTreeMap::new(),
                &ix,
                "f",
                &BTreeMap::new()
            )
            .is_empty()
        );
    }

    /// A constant the type library names in the text is defined by its
    /// value on the binary's platform, and `nullptr` for a C before C23.
    ///
    /// # Panics
    ///
    /// When a constant is left undefined or given the other platform's
    /// value.
    #[test]
    fn the_library_s_constants_are_defined() {
        let text = "// signature: int f(char *a1)\n\
                    \n\
                    if (a1 == nullptr) {\n  signal(SIGALRM, 0);\n}\n\
                    return open(a1, O_RDWR);\n";
        let mut out = String::new();
        let items = library_items(
            text,
            BinaryFormat::Elf,
            &BTreeMap::new(),
            &Index::default(),
            "f",
            &BTreeMap::new(),
        );
        cir::print_items(&items, &mut out);
        assert_eq!(
            out,
            "#define nullptr ((void *)0)\n#define SIGALRM 14\n#define O_RDWR 2\n"
        );
    }

    /// A typedef the debug information states is defined where the text
    /// spells a type with it.
    ///
    /// So is each typedef its definition names; a word that names a
    /// variable or a tag is no type, a standard header's type keeps the
    /// header's definition, and an enumeration is an `int`.
    ///
    /// # Panics
    ///
    /// When a typedef is left undefined or a variable's name is defined.
    #[test]
    fn the_debug_typedefs_a_text_spells_are_defined() {
        let typedefs: BTreeMap<String, String> = [
            ("z_streamp", "z_stream *"),
            ("z_stream", "struct z_stream_s"),
            ("z_stream_s", "int"),
            ("uLong", "unsigned long"),
            ("buffer", "int"),
            ("size_t", "long unsigned int"),
            ("code_t", "enum code_e"),
        ]
        .into_iter()
        .map(|(n, t)| (n.to_owned(), t.to_owned()))
        .collect();
        let text = "// signature: code_t f(z_streamp strm, char *buffer, size_t n)\n\
                    uLong var1;\n\
                    \n\
                    var1 = buffer[0];\n";
        let mut out = String::new();
        let items = library_items(
            text,
            BinaryFormat::Elf,
            &typedefs,
            &Index::default(),
            "f",
            &BTreeMap::new(),
        );
        cir::print_items(&items, &mut out);
        assert_eq!(
            out,
            "#define code_t int\n#define z_streamp z_stream *\n#define z_stream struct z_stream_s\n#define uLong unsigned long\n"
        );
    }

    /// A Linux text's read through `fs` declares the thread block's
    /// address `fs` stands for; a PE's has no such convention.
    ///
    /// # Panics
    ///
    /// When the block is left undeclared or declared for a PE.
    #[test]
    fn the_thread_block_is_declared_on_linux() {
        let text = "// signature: uint64_t f(void)\n\
                    \n\
                    return *(uint64_t*)(fs + 0x28);\n";
        let mut out = String::new();
        let items = library_items(
            text,
            BinaryFormat::Elf,
            &BTreeMap::new(),
            &Index::default(),
            "f",
            &BTreeMap::new(),
        );
        cir::print_items(&items, &mut out);
        assert_eq!(out, "#define fs (*(uint64_t __seg_fs *)0)\n");
        assert!(
            library_items(
                text,
                BinaryFormat::Pe,
                &BTreeMap::new(),
                &Index::default(),
                "f",
                &BTreeMap::new()
            )
            .is_empty()
        );
    }

    /// A call's arguments are counted at its own depth.
    ///
    /// # Panics
    ///
    /// When a count is wrong.
    #[test]
    fn a_call_counts_its_arguments() {
        let text = "x = f(g(a, b), c) + f() + p->f(a);\n";
        assert_eq!(call_arities(text, "f"), [2, 0]);
    }

    /// A callee is declared by its own signature, and every way the text
    /// contradicts it is told.
    ///
    /// A variable list takes any further arguments, a type the text cannot
    /// spell declares nothing, and a C library type name is defined first.
    /// A POSIX function the text calls is declared as the type library
    /// states it.
    ///
    /// # Panics
    ///
    /// When a declaration is written, left out or noted otherwise.
    #[test]
    fn callees_are_declared_by_their_own_signatures() {
        let text = "x = sub_1(a1, a2);\nsub_1(x, 0);\nreturn dcgettext(NULL, \"a\", 5);\n";
        let decl = |text: &str, sig: &str| {
            own_prototype(&Caller::of(text), "sub_1", sig, BinaryFormat::Elf)
        };
        let plain = |d: &str| Some((format!("{d}\n"), Vec::new()));
        let noted = |d: &str, n: &'static str| Some((format!("{d}\n"), vec![n]));
        assert_eq!(
            decl(text, "uint32_t sub_1(uint32_t a1, char *a2)"),
            plain("extern uint32_t sub_1(uint32_t a1, char *a2);")
        );
        assert_eq!(
            decl(text, "uint32_t sub_1(uint32_t a1)"),
            noted(
                "extern uint32_t sub_1(uint32_t a1);",
                "a call passes another argument count than its signature takes"
            )
        );
        assert_eq!(
            decl(text, "uint32_t sub_1(uint32_t a1, ...)"),
            plain("extern uint32_t sub_1(uint32_t a1, ...);")
        );
        assert_eq!(
            decl(text, "uint32_t sub_1(uint32_t a1, char *a2, int a3, ...)").map(|d| d.1),
            Some(vec![
                "a call passes another argument count than its signature takes"
            ])
        );
        assert_eq!(
            decl(text, "void sub_1(uint32_t a1, char *a2)"),
            noted(
                "extern void sub_1(uint32_t a1, char *a2);",
                "the text reads a result its signature does not return"
            )
        );
        assert_eq!(
            decl("sub_1(a1, 0);\n", "void sub_1(uint32_t a1, char *a2)"),
            plain("extern void sub_1(uint32_t a1, char *a2);")
        );
        let declared = "extern void sub_2(void);\nextern void *sub_3(uint64_t a1);\nsub_2();\nx = sub_3(a1);\n";
        let elf = BinaryFormat::Elf;
        let declared = Caller::of(declared);
        assert!(own_prototype(&declared, "sub_2", "void sub_2(void)", elf).is_some());
        assert!(own_prototype(&declared, "sub_3", "void *sub_3(uint64_t a1)", elf).is_some());
        assert_eq!(decl(text, "code_t sub_1(uint32_t a1, char *a2)"), None);
        let typed = "#define code_t int\nx = sub_1(a1, a2);\n";
        assert!(decl(typed, "code_t sub_1(uint32_t a1, char *a2)").is_some());
        assert!(decl(text, "uint32_t sub_1(struct node *a1, char *a2)").is_some());
        assert_eq!(
            decl(text, "uint32_t sub_1(FILE *a1, FILE *a2)"),
            plain("#define FILE struct _IO_FILE\nextern uint32_t sub_1(FILE *a1, FILE *a2);")
        );
        let pe = own_prototype(
            &Caller::of(text),
            "sub_1",
            "uint32_t sub_1(FILE *a1, char *a2)",
            BinaryFormat::Pe,
        );
        assert_eq!(pe, None);
        assert_eq!(
            decl(
                text,
                "uint64_t sub_1(uint64_t a1, uint64_t (*a2)(uint64_t))"
            ),
            plain("extern uint64_t sub_1(uint64_t a1, uint64_t (*a2)(uint64_t));")
        );
        let passed = "// signature: uint64_t f(uint64_t a1)\nreturn sub_1(a1, 0);\n";
        assert_eq!(
            decl(passed, "uint32_t sub_1(uint64_t a1, char *a2)").map(|d| d.1),
            Some(vec!["the text returns its result as another type"])
        );
        assert_eq!(
            decl(passed, "uint64_t sub_1(uint64_t a1, char *a2)").map(|d| d.1),
            Some(Vec::new())
        );
        assert_eq!(
            decl("x = sub_1(a1);\n", "void sub_1(uint32_t a1, char *a2)").map(|d| d.1),
            Some(vec![
                "a call passes another argument count than its signature takes",
                "the text reads a result its signature does not return",
            ])
        );
        assert_eq!(
            platform_declarations(text, BinaryFormat::Elf),
            ["extern char *dcgettext(const char *domainname, const char *msgid, int category);"]
        );
        assert!(platform_declarations(text, BinaryFormat::Pe).is_empty());
    }

    /// A warning claims only what the text shows.
    ///
    /// A call returned with more after it is no result returned as
    /// another type, and a call
    /// whose value is cast away, dropped by a comma or used as an operand
    /// is not counted as a read.
    ///
    /// # Panics
    ///
    /// When a warning is given.
    #[test]
    fn a_warning_claims_only_what_the_text_shows() {
        let decl = |text: &str, sig: &str| {
            own_prototype(&Caller::of(text), "sub_1", sig, BinaryFormat::Elf).map(|d| d.1)
        };
        assert_eq!(
            decl(
                "// signature: uint64_t f(uint64_t a1)\nreturn sub_1(a1, 0) + 1;\n",
                "uint32_t sub_1(uint64_t a1, char *a2)"
            ),
            Some(Vec::new())
        );
        for discarded in [
            "(void)sub_1(a1, 0);\n",
            "x = (sub_1(a1, 0), 1);\n",
            "y = z + sub_1(a1, 0);\n",
        ] {
            assert_eq!(
                decl(discarded, "void sub_1(uint32_t a1, char *a2)"),
                Some(Vec::new()),
                "{discarded}"
            );
        }
    }
}
