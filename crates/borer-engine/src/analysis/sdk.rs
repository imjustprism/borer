//! The SDK type library: full prototypes of the Windows API, the kernel
//! and the C runtime, the typedefs they spell and the structures they
//! point at.
//!
//! [`typelib`](super::typelib) holds the curated rows an agent reads most,
//! with their constant groups. This is the wide layer under it: what
//! `scripts/dev/sdklib.py` restates from the Windows SDK headers with
//! clang, as facts (a name, a calling convention, parameter types and
//! names, a typedef's representation, a structure's field names, types and
//! offsets on x64 and x86) and no header text. `sdk/manifest.tsv` records
//! the SDK and clang versions, the headers each unit includes and the row
//! counts; every declaration was compiled beside the headers it came from,
//! and the few clang rejected are named there and left out.
//!
//! The tables are interned to stay small: `words.tsv` and `names.tsv` list
//! each spelled type and each parameter or field name once, most used
//! first, and the rows cite them by a base-36 index.
//!
//! * `functions.tsv` - name, convention and origin, the return type's
//!   word, then `type.name` per parameter and `...` for a variable list.
//! * `types.tsv` - a typedef, what the machine passes it as (`-` for a
//!   structure by value), the structure under it and the pointers over it.
//! * `structs.tsv` - a tag, its size on x64 and on x86, then
//!   `name.type.off64.off32` per field.
//! * `interfaces.tsv` - a COM interface of the DirectX headers, its IID,
//!   then its methods in vtable slot order, inherited ones first, each with
//!   the interface it hands back through a parameter ([`Out`]).

use std::collections::BTreeMap;
use std::sync::{LazyLock, OnceLock};

use super::typelib::{Conv, Decl, Os, Param};

/// Where a declaration's header sits in the SDK.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum Origin {
    /// A user-mode Windows API (`um`, `shared`).
    User,
    /// A kernel-mode API (`km`).
    Kernel,
    /// The C runtime's own functions (`ucrt`, `vcruntime`).
    Runtime,
    /// A C standard function whose types mean the same on every platform.
    Standard,
}

impl Origin {
    /// Reads the table's letter for an origin.
    ///
    /// # Arguments
    ///
    /// * `c` - `u`, `k`, `r` or `c`.
    fn of(c: char) -> Option<Self> {
        match c {
            'u' => Some(Self::User),
            'k' => Some(Self::Kernel),
            'r' => Some(Self::Runtime),
            'c' => Some(Self::Standard),
            _ => None,
        }
    }

    /// The platform whose binaries call a declaration of this origin.
    fn os(self) -> Os {
        match self {
            Self::User | Self::Kernel | Self::Runtime => Os::Win,
            Self::Standard => Os::C,
        }
    }
}

/// One field of a structure.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Field {
    /// The field's name.
    pub name: &'static str,
    /// Its C type as the header spells it (`DWORD`, `WCHAR[260]`).
    pub ty: &'static str,
    /// Its offset in bytes on x64.
    pub off64: u64,
    /// Its offset in bytes on x86, `None` when the x86 layout lacks it.
    pub off32: Option<u64>,
}

/// One structure or union the declarations point at.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Struct {
    /// Its tag (`_STARTUPINFOW`).
    pub tag: &'static str,
    /// Its size in bytes on x64.
    pub size64: u64,
    /// Its size in bytes on x86, `None` when x86 does not define it.
    pub size32: Option<u64>,
    /// Its named fields by ascending x64 offset; an anonymous member's
    /// fields stand in for it, bit fields are left out.
    pub fields: Vec<Field>,
}

impl Struct {
    /// Returns the structure's size in bytes for a machine word.
    ///
    /// # Arguments
    ///
    /// * `word` - The pointer width in bytes, 4 or 8.
    ///
    /// # Returns
    ///
    /// The size, `None` when that machine does not define the structure
    /// or its size reads 0, which states no size.
    #[must_use]
    pub fn size_at(&self, word: u64) -> Option<u64> {
        (if word == 8 {
            Some(self.size64)
        } else {
            self.size32
        })
        .filter(|&n| n > 0)
    }

    /// Returns the fields at their offsets for a machine word.
    ///
    /// # Arguments
    ///
    /// * `word` - The pointer width in bytes, 4 or 8.
    ///
    /// # Returns
    ///
    /// `(offset, field)` pairs, empty on x86 when the structure has no x86
    /// layout.
    #[must_use]
    pub fn at(&self, word: u64) -> Vec<(u64, Field)> {
        if word == 8 {
            return self.fields.iter().map(|f| (f.off64, *f)).collect();
        }
        if self.size32.is_none() {
            return Vec::new();
        }
        self.fields
            .iter()
            .filter_map(|f| Some((f.off32?, *f)))
            .collect()
    }
}

/// What a typedef stands for.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Typedef {
    /// What the machine passes it as, a `ctypes.tsv` word; `None` for a
    /// structure by value.
    pub pass: Option<&'static str>,
    /// The structure under it, if any.
    pub tag: Option<&'static str>,
    /// The pointers over that structure (1 for `LPSTARTUPINFOW`).
    pub stars: usize,
}

/// Reads a base-36 index.
///
/// # Arguments
///
/// * `text` - The index's digits.
fn index(text: &str) -> Option<usize> {
    usize::from_str_radix(text, 36).ok()
}

/// The spelled types, by index (`words.tsv`).
static WORDS: LazyLock<Vec<&'static str>> =
    LazyLock::new(|| include_str!("sdk/words.tsv").lines().collect());

/// The parameter and field names, by index (`names.tsv`); `-` is none.
static NAMES: LazyLock<Vec<&'static str>> =
    LazyLock::new(|| include_str!("sdk/names.tsv").lines().collect());

/// Returns the spelled type at an index.
///
/// # Arguments
///
/// * `text` - The base-36 index.
fn word(text: &str) -> Option<&'static str> {
    WORDS.get(index(text)?).copied()
}

/// Returns the name at an index, empty for none.
///
/// # Arguments
///
/// * `text` - The base-36 index.
fn name(text: &str) -> Option<&'static str> {
    NAMES
        .get(index(text)?)
        .map(|n| if *n == "-" { "" } else { *n })
}

/// Reads one row of `functions.tsv`.
///
/// # Arguments
///
/// * `line` - The row.
fn decl_of(line: &'static str) -> Option<Decl> {
    let mut cols = line.split('\t');
    let fn_name = cols.next()?;
    let mut flags = cols.next()?.chars();
    let conv = match flags.next()? {
        's' => Conv::Stdcall,
        'f' => Conv::Fastcall,
        'c' => Conv::Cdecl,
        _ => return None,
    };
    let origin = Origin::of(flags.next()?)?;
    let ret = word(cols.next()?)?;
    let mut params = Vec::new();
    let mut variadic = false;
    for col in cols {
        if col == "..." {
            variadic = true;
            continue;
        }
        let (ty, pname) = col.split_once('.')?;
        params.push(Param {
            ty: word(ty)?,
            name: name(pname)?,
            group: None,
        });
    }
    Some(Decl {
        name: fn_name,
        os: origin.os(),
        ret,
        ret_group: None,
        params,
        variadic,
        conv,
    })
}

/// One row of `functions.tsv`: the function's name, the row, and the
/// declaration the row reads as, read the first time it is asked for.
type Row = (&'static str, &'static str, OnceLock<Option<Decl>>);

/// The declarations' rows, sorted by name (`functions.tsv`).
///
/// Reading every row into a [`Decl`] up front cost the first decompile
/// of a process milliseconds for the few declarations it reads, so only
/// the names are split out here and a row is read when it is first asked
/// for ([`decl`]).
static DECLS: LazyLock<Vec<Row>> = LazyLock::new(|| {
    include_str!("sdk/functions.tsv")
        .lines()
        .map(|line| {
            let name = line.split_once('\t').map_or(line, |(n, _)| n);
            (name, line, OnceLock::new())
        })
        .collect()
});

/// Returns the declaration a row of [`DECLS`] reads as, reading it the
/// first time.
///
/// # Arguments
///
/// * `row` - The row.
///
/// # Returns
///
/// The declaration, or `None` when the row does not read as one.
fn decl(row: &'static Row) -> Option<&'static Decl> {
    row.2.get_or_init(|| decl_of(row.1)).as_ref()
}

/// The typedefs the declarations and fields spell (`types.tsv`).
static TYPES: LazyLock<BTreeMap<&'static str, Typedef>> = LazyLock::new(|| {
    include_str!("sdk/types.tsv")
        .lines()
        .filter_map(|line| {
            let mut cols = line.split('\t');
            let (n, pass, tag, stars) = (cols.next()?, cols.next()?, cols.next()?, cols.next()?);
            Some((
                n,
                Typedef {
                    pass: (pass != "-").then_some(pass),
                    tag: (tag != "-").then_some(tag),
                    stars: stars.parse().ok()?,
                },
            ))
        })
        .collect()
});

/// The structures, by tag (`structs.tsv`).
static STRUCTS: LazyLock<BTreeMap<&'static str, Struct>> = LazyLock::new(|| {
    include_str!("sdk/structs.tsv")
        .lines()
        .filter_map(|line| {
            let mut cols = line.split('\t');
            let tag = cols.next()?;
            let size64 = cols.next()?.parse().ok()?;
            let size32 = cols.next()?.parse().ok();
            let fields = cols
                .filter_map(|col| {
                    let mut parts = col.split('.');
                    Some(Field {
                        name: name(parts.next()?)?,
                        ty: word(parts.next()?)?,
                        off64: parts.next()?.parse().ok()?,
                        off32: parts.next()?.parse().ok(),
                    })
                })
                .collect();
            Some((
                tag,
                Struct {
                    tag,
                    size64,
                    size32,
                    fields,
                },
            ))
        })
        .collect()
});

/// The interface a parameter hands back an object of.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Out {
    /// This interface: the parameter is an `Iface **`.
    Iface(&'static str),
    /// The one the IID at this parameter position names: a `void **`.
    ByIid(usize),
}

/// One method of a COM interface.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Method {
    /// The method's name.
    pub name: &'static str,
    /// What its parameters hand back, by position counted after `this`.
    pub outs: Vec<(usize, Out)>,
}

/// A COM interface: its IID and its vtable.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Interface {
    /// The interface's name (`IDirect3D9`).
    pub name: &'static str,
    /// Its IID, `None` when the headers define none.
    pub iid: Option<Guid>,
    /// Its methods by vtable slot.
    pub methods: Vec<Method>,
}

/// A GUID as the 16 bytes a binary holds; it prints in registry form.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Guid([u8; 16]);

impl Guid {
    /// Reads a GUID from the 16 bytes a binary holds. Outside this table
    /// only the decompiler's reader of a program's GUIDs builds one.
    ///
    /// # Arguments
    ///
    /// * `bytes` - The bytes; any length but 16 is no GUID.
    pub(crate) fn from_bytes(bytes: &[u8]) -> Option<Guid> {
        Some(Guid(bytes.try_into().ok()?))
    }
}

impl std::fmt::Display for Guid {
    /// Writes the GUID as `StringFromGUID2` and the registry do:
    /// `{XXXXXXXX-XXXX-XXXX-XXXX-XXXXXXXXXXXX}`, uppercase.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let [a0, a1, a2, a3, b0, b1, c0, c1, d0, d1, e @ ..] = self.0;
        write!(
            f,
            "{{{:08X}-{:04X}-{:04X}-{d0:02X}{d1:02X}-",
            u32::from_le_bytes([a0, a1, a2, a3]),
            u16::from_le_bytes([b0, b1]),
            u16::from_le_bytes([c0, c1]),
        )?;
        e.iter().try_for_each(|x| write!(f, "{x:02X}"))?;
        f.write_str("}")
    }
}

/// Reads a GUID in registry form.
///
/// # Arguments
///
/// * `text` - `xxxxxxxx-xxxx-xxxx-xxxx-xxxxxxxxxxxx`.
fn guid(text: &str) -> Option<Guid> {
    let hex: String = text.chars().filter(|c| *c != '-').collect();
    if hex.len() != 32 {
        return None;
    }
    let mut b = u128::from_str_radix(&hex, 16).ok()?.to_be_bytes();
    b.get_mut(..4)?.reverse();
    b.get_mut(4..6)?.reverse();
    b.get_mut(6..8)?.reverse();
    Some(Guid(b))
}

/// Reads one method column of `interfaces.tsv`: `Name`, then `:k=Iface`
/// or `:k=?j` per parameter that hands back an object.
///
/// # Arguments
///
/// * `col` - The column.
fn method_of(col: &'static str) -> Option<Method> {
    let mut parts = col.split(':');
    let name = parts.next()?;
    let outs = parts
        .map(|p| {
            let (k, v) = p.split_once('=')?;
            let out = match v.strip_prefix('?') {
                Some(j) => Out::ByIid(j.parse().ok()?),
                None => Out::Iface(v),
            };
            Some((k.parse().ok()?, out))
        })
        .collect::<Option<_>>()?;
    Some(Method { name, outs })
}

/// The COM interfaces, by name (`interfaces.tsv`).
static INTERFACES: LazyLock<BTreeMap<&'static str, Interface>> = LazyLock::new(|| {
    include_str!("sdk/interfaces.tsv")
        .lines()
        .filter_map(|line| {
            let mut cols = line.split('\t');
            let name = cols.next()?;
            let iid = cols.next()?;
            let methods = cols.map(method_of).collect::<Option<_>>()?;
            let iid = if iid == "-" { None } else { Some(guid(iid)?) };
            Some((name, Interface { name, iid, methods }))
        })
        .collect()
});

/// Returns a COM interface by name.
///
/// # Arguments
///
/// * `name` - The interface's name (`IDirect3DDevice9`).
#[must_use]
pub fn interface(name: &str) -> Option<&'static Interface> {
    INTERFACES.get(name)
}

/// The COM interfaces the headers give an IID, by the IID.
static BY_IID: LazyLock<BTreeMap<Guid, &'static Interface>> = LazyLock::new(|| {
    INTERFACES
        .values()
        .filter_map(|i| Some((i.iid?, i)))
        .collect()
});

/// Returns the COM interface an IID names.
///
/// # Arguments
///
/// * `iid` - The IID.
#[must_use]
pub(crate) fn interface_of_iid(iid: &Guid) -> Option<&'static Interface> {
    BY_IID.get(iid).copied()
}

/// Returns the COM interface a type points at through `depth` pointers.
///
/// # Arguments
///
/// * `spelled` - The type (`IDirect3D9 *`, `LPDIRECTSOUND8 *`).
/// * `depth` - 1 for an interface pointer, 2 for an out-parameter.
#[must_use]
pub fn pointed_interface(spelled: &str, depth: usize) -> Option<&'static Interface> {
    let (base, stars) = super::typelib::base_of(spelled);
    let (tag, under) = match TYPES.get(base.as_str()) {
        Some(t) => (t.tag?, t.stars),
        None => (base.as_str(), 0),
    };
    (stars + under == depth).then(|| interface(tag)).flatten()
}

/// Tells whether a parameter type is one pointer to a GUID.
///
/// That is `REFIID` or `REFCLSID` as the curated library spells them, or
/// any type the headers resolve to one `_GUID *` (`const IID *`,
/// `LPCLSID`, `LPCGUID`).
///
/// # Arguments
///
/// * `spelled` - The type as a declaration spells it.
#[must_use]
pub fn guid_pointer(spelled: &str) -> bool {
    if matches!(spelled, "REFIID" | "REFCLSID") {
        return true;
    }
    let (base, stars) = super::typelib::base_of(spelled);
    let (tag, under) = TYPES
        .get(base.as_str())
        .map_or((Some(base.as_str()), 0), |t| (t.tag, t.stars));
    tag == Some("_GUID") && stars + under == 1
}

/// Returns what a function's parameters hand back: an `Iface **`, or a
/// `void **` an IID beside it names.
///
/// That IID is the function's one `REFIID`, wherever it stands
/// (`DirectDrawCreateEx` takes it last), else the last GUID pointer before
/// the `void **` ([`guid_pointer`]): the headers' table spells a class and
/// an IID alike, and the class comes first.
///
/// # Arguments
///
/// * `types` - The parameter types as spelled, in order.
#[must_use]
pub fn outs_of(types: &[&str]) -> Vec<(usize, Out)> {
    let stated = types
        .iter()
        .position(|t| *t == "REFIID")
        .filter(|_| types.iter().filter(|t| **t == "REFIID").count() == 1);
    types
        .iter()
        .enumerate()
        .filter_map(|(k, t)| match pointed_interface(t, 2) {
            Some(i) => Some((k, Out::Iface(i.name))),
            None => {
                let before = || types.get(..k)?.iter().rposition(|t| guid_pointer(t));
                let riid = stated.or_else(before);
                matches!(*t, "void **" | "LPVOID *" | "PVOID *").then_some((k, Out::ByIid(riid?)))
            }
        })
        .collect()
}

/// Returns the SDK declaration of a function a binary of a platform calls.
///
/// # Arguments
///
/// * `fn_name` - The function's bare name, matched exactly.
/// * `serves` - Tells whether a declaration's platform is the caller's.
///
/// # Returns
///
/// The declaration, or `None` when the SDK declares none the caller's
/// platform calls.
pub fn declared(fn_name: &str, serves: impl Fn(Os) -> bool) -> Option<&'static Decl> {
    let at = DECLS.partition_point(|row| row.0 < fn_name);
    DECLS
        .get(at)
        .filter(|row| row.0 == fn_name)
        .and_then(decl)
        .filter(|d| serves(d.os))
}

/// Returns what a typedef the SDK spells stands for.
///
/// # Arguments
///
/// * `type_name` - The typedef's name (`DWORD`, `LPSTARTUPINFOW`).
#[must_use]
pub fn typedef(type_name: &str) -> Option<&'static Typedef> {
    TYPES.get(type_name)
}

/// Returns every typedef the SDK spells, by name.
#[must_use]
pub(crate) fn typedefs() -> &'static BTreeMap<&'static str, Typedef> {
    &TYPES
}

/// Returns every structure, by tag.
#[must_use]
pub(crate) fn structures() -> &'static BTreeMap<&'static str, Struct> {
    &STRUCTS
}

/// Returns every COM interface, by name.
#[must_use]
pub(crate) fn interfaces() -> &'static BTreeMap<&'static str, Interface> {
    &INTERFACES
}

/// Returns a structure by its tag.
///
/// # Arguments
///
/// * `tag` - The tag (`_STARTUPINFOW`).
#[must_use]
pub fn structure(tag: &str) -> Option<&'static Struct> {
    STRUCTS.get(tag)
}

/// Returns the structure a pointer type points at.
///
/// # Arguments
///
/// * `spelled` - The type as a declaration spells it (`LPSTARTUPINFOW`,
///   `STARTUPINFOW *`, `struct _STARTUPINFOW *`).
///
/// # Returns
///
/// The structure, or `None` when the type is not one pointer to an SDK
/// structure.
#[must_use]
pub fn pointee(spelled: &str) -> Option<&'static Struct> {
    let (base, stars) = super::typelib::base_of(spelled);
    let (tag, under) = match TYPES.get(base.as_str()) {
        Some(t) => (t.tag?, t.stars),
        None => (*STRUCTS.get_key_value(base.as_str())?.0, 0),
    };
    (stars + under == 1).then(|| STRUCTS.get(tag)).flatten()
}

/// Spells a declaration as C that compiles beside the SDK headers.
///
/// The name is parenthesized so a function-like macro of the same name
/// (`__isascii`) does not expand, a function pointer parameter carries its
/// name inside its declarator, and an unnamed parameter is `aN`. Only a
/// convention other than the default `__cdecl` is spelled, so a C library
/// row compiles beside a compiler that has no `__cdecl` keyword.
///
/// # Arguments
///
/// * `decl` - The declaration.
///
/// # Returns
///
/// One line, `RET (CONV NAME)(PARAMS);`, `RET (NAME)(PARAMS);` for
/// `__cdecl`.
#[must_use]
pub fn spell(decl: &Decl) -> String {
    let conv = match decl.conv {
        Conv::Cdecl => "",
        Conv::Stdcall => "__stdcall ",
        Conv::Fastcall => "__fastcall ",
    };
    let mut params: Vec<String> = decl
        .params
        .iter()
        .enumerate()
        .map(|(i, p)| {
            let n = if p.name.is_empty() {
                format!("a{}", i + 1)
            } else {
                p.name.to_owned()
            };
            declarator(p.ty, &n)
        })
        .collect();
    if decl.variadic {
        params.push("...".to_owned());
    }
    let list = if params.is_empty() {
        "void".to_owned()
    } else {
        params.join(", ")
    };
    format!("{} ({conv}{})({list});", decl.ret, decl.name)
}

/// Spells `ty name` as a C declarator.
///
/// # Arguments
///
/// * `ty` - The type as spelled.
/// * `n` - The declared name.
fn declarator(ty: &str, n: &str) -> String {
    if ty.contains("(*)") {
        ty.replacen("(*)", &format!("(*{n})"), 1)
    } else if ty.ends_with('*') {
        format!("{ty}{n}")
    } else {
        format!("{ty} {n}")
    }
}

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests {
    use super::{
        BY_IID, DECLS, Guid, INTERFACES, NAMES, Out, STRUCTS, TYPES, WORDS, decl, declared, guid,
        guid_pointer, interface, interface_of_iid, outs_of, pointed_interface, pointee, spell,
        structure, typedef,
    };
    use crate::analysis::typelib::{Conv, Os};

    /// Every row of the tables parses, the declarations are sorted and
    /// unique for the search, and every index resolves.
    #[test]
    fn the_tables_parse_whole() {
        let lines = |t: &str| t.lines().count();
        assert_eq!(
            DECLS.iter().filter_map(decl).count(),
            lines(include_str!("sdk/functions.tsv"))
        );
        assert_eq!(TYPES.len(), lines(include_str!("sdk/types.tsv")));
        assert_eq!(STRUCTS.len(), lines(include_str!("sdk/structs.tsv")));
        assert_eq!(WORDS.len(), lines(include_str!("sdk/words.tsv")));
        assert_eq!(NAMES.len(), lines(include_str!("sdk/names.tsv")));
        assert!(DECLS.windows(2).all(|w| w[0].0 < w[1].0));
        assert!(DECLS.len() > 10_000, "{}", DECLS.len());
        for s in STRUCTS.values() {
            assert!(
                s.fields.windows(2).all(|w| w[0].off64 <= w[1].off64),
                "{}",
                s.tag
            );
            assert!(s.fields.iter().all(|f| f.off64 <= s.size64), "{}", s.tag);
        }
    }

    /// A user-mode, a kernel and a runtime declaration carry their
    /// parameter names, types and convention.
    #[test]
    fn declarations_carry_names_types_and_convention() {
        let win = |o: Os| o == Os::Win;
        let create = declared("CreateProcessW", win).expect("CreateProcessW");
        assert_eq!(create.conv, Conv::Stdcall);
        assert_eq!(create.ret, "BOOL");
        let names: Vec<&str> = create.params.iter().map(|p| p.name).collect();
        assert_eq!(names.len(), 10);
        assert_eq!(names.get(8), Some(&"lpStartupInfo"));
        let nt = declared("ZwClose", win).expect("km");
        assert_eq!(
            (nt.conv, nt.params.first().map(|p| p.ty)),
            (Conv::Stdcall, Some("HANDLE"))
        );
        let fast = declared("IofCallDriver", win).expect("km");
        assert_eq!(fast.conv, Conv::Fastcall);
        let fopen = declared("_wfopen", win).expect("crt");
        assert_eq!(fopen.conv, Conv::Cdecl);
        assert_eq!(fopen.params.first().map(|p| p.name), Some("FileName"));
        let printf = declared("printf", |o| o == Os::C).expect("standard");
        assert!(printf.variadic);
        assert!(declared("CreateProcessW", |o| o == Os::C).is_none());
    }

    /// Pointer types reach their structure through a typedef or a tag, and
    /// the layout differs by word.
    #[test]
    fn pointers_reach_their_structures() {
        let si = pointee("LPSTARTUPINFOW").expect("LPSTARTUPINFOW");
        assert_eq!(
            (si.tag, si.size64, si.size32),
            ("_STARTUPINFOW", 104, Some(68))
        );
        assert_eq!(
            pointee("struct _STARTUPINFOW *").map(|s| s.tag),
            Some("_STARTUPINFOW")
        );
        assert!(pointee("LPCRITICAL_SECTION").is_some());
        assert!(pointee("LPSTARTUPINFOW *").is_none());
        let at64 = si.at(8);
        let at32 = si.at(4);
        let find = |v: &[(u64, super::Field)], n: &str| {
            v.iter().find(|(_, f)| f.name == n).map(|(o, _)| *o)
        };
        assert_eq!(find(&at64, "hStdError"), Some(96));
        assert_eq!(find(&at32, "hStdError"), Some(64));
        assert_eq!(typedef("SIZE_T").and_then(|t| t.pass), Some("word"));
        assert!(structure("_RTL_CRITICAL_SECTION").is_some());
    }

    /// Every interface row parses, every interface a method hands back is
    /// one of the table, and a method's slot is its place in the header's
    /// vtable, inherited methods first.
    #[test]
    fn interfaces_carry_their_slots_and_iids() {
        assert_eq!(
            INTERFACES.len(),
            include_str!("sdk/interfaces.tsv").lines().count()
        );
        for i in INTERFACES.values() {
            for (_, out) in i.methods.iter().flat_map(|m| &m.outs) {
                if let Out::Iface(n) = out {
                    assert!(interface(n).is_some(), "{} hands back {n}", i.name);
                }
            }
        }
        let d3d = interface("IDirect3D9").expect("d3d9.h");
        let names: Vec<&str> = d3d.methods.iter().map(|m| m.name).collect();
        assert_eq!(
            names.get(..3),
            Some(["QueryInterface", "AddRef", "Release"].as_slice())
        );
        let create = d3d.methods.get(16).expect("slot 16");
        assert_eq!(create.name, "CreateDevice");
        assert_eq!(create.outs, [(5, Out::Iface("IDirect3DDevice9"))]);
        assert_eq!(
            d3d.methods.first().map(|m| m.outs.clone()),
            Some(vec![(1, Out::ByIid(0))])
        );
        let iid = [
            0xca, 0xcb, 0xbd, 0x81, 0xd4, 0x64, 0x6d, 0x42, 0xae, 0x8d, 0xad, 0x01, 0x47, 0xf4,
            0x27, 0x5c,
        ];
        let iid = Guid::from_bytes(&iid).expect("16 bytes");
        assert_eq!(d3d.iid, Some(iid));
        assert_eq!(interface_of_iid(&iid).map(|i| i.name), Some("IDirect3D9"));
        assert_eq!(
            BY_IID.len(),
            INTERFACES.values().filter(|i| i.iid.is_some()).count()
        );
        assert_eq!(iid.to_string(), "{81BDCBCA-64D4-426D-AE8D-AD0147F4275C}");
        assert_eq!(guid("81bdcbca-64d4-426d-ae8d-ad0147f4275c"), Some(iid));
        let device = interface("IDirect3DDevice9").expect("d3d9.h");
        assert_eq!(device.methods.get(41).map(|m| m.name), Some("BeginScene"));
        assert!(interface("IDirectInputDevice8A").is_some());
        assert!(interface("IDirectSoundBuffer8").is_some());
    }

    /// A pointer type reaches its interface through a typedef or a name,
    /// and a declaration's out-parameters name what they hand back.
    #[test]
    fn declarations_name_the_interfaces_they_hand_back() {
        assert_eq!(
            pointed_interface("IDirect3D9 *", 1).map(|i| i.name),
            Some("IDirect3D9")
        );
        assert_eq!(
            pointed_interface("LPUNKNOWN", 1).map(|i| i.name),
            Some("IUnknown")
        );
        assert!(pointed_interface("IDirect3D9 *", 2).is_none());
        assert!(pointed_interface("DWORD *", 1).is_none());
        let cocreate = ["REFCLSID", "LPUNKNOWN", "DWORD", "REFIID", "LPVOID *"];
        assert_eq!(outs_of(&cocreate), [(4, Out::ByIid(3))]);
        let class_object = ["const IID *", "DWORD", "LPVOID", "const IID *", "LPVOID *"];
        assert_eq!(outs_of(&class_object), [(4, Out::ByIid(3))]);
        let ddraw = ["GUID *", "LPVOID *", "REFIID", "IUnknown *"];
        assert_eq!(outs_of(&ddraw), [(1, Out::ByIid(2))]);
        for t in [
            "const IID *",
            "LPCLSID",
            "LPCGUID",
            "struct _GUID *",
            "REFIID",
        ] {
            assert!(guid_pointer(t), "{t}");
        }
        for t in ["GUID", "LPGUID *", "IID **", "DWORD *", "REFGUID"] {
            assert!(!guid_pointer(t), "{t}");
        }
        let device = [
            "IDXGIAdapter *",
            "UINT",
            "ID3D11Device **",
            "ID3D11DeviceContext **",
        ];
        assert_eq!(
            outs_of(&device),
            [
                (2, Out::Iface("ID3D11Device")),
                (3, Out::Iface("ID3D11DeviceContext"))
            ]
        );
        assert!(outs_of(&["void **", "UINT"]).is_empty());
    }

    /// A declaration spells as C with the name shielded from macros and a
    /// function pointer's name inside its declarator.
    #[test]
    fn declarations_spell_as_c() {
        let win = |o: Os| o == Os::Win;
        let create = declared("CreateFileW", win).expect("CreateFileW");
        assert_eq!(
            spell(create),
            "HANDLE (__stdcall CreateFileW)(LPCWSTR lpFileName, DWORD dwDesiredAccess, \
             DWORD dwShareMode, LPSECURITY_ATTRIBUTES lpSecurityAttributes, \
             DWORD dwCreationDisposition, DWORD dwFlagsAndAttributes, HANDLE hTemplateFile);"
        );
        let atexit = declared("atexit", win).expect("atexit");
        assert_eq!(spell(atexit), "int (atexit)(void (*a1)(void));");
    }
}
