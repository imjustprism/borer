//! Prototypes and variables an agent states: what a function takes and
//! returns, and the names and types of its parameters and stack locals.
//!
//! Debug information (PDB, DWARF) states these for the functions it
//! covers; a stripped binary states none, and the agent reading it learns
//! them. A stated prototype is held in the overlay
//! ([`Overlay::prototypes`](super::Overlay::prototypes)) and feeds the
//! decompiler where debug information would, ahead of it: the function's
//! signature, its parameters' names and types in the body, the fields read
//! through a typed pointer parameter, and the arity and the result every
//! call to it shows. A stated variable
//! ([`Overlay::vars`](super::Overlay::vars)) names one parameter or stack
//! slot, and types it.
//!
//! A prototype is stated as C (`int __fastcall f(Player *p, uint32_t n)`),
//! parsed here at the boundary into [`Proto`]: a return type, a calling
//! convention, the parameters as type and name, and `...`. Each type is a
//! [`CType`], its base words and the pointers over them, resolved against
//! the overlay's user types and the type library's C type words where the
//! machine's view of it is asked for. Function-pointer parameters and
//! register-level conventions (`__usercall`, `@<reg>`) are refused with a
//! message naming them.

use std::collections::BTreeMap;

use super::typelib::{self, Pass};
use super::utypes::{self, TypeExpr, UserStruct, UserType};
use crate::program::BinaryFormat;

/// Most parameters one stated prototype lists.
pub const PARAMS_MAX: usize = 32;

/// Most prototypes one overlay holds.
pub const PROTOTYPES_MAX: usize = 1 << 16;

/// Most variables one overlay names, across its functions.
pub const VARS_MAX: usize = 1 << 16;

/// Furthest below the entry stack pointer a named local may sit, in bytes:
/// as far as one 32-bit x86 displacement reaches.
///
/// The text names a local at any depth its lift states, so a function with
/// a stack buffer past [`crate::dwarf::FRAME_SPAN`] still names its locals
/// `local_N` and an agent can rename them.
const LOCAL_REACH: i64 = 1 << 31;

/// A C type as an agent stated it: the words before the pointers, and the
/// pointers.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct CType {
    /// The base words as written, qualifiers kept and spaces single
    /// (`const char`, `unsigned int`, `Player`).
    pub base: String,
    /// The pointers over the base.
    pub stars: usize,
}

impl CType {
    /// Parses a type with no name in it: `const char *`, `Player*`, `u32`.
    ///
    /// # Arguments
    ///
    /// * `text` - The type as written.
    ///
    /// # Errors
    ///
    /// When the text holds no word, a word that is not an identifier, a
    /// star before every word, or more pointers than
    /// [`utypes::PTR_DEPTH_MAX`].
    pub fn parse(text: &str) -> anyhow::Result<Self> {
        let toks = tokens(text)?;
        type_of(&toks, text)
    }

    /// Spells the type: `const char *`, `int`, `Player **`.
    #[must_use]
    pub fn spell(&self) -> String {
        if self.stars == 0 {
            self.base.clone()
        } else {
            format!("{} {}", self.base, "*".repeat(self.stars))
        }
    }

    /// The base word that names a user type, qualifiers and tags dropped,
    /// when there is one word left.
    fn user_name(&self) -> Option<&str> {
        let mut words = self
            .base
            .split(' ')
            .filter(|w| !matches!(*w, "const" | "volatile" | "struct" | "union" | "enum"));
        let word = words.next()?;
        words.next().is_none().then_some(word)
    }

    /// The type in the user-type language, when the base names a user type
    /// the overlay defines: what field and enum lookups take.
    ///
    /// A qualified base (`ecs::GridCollision`) names only a user type
    /// spelled the same, never the one of its last part: `b::Cls` is not
    /// the `Cls` stated for `a::Cls`.
    ///
    /// # Arguments
    ///
    /// * `types` - The overlay's user types.
    fn as_user(&self, types: &BTreeMap<String, UserType>) -> Option<TypeExpr> {
        let name = self.user_name()?;
        types.get(name)?;
        Some(
            (0..self.stars).fold(TypeExpr::Named(name.to_owned()), |t, _| {
                TypeExpr::Ptr(Box::new(t))
            }),
        )
    }

    /// Reads what the machine passes the type as.
    ///
    /// A user type the overlay defines is followed: an enum passes as an
    /// integer of its width, a typedef as what it names. A struct passed
    /// by value, and a name neither the overlay nor the type library knows,
    /// pass as nothing known, which reads as a word in its register.
    ///
    /// # Arguments
    ///
    /// * `types` - The overlay's user types.
    /// * `word` - The machine word in bits (32 or 64).
    /// * `format` - The binary's format.
    ///
    /// # Returns
    ///
    /// The pass, or `None` when nothing says how the type passes.
    #[must_use]
    pub fn pass(
        &self,
        types: &BTreeMap<String, UserType>,
        word: u8,
        format: BinaryFormat,
    ) -> Option<Pass> {
        if self.stars > 0 {
            return Some(Pass::Pointer);
        }
        match self.as_user(types) {
            Some(ty) => user_pass(types, &ty),
            None => typelib::pass_of(&self.base, word, format),
        }
    }

    /// The user struct the type points at, through a pointer or a typedef
    /// of one: what the fields read through a value of the type are named
    /// by.
    ///
    /// # Arguments
    ///
    /// * `types` - The overlay's user types.
    #[must_use]
    pub fn pointee<'t>(&self, types: &'t BTreeMap<String, UserType>) -> Option<&'t UserStruct> {
        let ty = self.as_user(types)?;
        let pointer = matches!(ty, TypeExpr::Ptr(_))
            || matches!(&ty, TypeExpr::Named(n) if matches!(types.get(n), Some(UserType::Alias(TypeExpr::Ptr(_)))));
        if !pointer {
            return None;
        }
        utypes::pointee_struct(types, &ty)
    }
}

/// What the machine passes a type of the user-type language as; an array
/// passes as a pointer to its first value, as C passes one.
///
/// # Arguments
///
/// * `types` - The overlay's user types.
/// * `ty` - The type.
fn user_pass(types: &BTreeMap<String, UserType>, ty: &TypeExpr) -> Option<Pass> {
    let int = |bits, signed| Some(Pass::Int { bits, signed });
    let mut current = ty;
    for _ in 0..=utypes::PTR_DEPTH_MAX {
        current = match current {
            TypeExpr::Ptr(_) | TypeExpr::Array(..) => return Some(Pass::Pointer),
            TypeExpr::U8 | TypeExpr::Char => return int(8, false),
            TypeExpr::U16 => return int(16, false),
            TypeExpr::U32 => return int(32, false),
            TypeExpr::U64 => return int(64, false),
            TypeExpr::I8 => return int(8, true),
            TypeExpr::I16 => return int(16, true),
            TypeExpr::I32 => return int(32, true),
            TypeExpr::I64 => return int(64, true),
            TypeExpr::F32 => return Some(Pass::Float(32)),
            TypeExpr::F64 => return Some(Pass::Float(64)),
            TypeExpr::Named(n) => match types.get(n)? {
                UserType::Enum(e) => return int(u8::try_from(e.size * 8).ok()?, false),
                UserType::Struct(_) => return None,
                UserType::Alias(inner) => inner,
            },
        };
    }
    None
}

/// A calling convention a prototype states.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CallConv {
    /// `__cdecl`: arguments on the stack, the caller pops them.
    Cdecl,
    /// `__stdcall` (`WINAPI`): arguments on the stack, the callee pops them.
    Stdcall,
    /// `__fastcall`: the first two in `ecx` and `edx`.
    Fastcall,
    /// `__thiscall`: the first in `ecx`.
    Thiscall,
}

impl CallConv {
    /// The keyword the convention is spelled with.
    #[must_use]
    pub fn keyword(self) -> &'static str {
        match self {
            Self::Cdecl => "__cdecl",
            Self::Stdcall => "__stdcall",
            Self::Fastcall => "__fastcall",
            Self::Thiscall => "__thiscall",
        }
    }

    /// Reads a convention keyword, `WINAPI` and its kin included.
    ///
    /// # Arguments
    ///
    /// * `word` - A word of a declaration.
    fn of(word: &str) -> Option<Self> {
        match word {
            "__cdecl" | "_cdecl" | "cdecl" => Some(Self::Cdecl),
            "__stdcall" | "_stdcall" | "stdcall" | "WINAPI" | "APIENTRY" | "CALLBACK" | "NTAPI" => {
                Some(Self::Stdcall)
            }
            "__fastcall" | "_fastcall" | "fastcall" => Some(Self::Fastcall),
            "__thiscall" | "thiscall" => Some(Self::Thiscall),
            _ => None,
        }
    }
}

/// One stated parameter.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Param {
    /// Its name; empty when the prototype gave none, which renders as the
    /// position's own `aN`.
    pub name: String,
    /// Its type.
    pub ty: CType,
}

/// A prototype an agent stated for a function.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Proto {
    /// The return type; `None` for `void`.
    pub ret: Option<CType>,
    /// The calling convention, when one was stated.
    pub conv: Option<CallConv>,
    /// The fixed parameters, in order.
    pub params: Vec<Param>,
    /// A variable argument list follows the fixed parameters.
    pub variadic: bool,
}

impl Proto {
    /// Parses a prototype as C states one.
    ///
    /// `int f(int a)`, `void __stdcall (HANDLE h, const char *s)`,
    /// `Player *get(void)` and `int printf(const char *fmt, ...)` all
    /// parse; the function's own name is optional and not kept, since the
    /// function keeps the name it has. A parameter's name is optional too.
    ///
    /// # Arguments
    ///
    /// * `text` - The declaration, a trailing `;` allowed.
    ///
    /// # Errors
    ///
    /// When the text or its spelling is longer than
    /// [`utypes::SPELLING_MAX`], or the text has no parameter list, no
    /// return type, a type the grammar does not read (a C keyword that forms
    /// no type is a [`KeywordType`]) or stacking more than
    /// [`utypes::PTR_DEPTH_MAX`] pointers, a function-pointer parameter, a
    /// register-level convention, two parameters of one name, a name a
    /// decompiled text cannot carry, `...` before the last parameter, or
    /// more than [`PARAMS_MAX`] parameters; the message names what was
    /// refused.
    pub fn parse(text: &str) -> anyhow::Result<Self> {
        utypes::short_enough("a prototype", text)?;
        let t = text.trim().trim_end_matches(';').trim_end();
        let shown = crate::text::quoted(text);
        if t.contains("@<") || t.contains("__usercall") || t.contains("__userpurge") {
            return Err(anyhow::anyhow!(
                "{shown} states registers by hand (`__usercall`, `@<reg>`), which is not read yet; state the parameters in convention order"
            ));
        }
        let (head, rest) = t.split_once('(').ok_or_else(|| {
            anyhow::anyhow!("{shown} has no parameter list: write it as `int f(int a, char *s)`")
        })?;
        let inner = rest
            .strip_suffix(')')
            .ok_or_else(|| anyhow::anyhow!("{shown} does not end its parameter list with `)`"))?;
        if inner.contains(['(', ')']) {
            return Err(anyhow::anyhow!(
                "{shown} has a function-pointer parameter; state it as `void *name`"
            ));
        }
        let mut conv = None;
        let mut toks: Vec<Tok> = Vec::new();
        for tok in tokens(head)? {
            match &tok {
                Tok::Word(w) => match CallConv::of(w) {
                    Some(c) => conv = Some(c),
                    None if matches!(w.as_str(), "extern" | "static" | "inline") => {}
                    None => toks.push(tok),
                },
                Tok::Star => toks.push(tok),
            }
        }
        if names_fn(&toks) {
            toks.pop();
        }
        if toks.is_empty() {
            return Err(anyhow::anyhow!(
                "{shown} states no return type; write `void` for none"
            ));
        }
        let ret = type_of(&toks, text)?;
        let ret = (ret
            != CType {
                base: "void".to_owned(),
                stars: 0,
            })
        .then_some(ret);
        let mut params: Vec<Param> = Vec::new();
        let mut variadic = false;
        let pieces: Vec<&str> = inner.split(',').map(str::trim).collect();
        let none = matches!(pieces.as_slice(), ["" | "void"]);
        for (i, piece) in pieces.iter().enumerate().filter(|_| !none) {
            if variadic {
                return Err(anyhow::anyhow!("{shown} lists a parameter after `...`"));
            }
            if *piece == "..." {
                variadic = true;
                continue;
            }
            params.push(param_of(piece, i, text)?);
        }
        if params.len() > PARAMS_MAX {
            return Err(anyhow::anyhow!(
                "{shown} lists {} parameters; {PARAMS_MAX} is the most",
                params.len()
            ));
        }
        for (i, p) in params.iter().enumerate() {
            if !p.name.is_empty() && params.iter().skip(i + 1).any(|q| q.name == p.name) {
                return Err(anyhow::anyhow!("{shown} names two parameters {}", p.name));
            }
        }
        let proto = Self {
            ret,
            conv,
            params,
            variadic,
        };
        utypes::short_enough("a prototype as spelled", &proto.spell())?;
        Ok(proto)
    }

    /// Spells the prototype without a function name, as the project file
    /// holds it: `int __fastcall (Player *p, uint32_t n)`. [`Proto::parse`]
    /// of the spelling is the prototype again.
    #[must_use]
    pub fn spell(&self) -> String {
        let ret = self
            .ret
            .as_ref()
            .map_or_else(|| "void".to_owned(), CType::spell);
        let conv = self
            .conv
            .map_or_else(String::new, |c| format!(" {}", c.keyword()));
        let mut params: Vec<String> = self.params.iter().map(Param::spell).collect();
        if self.variadic {
            params.push("...".to_owned());
        }
        if params.is_empty() {
            params.push("void".to_owned());
        }
        format!("{ret}{conv} ({})", params.join(", "))
    }
}

impl Param {
    /// Spells the parameter: `Player *p`, `int n`, or its type alone.
    #[must_use]
    pub fn spell(&self) -> String {
        declarator(&self.ty, &self.name)
    }
}

/// Spells a type and a name as C declares them: `char *s`, `int n`, or the
/// type alone when the name is empty.
///
/// # Arguments
///
/// * `ty` - The type.
/// * `name` - The name, possibly empty.
#[must_use]
pub fn declarator(ty: &CType, name: &str) -> String {
    let spelled = ty.spell();
    match (name.is_empty(), ty.stars) {
        (true, _) => spelled,
        (false, 0) => format!("{spelled} {name}"),
        (false, _) => format!("{spelled}{name}"),
    }
}

/// Which variable of a function a stated name and type are for.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum VarKey {
    /// A parameter, by its position from zero (`a1` is 0).
    Param(u8),
    /// A stack slot, by its offset from the stack pointer at entry (on
    /// x64, whose frame base sits 8 bytes below it, `local_50` is -0x58).
    Slot(i64),
}

impl VarKey {
    /// Reads the name the text gives a variable: `a1`, `local_58`,
    /// `home_8`, `arg_28`.
    ///
    /// # Arguments
    ///
    /// * `text` - The name.
    /// * `word` - The stack word in bytes (4 or 8), which the slots above
    ///   the return address count from; 0 where the text counts them from
    ///   the entry stack pointer itself ([`slot_words`] gives it for a
    ///   function).
    /// * `frame` - The bytes between the entry stack pointer and the frame
    ///   base the `local_N` slots count from ([`frame_base`]).
    ///
    /// # Errors
    ///
    /// When the text names no parameter within [`PARAMS_MAX`], no local
    /// within [`LOCAL_REACH`] below the entry stack pointer, or no slot
    /// within [`crate::dwarf::FRAME_SPAN`] above it; a register, which holds
    /// many values over a function, is refused with that reason.
    pub fn parse(text: &str, word: i64, frame: i64) -> anyhow::Result<Self> {
        let hex = |s: &str| {
            (!s.is_empty() && s.len() <= 8)
                .then(|| i64::from_str_radix(s, 16).ok())
                .flatten()
        };
        if let Some(n) = text
            .strip_prefix('a')
            .filter(|d| !d.is_empty() && d.bytes().all(|b| b.is_ascii_digit()))
            .and_then(|d| d.parse::<u8>().ok())
            .filter(|n| (1..=u8::try_from(PARAMS_MAX).unwrap_or(u8::MAX)).contains(n))
        {
            return Ok(Self::Param(n - 1));
        }
        if let Some(off) = local_offset(text, frame) {
            return slot_at(text, off);
        }
        if let Some(off) = text
            .strip_prefix("home_")
            .or_else(|| text.strip_prefix("arg_"))
            .and_then(hex)
        {
            return slot_at(text, off.saturating_add(word));
        }
        Err(anyhow::anyhow!(
            "{} is no parameter or stack slot: name `aN` or `local_N` as the text shows them (a register holds many values, so it takes no name)",
            crate::text::quoted(text)
        ))
    }

    /// Spells the key the way a project file keys it, which no word size
    /// changes: `a1`, `local_58` below the return address, `sp+0x30` above
    /// it. [`VarKey::parse_saved`] reads it back.
    #[must_use]
    pub fn spell_saved(self) -> String {
        match self {
            Self::Param(i) => format!("a{}", u32::from(i) + 1),
            Self::Slot(off) if off < 0 => local_at(off, 0),
            Self::Slot(off) => format!("sp+{off:#x}"),
        }
    }

    /// Reads a key as [`VarKey::spell_saved`] writes it.
    ///
    /// # Arguments
    ///
    /// * `text` - The key.
    ///
    /// # Errors
    ///
    /// When the text is no saved key, keys a slot by its offset below the
    /// return address (`sp-0xN`) or by its text name above it (`home_N`,
    /// `arg_N`), or places a slot at or past [`LOCAL_REACH`] below the entry
    /// stack pointer or [`crate::dwarf::FRAME_SPAN`] above it.
    pub fn parse_saved(text: &str) -> anyhow::Result<Self> {
        if let Some(h) = text
            .strip_prefix("sp+0x")
            .filter(|h| !h.is_empty() && h.bytes().all(|b| b.is_ascii_hexdigit()))
        {
            return match i64::from_str_radix(h, 16) {
                Ok(off) => slot_at(text, off),
                Err(_) => Err(anyhow::anyhow!(
                    "{} passes the frame; a stack slot above it is within {:#x} of it",
                    crate::text::quoted(text),
                    crate::dwarf::FRAME_SPAN
                )),
            };
        }
        if text.starts_with("sp-") {
            return Err(anyhow::anyhow!(
                "{} is keyed by its offset; a project keys a slot below the return address as local_N",
                crate::text::quoted(text)
            ));
        }
        if text.starts_with("home_") || text.starts_with("arg_") {
            return Err(anyhow::anyhow!(
                "{} is keyed by the text's name; a project keys a slot above the return address as sp+0xN",
                crate::text::quoted(text)
            ));
        }
        Self::parse(text, 0, 0)
    }

    /// Spells the key as the text names the variable before any name.
    ///
    /// # Arguments
    ///
    /// * `word` - The stack word in bytes, as [`VarKey::parse`] takes it.
    /// * `shadow` - The callee-owned home space above the return address
    ///   in bytes: 32 under the Microsoft x64 convention, else 0.
    /// * `frame` - The bytes between the entry stack pointer and the frame
    ///   base ([`frame_base`]).
    #[must_use]
    pub fn spell(self, word: i64, shadow: i64, frame: i64) -> String {
        match self {
            Self::Param(i) => format!("a{}", u32::from(i) + 1),
            Self::Slot(off) if off < 0 => local_at(off, frame),
            Self::Slot(off) if off < word + shadow => format!("home_{:x}", off - word),
            Self::Slot(off) => format!("arg_{:x}", off - word),
        }
    }
}

/// Builds [`VarKey::Slot`] when `off` sits within [`LOCAL_REACH`] below the
/// entry stack pointer or [`crate::dwarf::FRAME_SPAN`] above it.
///
/// # Arguments
///
/// * `text` - The key or name as written, for the message.
/// * `off` - Byte offset from the entry stack pointer.
///
/// # Errors
///
/// When `off` reaches or passes the bound on its side.
fn slot_at(text: &str, off: i64) -> anyhow::Result<VarKey> {
    let (side, reach) = if off < 0 {
        ("below", LOCAL_REACH)
    } else {
        ("above", crate::dwarf::FRAME_SPAN)
    };
    if off.unsigned_abs() < reach.unsigned_abs() {
        return Ok(VarKey::Slot(off));
    }
    Err(anyhow::anyhow!(
        "{} is {:#x} bytes from the frame; a stack slot {side} it is within {reach:#x} of it",
        crate::text::quoted(text),
        off.unsigned_abs()
    ))
}

/// Returns the bytes between the entry stack pointer and the frame base,
/// where `local_0` sits.
///
/// On x86 that is the saved frame pointer's word below the return
/// address, so `local_N` is the slot a compiler and its debug information
/// place at `rbp - N`; elsewhere it is none.
///
/// # Arguments
///
/// * `program` - The loaded image.
#[must_use]
pub fn frame_base(program: &crate::program::Program) -> i64 {
    match program.arch.isa() {
        Some(crate::isa::Isa::X86 { bits }) => i64::from(bits / 8),
        Some(crate::isa::Isa::A64 | crate::isa::Isa::A32 | crate::isa::Isa::Rv(_)) | None => 0,
    }
}

/// Returns the stack word, the home space and the frame base's distance
/// one function's text numbers its stack slots by, as [`VarKey::parse`]
/// and [`VarKey::spell`] take them.
///
/// An x86 function's slots above its return address count from the word
/// past it: `home_N` inside the home space of the function's own
/// convention (the program's, or Go's register one), `arg_N` beyond. An
/// arm64, ARM32 or RISC-V function is entered with no return address on
/// its stack, and the slot `N` bytes above its entry stack pointer is
/// `arg_N`: there the word and the home space are none. A caller that
/// read `arg_8` by x86's rule everywhere named the slot those texts call
/// `arg_10`.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `entry` - The function's entry.
///
/// # Returns
///
/// `(word, shadow, frame)` in bytes, `frame` as [`frame_base`] gives it.
#[must_use]
pub fn slot_words(program: &crate::program::Program, entry: u64) -> (i64, i64, i64) {
    let frame = frame_base(program);
    match program.arch.isa() {
        Some(crate::isa::Isa::X86 { bits }) => {
            let conv = super::decompile::abi::conv_at(program, entry, bits);
            (conv.word, conv.shadow, frame)
        }
        Some(crate::isa::Isa::A64 | crate::isa::Isa::A32 | crate::isa::Isa::Rv(_)) | None => {
            (0, 0, frame)
        }
    }
}

/// Returns the name of the stack local `depth` bytes below the frame base:
/// `local_N`, or `local_mN` for a slot `N` bytes above it.
///
/// # Arguments
///
/// * `depth` - Bytes below the frame base ([`frame_base`]).
#[must_use]
pub fn local_name(depth: i64) -> String {
    if depth < 0 {
        format!("local_m{:x}", depth.unsigned_abs())
    } else {
        format!("local_{depth:x}")
    }
}

/// Returns how many bytes below the frame base a name [`local_name`]
/// spells sits.
///
/// # Arguments
///
/// * `name` - A variable name.
///
/// # Returns
///
/// `None` when the name is no `local_N` or `local_mN`.
#[must_use]
pub fn local_depth(name: &str) -> Option<i64> {
    let digits = name.strip_prefix("local_")?;
    let (above, hex) = digits
        .strip_prefix('m')
        .map_or((false, digits), |h| (true, h));
    if hex.is_empty() || hex.len() > 15 || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
        return None;
    }
    let n = i64::from_str_radix(hex, 16).ok()?;
    Some(if above { -n } else { n })
}

/// Returns the name of the stack local at `off` from the entry stack
/// pointer, `frame` bytes above the frame base: [`local_name`] of its
/// depth below that base.
///
/// # Arguments
///
/// * `off` - Byte offset from the entry stack pointer, negative.
/// * `frame` - Bytes from the entry stack pointer down to the frame base
///   ([`frame_base`]).
#[must_use]
pub fn local_at(off: i64, frame: i64) -> String {
    local_name(off.saturating_neg().saturating_sub(frame))
}

/// Returns the offset from the entry stack pointer of the local a
/// `local_N` or `local_mN` name spells, [`local_at`] read back.
///
/// # Arguments
///
/// * `name` - A variable name.
/// * `frame` - Bytes from the entry stack pointer down to the frame base.
///
/// # Returns
///
/// `None` when the name is no `local_N` or `local_mN`.
#[must_use]
pub fn local_offset(name: &str, frame: i64) -> Option<i64> {
    local_depth(name).map(|d| d.saturating_add(frame).saturating_neg())
}

/// A name and maybe a type an agent stated for one variable.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Var {
    /// The name the text renders the variable by.
    pub name: String,
    /// Its type, when one was stated.
    pub ty: Option<CType>,
}

impl Var {
    /// Parses a variable's declaration: a name alone (`path`), or a type
    /// and a name (`wchar_t *path`).
    ///
    /// # Arguments
    ///
    /// * `text` - The declaration.
    ///
    /// # Errors
    ///
    /// When the text or its spelling is longer than
    /// [`utypes::SPELLING_MAX`], or it names nothing, names something a
    /// decompiled text cannot carry, or states a type that does not parse or
    /// stacks more than [`utypes::PTR_DEPTH_MAX`] pointers.
    pub fn parse(text: &str) -> anyhow::Result<Self> {
        utypes::short_enough("a declaration", text)?;
        let toks = tokens(text)?;
        match toks.as_slice() {
            [Tok::Word(name)] => {
                check_name(name, text)?;
                Ok(Self {
                    name: name.clone(),
                    ty: None,
                })
            }
            [.., Tok::Word(name)] => {
                check_name(name, text)?;
                let var = Self {
                    name: name.clone(),
                    ty: Some(type_of(toks.get(..toks.len() - 1).unwrap_or(&[]), text)?),
                };
                utypes::short_enough("a declaration as spelled", &var.spell())?;
                Ok(var)
            }
            _ => Err(anyhow::anyhow!(
                "{} names no variable: write `name` or `type name`",
                crate::text::quoted(text)
            )),
        }
    }

    /// Spells the variable: `wchar_t *path`, or its name alone.
    #[must_use]
    pub fn spell(&self) -> String {
        match &self.ty {
            Some(ty) => declarator(ty, &self.name),
            None => self.name.clone(),
        }
    }
}

/// Lists the stated prototypes and variables as rows of the `types`
/// listing ([`super::utypes::list_tsv`]).
///
/// A `prototype` row holds the function's address, `-` and the prototype;
/// a `var` row the function's address, the variable and its declaration.
/// In address order, then variable order.
///
/// # Arguments
///
/// * `prototypes` - The stated prototypes, by function.
/// * `vars` - The stated variables, by function.
#[must_use]
pub fn rows(
    prototypes: &BTreeMap<u64, Proto>,
    vars: &BTreeMap<u64, BTreeMap<VarKey, Var>>,
) -> Vec<String> {
    let mut out: Vec<String> = prototypes
        .iter()
        .map(|(at, p)| format!("prototype\t{at:#x}\t-\t{}", p.spell()))
        .collect();
    for (at, table) in vars {
        for (key, var) in table {
            out.push(format!(
                "var\t{at:#x}\t{}\t{}",
                key.spell_saved(),
                var.spell()
            ));
        }
    }
    out
}

/// A piece of a declaration: a word or a pointer.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Tok {
    /// An identifier.
    Word(String),
    /// A `*`, or a `[]` after a name, which a parameter list reads as one.
    Star,
}

/// Splits a declaration into words and pointers.
///
/// A `::` between two identifiers joins them into one word, so a
/// namespace-qualified class (`ecs::GridCollision`, `a::b::C`) is one type
/// word; any other `:` is refused.
///
/// # Arguments
///
/// * `text` - The declaration, or a part of one.
///
/// # Errors
///
/// When a character is neither part of an identifier, a `::` between
/// two, a `*`, `[]`, nor space.
fn tokens(text: &str) -> anyhow::Result<Vec<Tok>> {
    let mut out: Vec<Tok> = Vec::new();
    let mut word = String::new();
    let mut chars = text.chars().peekable();
    while let Some(c) = chars.next() {
        if c.is_ascii_alphanumeric() || c == '_' {
            word.push(c);
            continue;
        }
        let mut ahead = chars.clone();
        if c == ':'
            && !word.is_empty()
            && ahead.next() == Some(':')
            && ahead
                .next()
                .is_some_and(|n| n.is_ascii_alphabetic() || n == '_')
        {
            chars.next();
            word.push_str("::");
            continue;
        }
        if !word.is_empty() {
            out.push(Tok::Word(std::mem::take(&mut word)));
        }
        match c {
            '*' => out.push(Tok::Star),
            '[' if chars.next_if_eq(&']').is_some() => out.push(Tok::Star),
            c if c.is_whitespace() => {}
            _ => {
                return Err(anyhow::anyhow!(
                    "{} holds {}, which no type or name spells",
                    crate::text::quoted(text),
                    crate::text::quoted(&c.to_string())
                ));
            }
        }
    }
    if !word.is_empty() {
        out.push(Tok::Word(word));
    }
    Ok(out)
}

/// Reads a type from its tokens: words first, then pointers.
///
/// # Arguments
///
/// * `toks` - The type's tokens.
/// * `text` - The whole declaration, for the message.
///
/// # Errors
///
/// When no word leads, a word follows a pointer (`char * const` reads,
/// `char * x y` does not), a word is a C keyword that forms no type
/// ([`KeywordType`]; `register` is read and kept), a word is not an
/// identifier or identifiers joined by `::`, or the pointers pass
/// [`utypes::PTR_DEPTH_MAX`].
fn type_of(toks: &[Tok], text: &str) -> anyhow::Result<CType> {
    let shown = || crate::text::quoted(text);
    let mut words: Vec<&str> = Vec::new();
    let mut stars = 0usize;
    for tok in toks {
        match tok {
            Tok::Word(w) if stars == 0 => words.push(w),
            Tok::Word(w) if w == "const" || w == "volatile" => {}
            Tok::Word(w) => {
                return Err(anyhow::anyhow!(
                    "{} has {} after a pointer; a type is words, then pointers",
                    shown(),
                    crate::text::quoted(w)
                ));
            }
            Tok::Star => stars += 1,
        }
    }
    if words.is_empty() || words.iter().all(|w| matches!(*w, "const" | "volatile")) {
        return Err(anyhow::anyhow!("{} states no type", shown()));
    }
    if let Some(word) = words
        .iter()
        .find(|w| utypes::KEYWORDS.contains(w) && !TYPE_KEYWORDS.contains(w) && **w != "register")
    {
        return Err(KeywordType {
            word: (*word).to_owned(),
            shown: shown(),
        }
        .into());
    }
    if let Some(bad) = words
        .iter()
        .find(|w| !is_qualified(w) || w.starts_with(|c: char| c.is_ascii_digit()))
    {
        return Err(anyhow::anyhow!(
            "{} is not a type word in {}",
            crate::text::quoted(bad),
            shown()
        ));
    }
    if stars > utypes::PTR_DEPTH_MAX {
        return Err(anyhow::anyhow!(
            "{} stacks {stars} pointers; {} is the most",
            shown(),
            utypes::PTR_DEPTH_MAX
        ));
    }
    Ok(CType {
        base: words.join(" "),
        stars,
    })
}

/// Tells whether a type word is an identifier, or identifiers joined by
/// `::` (`ecs::GridCollision`), at most [`crate::text::OUTSIDE_MAX`] long.
///
/// # Arguments
///
/// * `word` - The word.
fn is_qualified(word: &str) -> bool {
    word.len() <= crate::text::OUTSIDE_MAX && word.split("::").all(utypes::is_ident)
}

/// Tells whether a word is part of a type rather than a name: a C keyword
/// of one, or a type word the library or the overlay may spell.
///
/// # Arguments
///
/// * `word` - The word.
fn is_type_word(word: &str) -> bool {
    TYPE_KEYWORDS.contains(&word) || typelib::pass_of(word, 64, BinaryFormat::Pe).is_some()
}

/// The C keywords that form a type.
const TYPE_KEYWORDS: [&str; 14] = [
    "const", "volatile", "struct", "union", "enum", "unsigned", "signed", "short", "long", "int",
    "char", "void", "float", "double",
];

/// A C keyword that forms no type written where a type word stands:
/// `int f(goto x)`, `int f(return *p)`.
///
/// The one refusal of [`Proto::parse`] with a type of its own, so a reader
/// of prototypes saved before it was refused can tell it from the rest.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KeywordType {
    /// The keyword.
    pub word: String,
    /// The declaration it stands in, quoted for the message.
    shown: String,
}

impl std::fmt::Display for KeywordType {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "{} is a C keyword, not a type word, in {}",
            crate::text::quoted(&self.word),
            self.shown
        )
    }
}

impl std::error::Error for KeywordType {}

/// Tells whether the last token before `(` is the function's optional name
/// rather than the return type's own word.
///
/// # Arguments
///
/// * `toks` - The return type's tokens, plus the function name when stated.
fn names_fn(toks: &[Tok]) -> bool {
    let [before @ .., Tok::Word(last)] = toks else {
        return false;
    };
    !before.is_empty()
        && !is_type_word(last)
        && !matches!(
            before.last(),
            Some(Tok::Word(w)) if matches!(w.as_str(), "struct" | "union" | "enum")
        )
        && !before
            .iter()
            .all(|t| matches!(t, Tok::Word(w) if matches!(w.as_str(), "const" | "volatile")))
}

/// Reads one parameter: `Player *p`, `int`, `char buf[]`.
///
/// # Arguments
///
/// * `piece` - The parameter's text.
/// * `i` - Its position, for the message.
/// * `text` - The whole declaration, for the message.
///
/// # Errors
///
/// When it states no type, its type does not parse, or its name is one a
/// decompiled text cannot carry.
fn param_of(piece: &str, i: usize, text: &str) -> anyhow::Result<Param> {
    let mut toks = tokens(piece)?;
    if toks.is_empty() {
        return Err(anyhow::anyhow!(
            "parameter {} of {} is empty",
            i + 1,
            crate::text::quoted(text)
        ));
    }
    let array = toks.last() == Some(&Tok::Star) && piece.trim_end().ends_with("[]");
    if array {
        toks.pop();
    }
    let named = toks.len() > 1
        && matches!(toks.last(), Some(Tok::Word(w)) if !is_type_word(w) || toks.get(toks.len() - 2) == Some(&Tok::Star));
    let name = if let (true, Some(Tok::Word(w))) = (named, toks.last()) {
        check_name(w, text)?;
        let w = w.clone();
        toks.pop();
        w
    } else {
        String::new()
    };
    if array {
        toks.push(Tok::Star);
    }
    let ty = type_of(&toks, text)?;
    Ok(Param { name, ty })
}

/// Refuses a name the decompiled text cannot carry
/// ([`crate::dwarf::local_name_ok`]): not an identifier, a word the text's
/// grammar reads, or a name it synthesizes (`a3`, `local_8`).
///
/// # Arguments
///
/// * `name` - The name.
/// * `text` - The declaration, for the message.
///
/// # Errors
///
/// When the name is refused; the message names it.
fn check_name(name: &str, text: &str) -> anyhow::Result<()> {
    if crate::dwarf::local_name_ok(name) && name.len() <= crate::text::OUTSIDE_MAX {
        return Ok(());
    }
    Err(anyhow::anyhow!(
        "{} in {} is not a name the text can carry: an identifier, no keyword, and none of the names it makes up (aN, local_N, tmp_N)",
        crate::text::quoted(name),
        crate::text::quoted(text)
    ))
}

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests {
    use std::collections::BTreeMap;

    use super::{CType, CallConv, KeywordType, Proto, Var, VarKey};
    use crate::analysis::typelib::Pass;
    use crate::analysis::utypes::{TypeExpr, UserType, build_enum, build_struct};
    use crate::program::BinaryFormat;

    /// Prototypes parse with and without names, conventions and `...`, and
    /// spell back to themselves.
    #[test]
    fn prototypes_parse_and_spell_back() {
        let p = Proto::parse("int __fastcall f(Player *p, uint32_t n);").expect("parses");
        assert_eq!(p.conv, Some(CallConv::Fastcall));
        assert_eq!(p.ret.as_ref().map(CType::spell).as_deref(), Some("int"));
        assert_eq!(p.params.len(), 2);
        assert_eq!(
            (p.params[0].name.as_str(), p.params[0].ty.spell().as_str()),
            ("p", "Player *")
        );
        assert_eq!(p.spell(), "int __fastcall (Player *p, uint32_t n)");
        assert_eq!(Proto::parse(&p.spell()).expect("round trip"), p);
        let v = Proto::parse("void f(void)").expect("void");
        assert_eq!((v.ret.clone(), v.params.len()), (None, 0));
        assert_eq!(v.spell(), "void (void)");
        let pf = Proto::parse("int printf(const char *fmt, ...)").expect("variadic");
        assert!(pf.variadic);
        assert_eq!(pf.params[0].ty.spell(), "const char *");
        let unnamed = Proto::parse("char *(int, unsigned int)").expect("unnamed");
        assert_eq!(
            unnamed.ret.as_ref().map(CType::spell).as_deref(),
            Some("char *")
        );
        assert!(unnamed.params.iter().all(|p| p.name.is_empty()));
        assert_eq!(unnamed.params[1].ty.spell(), "unsigned int");
        let arr = Proto::parse("void WINAPI g(HANDLE h, char buf[])").expect("array");
        assert_eq!(arr.conv, Some(CallConv::Stdcall));
        assert_eq!(arr.params[1].ty.spell(), "char *");
        assert_eq!(arr.params[1].name, "buf");
    }

    /// What the grammar does not read is refused with the reason.
    #[test]
    fn prototypes_refuse_what_they_cannot_state() {
        let err = |t: &str| Proto::parse(t).expect_err(t).to_string();
        assert!(err("int f").contains("no parameter list"));
        assert!(err("(int a)").contains("no return type"));
        assert!(err("int f(int (*cb)(int))").contains("function-pointer"));
        assert!(err("int __usercall f@<eax>(int a@<ecx>)").contains("registers"));
        assert!(err("int f(int a, int a)").contains("two parameters"));
        assert!(err("int f(int a3)").contains("not a name"));
        assert!(err("int f(..., int a)").contains("after `...`"));
        assert!(err("int f(int $x)").contains("no type or name"));
        let many = format!("int f({})", vec!["int"; 40].join(", "));
        assert!(err(&many).contains("most"));
    }

    /// A C keyword that forms no type is refused where a type word stands,
    /// naming the word; the keywords that form one, `register`, and a
    /// storage class before the declaration still read.
    #[test]
    fn a_keyword_is_no_type_word() {
        let refused = |t: &str| {
            let e = Proto::parse(t).expect_err(t);
            e.downcast_ref::<KeywordType>()
                .map(|k| (k.word.clone(), e.to_string()))
                .expect(t)
        };
        let (word, said) = refused("int f(goto x)");
        assert_eq!(word, "goto");
        assert_eq!(
            said,
            "'goto' is a C keyword, not a type word, in 'int f(goto x)'"
        );
        assert_eq!(refused("int f(return *p)").0, "return");
        assert_eq!(refused("sizeof f(int a)").0, "sizeof");
        let kept = Proto::parse("int f(register int x)").expect("register");
        assert_eq!(kept.params[0].ty.spell(), "register int");
        assert_eq!(kept.params[0].name, "x");
        let wide = Proto::parse("unsigned long long f(void)").expect("unsigned long long");
        assert_eq!(
            wide.ret.map(|t| t.spell()).as_deref(),
            Some("unsigned long long")
        );
        let tagged = Proto::parse("struct S *f(void)").expect("struct S *");
        assert_eq!(tagged.ret.map(|t| t.spell()).as_deref(), Some("struct S *"));
        let ext = Proto::parse("extern int f(int a)").expect("extern");
        assert_eq!(ext.spell(), "int (int a)");
    }

    /// A namespace-qualified class is one type word and spells back.
    ///
    /// The qualified function name is dropped and never read as the return
    /// type; any other `:`, a template, and a qualified parameter name are
    /// refused as before.
    #[test]
    fn a_qualified_class_is_one_type_word() {
        let p = Proto::parse("void a::b::C::Init(a::b::C *this, const ecs::Box2 *box, float)")
            .expect("qualified names parse");
        assert_eq!((p.ret.clone(), p.params.len()), (None, 3));
        assert_eq!(
            p.spell(),
            "void (a::b::C *this, const ecs::Box2 *box, float)"
        );
        assert_eq!(Proto::parse(&p.spell()).expect("round trip"), p);
        let named = Proto::parse("uint32_t *a::C::Get(void)").expect("a qualified getter");
        assert_eq!(named.spell(), "uint32_t * (void)");
        let err = |t: &str| Proto::parse(t).expect_err(t).to_string();
        assert!(
            err("void (a::B<int> *this)").contains("holds '<'"),
            "{}",
            err("void (a::B<int> *this)")
        );
        for colon in [
            "void (a:b *x)",
            "void (::a *x)",
            "void (a:: *x)",
            "void (a:::b *x)",
        ] {
            assert!(err(colon).contains("holds ':'"), "{colon}: {}", err(colon));
        }
        assert!(
            err("void (int a::x)").contains("not a name"),
            "{}",
            err("void (int a::x)")
        );
    }

    /// A qualified class names only a user type spelled the same: with
    /// `Cls` stated (for `a::Cls`), `a::Cls *` and `b::Cls *` point at no
    /// user struct, and `Cls *` points at it.
    #[test]
    fn a_qualified_class_binds_only_its_own_spelling() {
        let cls = build_struct(
            "Cls",
            None,
            &[(0, "x".to_owned(), TypeExpr::U32)],
            &BTreeMap::new(),
            8,
        )
        .expect("a struct");
        let types = BTreeMap::from([("Cls".to_owned(), cls)]);
        let bound = |t: &str| CType::parse(t).expect(t).pointee(&types).map(|s| s.size);
        assert_eq!(bound("Cls *"), Some(4));
        assert_eq!(bound("a::Cls *"), None);
        assert_eq!(bound("b::Cls *"), None);
    }

    /// Variables key by the name the text shows, and refuse registers.
    #[test]
    fn variable_keys_read_the_texts_names() {
        assert_eq!(VarKey::parse("a1", 8, 0).ok(), Some(VarKey::Param(0)));
        assert_eq!(
            VarKey::parse("local_58", 8, 0).ok(),
            Some(VarKey::Slot(-0x58))
        );
        assert_eq!(VarKey::parse("arg_28", 8, 0).ok(), Some(VarKey::Slot(0x30)));
        assert_eq!(VarKey::parse("home_8", 8, 0).ok(), Some(VarKey::Slot(0x10)));
        assert!(VarKey::parse("rax", 8, 0).is_err());
        assert!(VarKey::parse("a0", 8, 0).is_err());
        assert_eq!(
            VarKey::parse("local_50", 8, 8).ok(),
            Some(VarKey::Slot(-0x58))
        );
        assert_eq!(VarKey::parse("local_m4", 8, 8).ok(), Some(VarKey::Slot(-4)));
        assert!(VarKey::parse("local_+4", 8, 8).is_err());
        assert_eq!(VarKey::Slot(-4).spell(8, 32, 8), "local_m4");
        for key in [
            VarKey::Param(2),
            VarKey::Slot(-0x58),
            VarKey::Slot(0x30),
            VarKey::Slot(0x10),
        ] {
            assert_eq!(VarKey::parse(&key.spell(8, 32, 8), 8, 8).ok(), Some(key));
        }
        let v = Var::parse("wchar_t *path").expect("typed");
        assert_eq!(
            (v.name.as_str(), v.spell().as_str()),
            ("path", "wchar_t *path")
        );
        assert_eq!(Var::parse("count").expect("bare").ty, None);
        assert!(Var::parse("local_8").is_err());
        for key in [VarKey::Param(0), VarKey::Slot(-0x58), VarKey::Slot(0x30)] {
            assert_eq!(VarKey::parse_saved(&key.spell_saved()).ok(), Some(key));
        }
        assert!(VarKey::parse_saved("arg_28").is_err());
        assert_eq!(VarKey::Slot(-0x58).spell_saved(), "local_58");
        assert_eq!(
            VarKey::parse_saved("local_58").ok(),
            Some(VarKey::Slot(-0x58))
        );
    }

    /// Types pass through user types first, then the library's words, and
    /// a pointer to a user struct reaches its fields.
    #[test]
    fn types_resolve_against_user_types() {
        let mut types: BTreeMap<String, UserType> = BTreeMap::new();
        let player = build_struct(
            "Player",
            None,
            &[(0x10, "hp".to_owned(), TypeExpr::U32)],
            &types,
            8,
        )
        .expect("struct");
        types.insert("Player".to_owned(), player);
        let pe = BinaryFormat::Pe;
        let ty = CType::parse("Player *").expect("type");
        assert_eq!(ty.pass(&types, 64, pe), Some(Pass::Pointer));
        assert!(
            ty.pointee(&types)
                .is_some_and(|s| s.fields.contains_key(&0x10))
        );
        assert!(
            CType::parse("Player")
                .expect("type")
                .pointee(&types)
                .is_none()
        );
        assert_eq!(
            CType::parse("const int").expect("int").pass(&types, 64, pe),
            Some(Pass::Int {
                bits: 32,
                signed: true
            })
        );
        assert_eq!(
            CType::parse("Mystery")
                .expect("opaque")
                .pass(&types, 64, pe),
            None
        );
    }

    /// Return types with tags (`enum State`), leading qualifiers
    /// (`const Player`) and east-const (`int const`) survive `spell` and
    /// [`Proto::parse`] with their base words and passes intact.
    #[test]
    fn tagged_and_qualified_return_types_round_trip() {
        let mut types: BTreeMap<String, UserType> = BTreeMap::new();
        let state = build_enum("State", 4, &[(0, "Idle".to_owned())]).expect("enum");
        types.insert("State".to_owned(), state);
        let pe = BinaryFormat::Pe;
        let tagged = Proto::parse("enum State f(int a)").expect("tagged");
        assert_eq!(
            tagged.ret.as_ref().map(|t| t.base.as_str()),
            Some("enum State")
        );
        assert_eq!(
            tagged.ret.as_ref().and_then(|t| t.pass(&types, 64, pe)),
            Some(Pass::Int {
                bits: 32,
                signed: false
            })
        );
        let west = Proto::parse("const Player f(int a)").expect("west-const");
        assert_eq!(
            west.ret.as_ref().map(|t| t.base.as_str()),
            Some("const Player")
        );
        let east = Proto::parse("int const f(int a)").expect("east-const");
        assert_eq!(
            east.ret.as_ref().map(|t| t.base.as_str()),
            Some("int const")
        );
        assert_eq!(
            crate::analysis::typelib::base_of(&east.ret.as_ref().expect("ret").base),
            ("int".to_owned(), 0)
        );
        assert_eq!(
            east.ret.as_ref().and_then(|t| t.pass(&types, 64, pe)),
            Some(Pass::Int {
                bits: 32,
                signed: true
            })
        );
        for s in [
            "enum State f(int a)",
            "const Player f(int a)",
            "int const f(int a)",
        ] {
            let parsed = Proto::parse(s).expect(s);
            assert_eq!(Proto::parse(&parsed.spell()).expect(s), parsed);
        }
    }

    /// A trailing `[]` on a parameter counts toward
    /// [`crate::analysis::utypes::PTR_DEPTH_MAX`] as it is parsed, matching
    /// what reloading the spelled `*` enforces.
    #[test]
    fn an_array_parameter_counts_toward_the_pointer_depth_cap() {
        let at_cap = Proto::parse("void f(int ***************x[])").expect("16 pointers");
        assert_eq!(at_cap.params[0].ty.stars, 16);
        assert_eq!(at_cap.params[0].name, "x");
        let refused = Proto::parse("void f(int ****************x[])")
            .expect_err("17 pointers")
            .to_string();
        assert!(
            refused.contains("stacks 17 pointers; 16 is the most"),
            "{refused}"
        );
    }

    /// A saved stack-slot key at or past [`crate::dwarf::FRAME_SPAN`] names
    /// the frame limit rather than claiming the key is no stack slot.
    #[test]
    fn saved_slot_past_frame_span_names_the_frame_limit() {
        assert_eq!(
            VarKey::parse_saved("sp+0xffff").ok(),
            Some(VarKey::Slot(0xffff))
        );
        let refused = VarKey::parse_saved("sp+0x10000")
            .expect_err("a saved slot past the frame span")
            .to_string();
        assert!(refused.contains("within 0x10000 of it"), "{refused}");
        for below in ["sp-0x10", "sp-0x10000"] {
            let refused = VarKey::parse_saved(below)
                .expect_err("a slot below the return address keyed by offset")
                .to_string();
            assert!(refused.contains("as local_N"), "{refused}");
        }
    }

    /// A saved key whose hex offset no 64-bit integer holds is refused for
    /// passing the frame, without a distance it does not state.
    #[test]
    fn an_over_long_saved_key_states_no_distance() {
        let refused = VarKey::parse_saved("sp+0xffffffffffffffffff")
            .expect_err("an over-long saved key")
            .to_string();
        assert!(refused.contains("passes the frame"), "{refused}");
        assert!(!refused.contains("bytes from the frame"), "{refused}");
    }

    /// A local deeper than [`crate::dwarf::FRAME_SPAN`], which the text
    /// names as it names any local, is read as stated and as saved, and
    /// one at or past [`super::LOCAL_REACH`] is refused naming that bound.
    #[test]
    fn a_local_past_the_frame_span_is_read() {
        assert_eq!(
            VarKey::parse("local_18000", 8, 8).ok(),
            Some(VarKey::Slot(-0x18008))
        );
        assert_eq!(
            VarKey::parse_saved("local_18000").ok(),
            Some(VarKey::Slot(-0x18000))
        );
        assert_eq!(VarKey::Slot(-0x18000).spell_saved(), "local_18000");
        assert_eq!(
            VarKey::parse_saved("local_7fffffff").ok(),
            Some(VarKey::Slot(-0x7fff_ffff))
        );
        let refused = VarKey::parse_saved("local_80000000")
            .expect_err("a local at the reach")
            .to_string();
        assert!(
            refused.contains("below it is within 0x80000000 of it"),
            "{refused}"
        );
    }
}
