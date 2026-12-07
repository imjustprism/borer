//! The signature a decompiled function's text opens with: its name, its
//! result type and its parameters, as the `// signature:` line prints them.

use super::*;
use crate::analysis::typelib::{self, Decl};
use crate::program::{BinaryFormat, SymbolKind};

/// The function's signature as the header prints it.
pub(super) struct Head {
    /// The function's name.
    pub(super) name: String,
    /// The result type, as a declaration spells it.
    pub(super) ret_ty: String,
    /// The parameters in the order printed, each as `type name`, `...` last
    /// for a variadic function.
    pub(super) params: Vec<String>,
    /// The places the code shows a whole word ([`wide_params`]).
    pub(super) wide: BTreeSet<usize>,
}

/// The parameters as the header types them, decided once before the body
/// renders, so the header and the text's reads of float parameters
/// ([`Names::float_params`]) cannot disagree.
pub(super) struct Params {
    /// Each parameter's declaration in position order, the hidden result
    /// pointer's left empty for [`head`] to fill ([`param_list`]).
    list: Vec<String>,
    /// The types the code shows, by position ([`Lifter::param_types`]).
    typed: BTreeMap<usize, String>,
    /// The type of each parameter declared `float` or `double`, by
    /// position; empty where [`Pass::FloatParamBits`] is skipped.
    pub(super) floats: std::sync::Arc<BTreeMap<u8, Ty>>,
}

/// Returns the signature the header prints for a function.
///
/// The result type is the one the body returns at the width it returns
/// it, unless a stated, library or debug prototype says otherwise; the
/// parameters are the ones [`params()`] typed.
///
/// # Arguments
///
/// * `ctx` - The function's state: its program, analysis, names in force,
///   convention and debug facts.
/// * `f` - The function.
/// * `params` - Its parameters ([`params()`]).
/// * `value_return` - The body returns a value.
///
/// # Returns
///
/// The name, the result type, the parameters and the wide places.
pub(super) fn head(ctx: &Ctx<'_>, f: &Function, params: &Params, value_return: bool) -> Head {
    let name = name_of(ctx.analysis, ctx.overlay, f.entry);
    let ret_ty = result_type(ctx, f, value_return);
    let mut list = params.list.clone();
    let result_at = ctx.result_param.map(usize::from);
    if let Some(slot) = result_at.and_then(|r| list.get_mut(r)) {
        *slot = format!("{ret_ty} *result");
    }
    let wide = wide_params(&params.typed, &list, ctx.bitness);
    if let Some(r) = result_at.filter(|r| *r < list.len()) {
        let at = abi::indirect_result_position(ctx.this_param);
        let result = list.remove(r);
        list.insert(at.min(list.len()), result);
    }
    if ctx.variadic {
        list.push("...".to_owned());
    }
    Head {
        name,
        ret_ty,
        params: list,
        wide,
    }
}

/// Types a function's parameters once, after its first lift and before
/// its body renders.
///
/// The lift has run once, so the precision each vector register is read
/// at is known ([`Lifter::param_types`]), and so is the library
/// prototype the function follows ([`Ctx::library`]).
///
/// # Arguments
///
/// * `ctx` - The function's state, lifted once.
/// * `f` - The function.
/// * `shape` - What it takes ([`Shape`]).
/// * `code` - Its instructions, by block.
/// * `succs` - Successor block indices per block.
pub(super) fn params<L: Lifter>(
    ctx: &Ctx<'_>,
    f: &Function,
    shape: &Shape,
    code: &[Vec<L::Insn>],
    succs: &[Vec<usize>],
) -> Params {
    let typed = L::param_types(ctx, code, succs, ctx.entry_block);
    let name = name_of(ctx.analysis, ctx.overlay, f.entry);
    let declared = declared(ctx, f);
    let (list, floats) = param_list(ctx, f, shape, &typed, &name, &declared);
    let floats = if ctx.overlay.passes.runs(Pass::FloatParamBits) {
        floats
    } else {
        BTreeMap::new()
    };
    Params {
        list,
        typed,
        floats: std::sync::Arc::new(floats),
    }
}

/// Returns each parameter's declaration in position order, as [`head`]
/// types it, and the type of each one declared `float` or `double`.
///
/// # Arguments
///
/// * `ctx` - The function's state.
/// * `f` - The function.
/// * `shape` - What it takes ([`Shape`]).
/// * `typed` - The types the code shows, by position ([`param_types`]).
/// * `name` - The function's name as the header prints it.
/// * `declared` - The declared types ([`declared()`]).
fn param_list(
    ctx: &Ctx<'_>,
    f: &Function,
    shape: &Shape,
    typed: &BTreeMap<usize, String>,
    name: &str,
    declared: &[String],
) -> (Vec<String>, BTreeMap<u8, Ty>) {
    let names = ctx.names();
    let var_typed: BTreeSet<usize> = ctx
        .overlay
        .vars
        .get(&f.entry)
        .into_iter()
        .flatten()
        .filter_map(|(k, v)| match (k, &v.ty) {
            (VarKey::Param(i), Some(_)) => Some(usize::from(*i)),
            (VarKey::Param(_), None) | (VarKey::Slot(_), _) => None,
        })
        .collect();
    let class = classes::class_of(crate::analysis::bare_name(name)).unwrap_or("");
    let result_at = ctx.result_param.map(usize::from);
    let lead = lead(ctx);
    let floats = shape.floats();
    let (params, floated): (Vec<String>, Vec<Option<(u8, Ty)>>) = (0..shape.count)
        .map(|i| {
            let unread = || {
                ctx.debug_params
                    .get(i)
                    .map(|p| p.name.clone())
                    .filter(|n| !n.is_empty())
                    .unwrap_or_else(|| format!("a{}", i + 1))
            };
            let key = u8::try_from(i)
                .ok()
                .filter(|_| {
                    ctx.conv
                        .arg_reg(i, floats)
                        .is_some_and(|r| ctx.params.contains(&r))
                })
                .map_or_else(unread, |p| names.key(Key::Param(p)));
            if ctx.this_param && i == 0 {
                let this_class = if class.is_empty() {
                    f.param_hints.get(&0).map_or("void", String::as_str)
                } else {
                    class
                };
                return (format!("{this_class} *this"), None);
            }
            if result_at == Some(i) {
                return (String::new(), None);
            }
            let hint = u8::try_from(i).ok().and_then(|p| f.param_hints.get(&p));
            let float_only = floats & (1u8 << i.min(7)) != 0;
            let plain = if float_only {
                "float"
            } else {
                word_type(ctx.bitness)
            };
            let hint = hint.filter(|_| !float_only);
            let recorded = ctx
                .debug_params
                .get(i)
                .and_then(|p| p.type_name.clone())
                .or_else(|| typed.get(&i).cloned());
            let stated_ty = recorded.clone().filter(|_| var_typed.contains(&i));
            let ty = match (
                stated_ty
                    .as_ref()
                    .or_else(|| i.checked_sub(lead).and_then(|j| declared.get(j))),
                hint,
                recorded,
            ) {
                (Some(ty), _, _) => ty.clone(),
                (None, Some(c), _) => format!("{c} *"),
                (None, None, Some(ty)) => ty,
                (None, None, None) => plain.to_owned(),
            };
            let float = match ty.as_str() {
                "float" => Some(Ty::F32),
                "double" => Some(Ty::F64),
                _ => None,
            };
            let sep = if ty.ends_with(['*', '&']) { "" } else { " " };
            (format!("{ty}{sep}{key}"), u8::try_from(i).ok().zip(float))
        })
        .unzip();
    (params, floated.into_iter().flatten().collect())
}

/// The library prototype a function follows ([`library`]).
#[derive(Debug, Clone)]
pub(super) struct Library {
    /// Its result type, as the library spells it.
    pub(super) ret: &'static str,
    /// What the result comes back as.
    pub(super) returns: lift::Returns,
    /// Its parameter types, by header position.
    pub(super) params: Vec<&'static str>,
}

impl Ctx<'_> {
    /// Tells whether the library prototype the function follows returns
    /// nothing ([`Ctx::library`]).
    pub(super) fn library_void(&self) -> bool {
        self.library
            .as_ref()
            .is_some_and(|l| l.returns == lift::Returns::Nothing)
    }
}

/// Returns the C name a function's name spells, with the bytes a
/// `__stdcall` decoration says it pops.
///
/// The name is the agent's, else the raw symbol's, else the one discovery
/// found. A mangled C++ or MSVC name (`_Z5closei`, `?close@@YAXH@Z`)
/// spells no C function. On a 32-bit PE a symbol of the program's own
/// table carries the compiler's decoration: `_name` for `__cdecl` and
/// `_name@N` for `__stdcall` popping `N` bytes. An export, an import and
/// an agent's name are spelled as they are.
///
/// # Arguments
///
/// * `ctx` - The program, its analysis and the overlay.
/// * `f` - The function.
pub(super) fn c_name(ctx: &Ctx<'_>, f: &Function) -> Option<(String, Option<u32>)> {
    let symbol = if ctx.overlay.names.contains_key(&f.entry) {
        None
    } else {
        let at = |va| ctx.analysis.symbol_at(ctx.program, va);
        at(f.entry).or_else(|| at(f.thunk?))
    };
    let raw = symbol.map_or_else(
        || name_of(ctx.analysis, ctx.overlay, f.entry),
        |s| s.name.clone(),
    );
    let bare = crate::analysis::bare_name(&raw);
    if bare.starts_with('?') || crate::search::demangled_name(bare) != bare {
        return None;
    }
    let decorated = ctx.bitness == 32
        && ctx.program.format == BinaryFormat::Pe
        && symbol.is_some_and(|s| match s.kind {
            SymbolKind::Local => true,
            SymbolKind::Import | SymbolKind::Export | SymbolKind::Forwarder | SymbolKind::Data => {
                false
            }
        });
    let (name, pops) = match bare.strip_prefix('_').filter(|_| decorated) {
        Some(c) => match c.rsplit_once('@') {
            Some((n, bytes)) => (n, Some(bytes.parse().ok()?)),
            None => (c, None),
        },
        None => (bare, None),
    };
    Some((name.to_owned(), pops))
}

/// Returns the type library's declaration of the C function a function's
/// name spells ([`c_name`]), with the bytes its decoration says it pops.
///
/// # Arguments
///
/// * `ctx` - The program, its analysis and the overlay.
/// * `f` - The function.
pub(super) fn c_decl(ctx: &Ctx<'_>, f: &Function) -> Option<(&'static Decl, Option<u32>)> {
    let (name, pops) = c_name(ctx, f)?;
    Some((typelib::declared(&name, ctx.program.format)?, pops))
}

/// Returns the type library's prototype of the C function a function is,
/// when nothing states a prototype of its own and the code agrees with it.
///
/// The debug information's entry for the function, a stated prototype or
/// a signature rules the library out, `void f(void)` included. The code
/// agrees when:
///
/// * it takes as many positions as the declaration: registers, or on a
///   32-bit target the stack words, which a `__stdcall` decoration's
///   byte count matches too ([`c_decl`]);
/// * it reads a variable list exactly when the declaration has one;
/// * each position's register class is the declaration's: in C order on
///   Microsoft x64, each class in its own sequence on System V and arm64
///   ([`by_class`]), whose reads the shape checks ([`Shape`]);
/// * no caller reads a result the declaration says is `void`.
///
/// A 32-bit declaration with a two-word parameter is not followed, since
/// the header lists a position per stack word. The prototype is then what
/// the function is, its result type included.
///
/// # Arguments
///
/// * `ctx` - The function's state, its convention and shape known.
/// * `f` - The function.
/// * `shape` - What it takes ([`Shape`]).
pub(super) fn library(ctx: &Ctx<'_>, f: &Function, shape: &Shape) -> Option<Library> {
    if ctx.stated.is_some()
        || f.signature.is_some()
        || ctx.program.debug_function(f.entry).is_some()
    {
        return None;
    }
    let (decl, pops) = c_decl(ctx, f)?;
    let word = u8::try_from(ctx.bitness).unwrap_or(64);
    let pass = |ty| typelib::pass_of(ty, word, ctx.program.format);
    let returns = lift::Returns::of(pass(decl.ret), word);
    let proto = lift::library_prototype(decl, ctx.bitness, ctx.program.format);
    let words = usize::from(proto.params);
    let agrees = words == shape.count
        && words == decl.params.len()
        && proto.variadic == ctx.variadic
        && pops.is_none_or(|n| usize::try_from(n).ok() == words.checked_mul(4))
        && !(returns == lift::Returns::Nothing && f.returns_value == Some(true));
    let classed: Vec<_> = decl
        .params
        .iter()
        .map(|p| (p.ty, matches!(pass(p.ty), Some(typelib::Pass::Float(_)))))
        .collect();
    let lead = u32::try_from(lead(ctx)).unwrap_or(u32::MAX);
    let params = match (agrees, ctx.bitness, ctx.conv.float_seq) {
        (false, _, _) => None,
        (true, 32, _) => Some(classed.iter().map(|(ty, _)| *ty).collect()),
        (true, _, true) => by_class(&classed, shape.floats(), lead),
        (true, _, false) => (proto.floats.checked_shl(lead) == Some(shape.floats()))
            .then(|| classed.iter().map(|(ty, _)| *ty).collect()),
    }?;
    Some(Library {
        ret: decl.ret,
        returns,
        params,
    })
}

/// Decides what a declaration says the function returns, and so whether
/// a value left in the result register is a result.
///
/// The stated prototype says it, else the library prototype the function
/// follows ([`library`], kept in [`Ctx::library`]); with neither, the
/// signature's `void` or the callers' verdict decides alone.
///
/// # Arguments
///
/// * `ctx` - The function's state, its convention and shape known.
/// * `f` - The function.
/// * `shape` - What it takes ([`Shape`]).
///
/// # Returns
///
/// What the stated prototype returns, and what the stated or the library
/// prototype returns.
pub(super) fn returns(
    ctx: &mut Ctx<'_>,
    f: &Function,
    shape: &Shape,
) -> (Option<lift::Returns>, Option<lift::Returns>) {
    ctx.library = library(ctx, f, shape);
    let word = u8::try_from(ctx.bitness).unwrap_or(64);
    let stated = ctx.stated.map(|p| match &p.ret {
        None => lift::Returns::Nothing,
        Some(ty) => lift::Returns::of(ty.pass(&ctx.overlay.types, word, ctx.program.format), word),
    });
    let declared = stated.or(ctx.library.as_ref().map(|l| l.returns));
    ctx.unused_result = match (declared, &f.signature) {
        (Some(r), _) => r == lift::Returns::Nothing,
        (None, Some(s)) => s.ret == "void",
        (None, None) => f.returns_value == Some(false),
    };
    (stated, declared)
}

/// Returns the declared parameter types a function's header prints.
///
/// They come from the debug information when a prototype is stated, else
/// from the function's signature or the type library's prototype of its
/// name ([`Ctx::library`]).
///
/// # Arguments
///
/// * `ctx` - The function's state.
/// * `f` - The function.
///
/// # Returns
///
/// The declared types, from the first parameter after `this` and the
/// hidden result pointer.
fn declared(ctx: &Ctx<'_>, f: &Function) -> Vec<String> {
    match (ctx.stated, &f.signature, &ctx.library) {
        (Some(_), _, _) => ctx
            .debug_params
            .iter()
            .map(|p| p.type_name.clone().unwrap_or_default())
            .collect(),
        (None, Some(s), _) => s.params.clone(),
        (None, None, Some(l)) => l.params.iter().map(|p| (*p).to_owned()).collect(),
        (None, None, None) => Vec::new(),
    }
}

/// Returns how many header positions come before the first declared
/// parameter: `this`, and the hidden result pointer when it comes first.
///
/// # Arguments
///
/// * `ctx` - The function's state.
fn lead(ctx: &Ctx<'_>) -> usize {
    usize::from(ctx.this_param)
        + usize::from(
            ctx.result_param
                .is_some_and(|r| r <= u8::from(ctx.this_param)),
        )
}

/// Returns a declaration's parameter types in the order of the header
/// positions a convention that counts float arguments apart fills.
///
/// System V passes the floats in `xmm0` on and the rest in `rdi` on,
/// each class in C order, and the header lists the integer registers
/// first: `frexp(double, int *)` arrives as `rdi` then `xmm0`.
///
/// # Arguments
///
/// * `params` - The declared types in C order, each with whether it
///   passes as a float.
/// * `floats` - The header positions a float arrives in, a bit each.
/// * `lead` - The header positions before the first declared one.
///
/// # Returns
///
/// The types by header position, or `None` when the declaration has a
/// float where the code has none or the other way round.
fn by_class(params: &[(&'static str, bool)], floats: u8, lead: u32) -> Option<Vec<&'static str>> {
    let mut sse = params.iter().filter(|p| p.1).map(|p| p.0);
    let mut int = params.iter().filter(|p| !p.1).map(|p| p.0);
    let ordered = (0..params.len())
        .map(|j| {
            let bit = u32::try_from(j).map_or(7, |j| j.saturating_add(lead).min(7));
            if floats & (1u8 << bit) != 0 {
                sse.next()
            } else {
                int.next()
            }
        })
        .collect::<Option<Vec<_>>>()?;
    (sse.next().is_none() && int.next().is_none()).then_some(ordered)
}

/// Returns the result type a function's header prints.
///
/// It is the width the body returns, unless a stated, debug, signature,
/// library ([`Ctx::library`]) or class-hint prototype says otherwise.
///
/// # Arguments
///
/// * `ctx` - The function's state.
/// * `f` - The function.
/// * `value_return` - The body returns a value.
fn result_type(ctx: &Ctx<'_>, f: &Function, value_return: bool) -> String {
    let inferred = match (value_return, ctx.ret_bits) {
        (false, _) => "void",
        (true, _) if f.ret_float == Some(32) || ctx.x87_ret == 32 => "float",
        (true, _) if f.ret_float.is_some() => "double",
        (true, 32) if ctx.ret_sse => "float",
        (true, _) if ctx.ret_sse => "double",
        (true, 8) => "uint8_t",
        (true, 16) => "uint16_t",
        (true, 32) => "uint32_t",
        (true, _) => word_type(ctx.bitness),
    };
    let ret_ty = ctx.debug_ret.as_deref().unwrap_or(inferred);
    let ret_ty = f.signature.as_ref().map_or_else(
        || match &ctx.library {
            Some(l) => l.ret.to_owned(),
            None => f
                .ret_hint
                .as_ref()
                .filter(|_| f.ret_float.is_none())
                .map_or(ret_ty.to_owned(), |c| format!("{c} *")),
        },
        |s| s.ret.clone(),
    );
    match ctx.stated {
        Some(_) => ctx.debug_ret.clone().unwrap_or_else(|| "void".to_owned()),
        None => ret_ty,
    }
}
