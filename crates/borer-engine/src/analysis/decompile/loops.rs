//! Loop recovery on the finished text: `while` and `for` from the guarded
//! `do`/`while` a compiler's loop inversion leaves, and `for` from a
//! counted `while`.
//!
//! A `do` whose first test the values set before it decide is a `while`
//! too ([`entry`]).
//!
//! A loop that only computes its own test reads as `while (test);`
//! ([`spin`]).

use super::ctext::{Ast, Bin, expression, named_type, tokens as c_tokens};
use super::*;

mod entry;
mod guard;
mod linear;
pub(super) use entry::decided_loops;
pub(super) use guard::guarded_loops;
mod spin;

/// Lines the scan for a later write of a moved variable reads before it
/// gives up.
const DEAD_SCAN_MAX: usize = 200;

/// Rewrites the inverted and counted loops of a body as `while` and `for`.
///
/// A compiler tests a loop's condition once before entering it and then
/// at its bottom: `if (C) { do { B } while (C); }` is `while (C) { B }`.
/// When the guard is the condition with the loop variable's first value
/// put in (`if (p->list != 0) { v = p->list; do { B; v = *v; } while (v !=
/// 0); }`), the loop is `for (v = p->list; v != 0; v = *v) { B }`, and with
/// no step at the body's end it is `v = p->list; while (v != 0) { B }`;
/// either way `v` is assigned on the path that skipped the loop too, so
/// it must be dead there ([`dead_after`]); other first values set beside
/// `v` stay in front of the loop under the same rule, when neither the
/// condition nor `v`'s value reads them and they do not read `v`.
/// `v = k; while (C) { B; v += 1; }` is a `for` as it stands. A loop body
/// that continues at its own level
/// keeps its form when a `for` would run the step on the way to the test
/// where the `do` did not, and no rewrite takes a loop that holds a label.
/// A loop that only computes its own test is `while (test);`
/// ([`spin::spins`]).
///
/// # Arguments
///
/// * `lines` - The body lines, rewritten in place.
/// * `word` - The image's word in bits, `None` where the caller does not
///   know it.
/// * `seen` - The names a reader outside the function sees
///   ([`Shown::seen`]).
///
/// # Returns
///
/// Whether anything was rewritten.
pub(super) fn recover_loops(
    lines: &mut Vec<String>,
    word: Option<u8>,
    seen: &BTreeSet<String>,
) -> bool {
    let mut changed = false;
    let mut k = 0;
    while k < lines.len() {
        if guarded_loop(lines, k, word, seen)
            || positive_guarded_for(lines, k, word, seen)
            || counted_while(lines, k)
            || returning_while(lines, k)
            || exit_arm(lines, k)
            || shared_return(lines, k)
            || spin::spins(lines, k)
        {
            changed = true;
            continue;
        }
        k += 1;
    }
    changed
}

/// The parts of an `if (G) { inits; do { B } while (C); }`.
pub(super) struct Guarded {
    /// The indentation of the `if`.
    pub(super) pad: usize,
    /// The guard `G`.
    pub(super) guard: String,
    /// The line of the `if`'s closing brace.
    pub(super) close: usize,
    /// The line of the `} while (C);`.
    pub(super) latch: usize,
    /// The loop's test `C`.
    pub(super) cond: String,
    /// The line of the `do {`.
    pub(super) d: usize,
}

/// Reads the `if (G) { inits; do { B } while (C); }` at line `k`, whose
/// `do` is the last statement of the `if` and which holds no label.
///
/// # Arguments
///
/// * `lines` - The body lines.
/// * `k` - The line of the `if`.
///
/// # Returns
///
/// Its parts, `None` for any other line.
pub(super) fn guarded_parts(lines: &[String], k: usize) -> Option<Guarded> {
    let open = lines.get(k)?;
    let pad = indent_of(open);
    let guard = if_opener(open.trim())?.to_owned();
    let inner = pad + 2;
    let close =
        closing(lines, k, pad).filter(|&c| lines.get(c).is_some_and(|l| l.trim() == "}"))?;
    let latch = close.checked_sub(1).filter(|&l| l > k)?;
    let cond = lines
        .get(latch)
        .filter(|l| indent_of(l) == inner)
        .and_then(|l| l.trim().strip_prefix("} while (")?.strip_suffix(");"))?
        .to_owned();
    let d = (k + 1..latch)
        .rev()
        .find(|&j| {
            lines
                .get(j)
                .is_some_and(|l| indent_of(l) <= inner && !l.trim().is_empty())
        })
        .filter(|&j| {
            lines
                .get(j)
                .is_some_and(|l| l.trim() == "do {" && indent_of(l) == inner)
        })?;
    let region = lines.get(k + 1..close).unwrap_or(&[]);
    if region.iter().any(|l| is_label(l)) {
        return None;
    }
    Some(Guarded {
        pad,
        guard,
        close,
        latch,
        cond,
        d,
    })
}

/// Rewrites the `if (G) { inits; do { B } while (C); }` at line `k`.
///
/// # Arguments
///
/// * `lines` - The body lines.
/// * `k` - The line of the `if`.
/// * `word` - The image's word in bits, `None` where it is not known.
/// * `seen` - The names a reader outside the function sees.
///
/// # Returns
///
/// Whether the `if` was a guarded loop and became a `while` or a `for`.
fn guarded_loop(
    lines: &mut Vec<String>,
    k: usize,
    word: Option<u8>,
    seen: &BTreeSet<String>,
) -> bool {
    let Some(parts) = guarded_parts(lines, k) else {
        return false;
    };
    let (pad, close) = (parts.pad, parts.close);
    let inits = lines.get(k + 1..parts.d).unwrap_or(&[]);
    let body = lines.get(parts.d + 1..parts.latch).unwrap_or(&[]);
    let Some(parsed) = guarded_inits(inits, pad + 2) else {
        return false;
    };
    let cond = &parts.cond;
    let last = parsed.iter().rposition(|(v, _)| mentions_ident(cond, v));
    let counted = match last {
        None if parsed.is_empty() && same_condition(&parts.guard, cond) => None,
        None => return false,
        Some(at) => {
            let Some(&(v, value)) = parsed.get(at) else {
                return false;
            };
            let others = parsed.iter().enumerate().filter(|(i, _)| *i != at);
            let kept = others.clone().all(|(_, (o, _))| {
                *o != v && !mentions_ident(cond, o) && dead_after(lines, close + 1, pad, o)
            });
            let same = same_condition(&parts.guard, &rename_word(cond, v, &format!("({value})")));
            if !kept
                || !same
                || !apart(&parsed, at)
                || !dead_after(lines, close + 1, pad, v)
                || !hoistable(lines, &parsed, &parts.guard, word, seen)
            {
                return false;
            }
            step_of(body, pad + 4, v).map(|s| Counted {
                at,
                idx: body.len() - 1,
                step: s.to_owned(),
            })
        }
    };
    let out = guarded_lines(&parts, inits, body, (&parsed, counted, last), cond);
    lines.splice(k..=close, out);
    true
}

/// Reads the inits of a guarded loop: plain assignments of pure values at
/// the `if`'s inner level.
///
/// # Arguments
///
/// * `inits` - The lines between the `if` and the `do`.
/// * `inner` - The indentation inside the `if`.
///
/// # Returns
///
/// Each init's variable and value, `None` when a line is anything else.
pub(super) fn guarded_inits(inits: &[String], inner: usize) -> Option<Vec<(&str, &str)>> {
    inits
        .iter()
        .map(|l| plain_assignment(l).filter(|(_, r)| indent_of(l) == inner && !impure(r)))
        .collect()
}

/// Tells whether the init at `at` can move past the others into a `for`
/// header: no other init reads its variable, and its value reads none of
/// theirs.
///
/// # Arguments
///
/// * `parsed` - Each init's variable and value.
/// * `at` - The init to move.
pub(super) fn apart(parsed: &[(&str, &str)], at: usize) -> bool {
    let Some(&(v, value)) = parsed.get(at) else {
        return false;
    };
    parsed
        .iter()
        .enumerate()
        .filter(|(i, _)| *i != at)
        .all(|(_, (o, r))| !mentions_ident(r, v) && !mentions_ident(value, o))
}

/// Tells whether the inits may run on the path that skipped the loop,
/// where the guard was false: each must be proved unobservable there and
/// unable to trap.
///
/// An init's variable must be a local of this function no address reaches
/// ([`hoist_local`]); a global or a name of unknown kind stays under the
/// `if`, since a callee or a caller sees the store. Its value may not
/// divide (a zero divisor traps), and every read of memory in it must be
/// one the guard makes on every path ([`linear::always_reads`]), through
/// names no earlier init sets: under `if (a1 != 0)`, an init `v =
/// *(uint64_t*)(a1 + 8);` moved out reads through `a1` when it is 0.
///
/// # Arguments
///
/// * `lines` - The function's lines, for the addresses taken.
/// * `parsed` - Each init's variable and value.
/// * `guard` - The guard.
/// * `word` - The image's word in bits, `None` where it is not known.
/// * `seen` - The names a reader outside the function sees.
pub(super) fn hoistable(
    lines: &[String],
    parsed: &[(&str, &str)],
    guard: &str,
    word: Option<u8>,
    seen: &BTreeSet<String>,
) -> bool {
    let Some(g) = linear::read(guard, 64) else {
        return false;
    };
    let mut made = Vec::new();
    linear::always_reads(&g, &mut made);
    parsed.iter().enumerate().all(|(i, (t, value))| {
        let Some(v) = linear::read(value, 64)
            .filter(|v| hoist_local(lines, t, word, seen) && !linear::divides(v))
        else {
            return false;
        };
        let mut reads = Vec::new();
        linear::memory_reads(&v, &mut reads);
        let earlier = parsed.get(..i).unwrap_or(&[]);
        reads.iter().all(|r| {
            let mut names = Vec::new();
            interp::names_in(r, &mut names);
            made.contains(r) && earlier.iter().all(|(e, _)| !names.contains(e))
        })
    })
}

/// The init a `for` header counts on.
pub(super) struct Counted {
    /// The init's index among the inits.
    pub(super) at: usize,
    /// The step's line in the loop body.
    pub(super) idx: usize,
    /// The step's text.
    pub(super) step: String,
}

/// Tells whether a name is a variable of this function only: one a store
/// to on the path that skipped a loop no reader outside the function sees.
///
/// That is a numbered variable, a parameter, a frame slot or a general
/// register of the image's word ([`linear::is_word_gpr`]; none where the
/// word is not known), with no address taken anywhere. A name a reader
/// outside the function sees (a global, the register a second result
/// comes back in) is none, whatever its spelling.
///
/// # Arguments
///
/// * `lines` - The function's lines.
/// * `t` - The name.
/// * `word` - The image's word in bits, `None` where it is not known.
/// * `seen` - The names a reader outside the function sees
///   ([`Shown::seen`]).
pub(super) fn hoist_local(
    lines: &[String],
    t: &str,
    word: Option<u8>,
    seen: &BTreeSet<String>,
) -> bool {
    let kind = vars::is_var_name(t)
        || is_param_name(t)
        || crate::analysis::protos::local_depth(t).is_some()
        || word.is_some_and(|w| linear::is_word_gpr(t, w));
    let amp = format!("&{t}");
    kind && !seen.contains(t)
        && !lines
            .iter()
            .any(|l| l.contains(&amp) && takes_address(l, t))
}

/// Returns the lines that replace a guarded loop.
///
/// They are every init but the counted one in front of `for (v = e; head;
/// step)`, the step's line left out of the body, or every init in front of
/// `while (head)`, the test's own variable's last.
///
/// # Arguments
///
/// * `parts` - The guarded loop ([`guarded_parts`]).
/// * `inits` - The init lines.
/// * `body` - The loop body's lines.
/// * `(parsed, counted, last)` - Each init's variable and value; for a
///   `for` the counted init ([`Counted`]); for a `while` the init that
///   goes last, one that may move past the others ([`apart`]).
/// * `head` - The loop's test.
pub(super) fn guarded_lines(
    parts: &Guarded,
    inits: &[String],
    body: &[String],
    (parsed, counted, last): (&[(&str, &str)], Option<Counted>, Option<usize>),
    head: &str,
) -> Vec<String> {
    let pad_s = " ".repeat(parts.pad);
    let dedent = |l: &String| l.strip_prefix("  ").unwrap_or(l).to_owned();
    let close = std::iter::once(format!("{pad_s}}}"));
    let skip = |skipped: usize| move |(i, l): (usize, &String)| (i != skipped).then(|| dedent(l));
    match counted.and_then(|Counted { at, idx, step }| Some((at, idx, step, parsed.get(at)?))) {
        Some((at, idx, step, &(v, value))) => {
            let step = step
                .strip_prefix(&format!("{v} = {v} + "))
                .filter(|inc| parse_const(inc).is_some())
                .map_or(step.clone(), |inc| format!("{v} += {inc}"));
            inits
                .iter()
                .enumerate()
                .filter_map(skip(at))
                .chain(std::iter::once(format!(
                    "{pad_s}for ({v} = {value}; {head}; {step}) {{"
                )))
                .chain(body.iter().enumerate().filter_map(skip(idx)))
                .chain(close)
                .collect()
        }
        None => inits
            .iter()
            .enumerate()
            .filter_map(skip(last.unwrap_or(usize::MAX)))
            .chain(last.and_then(|at| inits.get(at)).map(dedent))
            .chain(std::iter::once(format!("{pad_s}while ({head}) {{")))
            .chain(body.iter().map(dedent))
            .chain(close)
            .collect(),
    }
}

/// Rewrites `if ((int32_t)n > 0) { v = 0; do { B; v += 1; } while ((uint32_t)n != v); }`
/// at line `k` as `for (v = 0; (int32_t)v < (int32_t)n; v += 1) { B }`.
///
/// The counter's first value moves out of the guard, so the counter must
/// be a name [`hoist_local`] takes.
///
/// # Arguments
///
/// * `lines` - The body lines.
/// * `k` - The line of the `if`.
/// * `word` - The image's word in bits, `None` where it is not known.
/// * `seen` - The names a reader outside the function sees.
///
/// # Returns
///
/// Whether the guarded loop became a `for`.
fn positive_guarded_for(
    lines: &mut Vec<String>,
    k: usize,
    word: Option<u8>,
    seen: &BTreeSet<String>,
) -> bool {
    let Some(open) = lines.get(k) else {
        return false;
    };
    let pad = indent_of(open);
    let Some(guard) = if_opener(open.trim()) else {
        return false;
    };
    let Some(n) = guard
        .strip_prefix("(int32_t)")
        .and_then(|s| s.strip_suffix(" > 0"))
        .filter(|s| is_param_name(s) || is_register_name(s) || vars::is_var_name(s))
        .map(str::to_owned)
    else {
        return false;
    };
    let inner = pad + 2;
    let Some(close) =
        closing(lines, k, pad).filter(|&c| lines.get(c).is_some_and(|l| l.trim() == "}"))
    else {
        return false;
    };
    if close < k + 5 {
        return false;
    }
    let Some((v, "0")) = lines
        .get(k + 1)
        .filter(|l| indent_of(l) == inner)
        .and_then(|l| plain_assignment(l))
        .filter(|(lhs, _)| is_register_name(lhs) || vars::is_var_name(lhs))
        .filter(|(lhs, _)| hoist_local(lines, lhs, word, seen))
    else {
        return false;
    };
    let v = v.to_owned();
    let do_ok = lines
        .get(k + 2)
        .is_some_and(|l| indent_of(l) == inner && l.trim() == "do {");
    let latch = close - 1;
    let Some(cond) = lines
        .get(latch)
        .filter(|_| do_ok)
        .filter(|l| indent_of(l) == inner)
        .and_then(|l| l.trim().strip_prefix("} while (")?.strip_suffix(");"))
        .map(str::to_owned)
    else {
        return false;
    };
    let matches_cond = [
        format!("(uint32_t){n} != {v}"),
        format!("{v} != (uint32_t){n}"),
    ]
    .contains(&cond);
    let region = lines.get(k + 1..close).unwrap_or(&[]);
    let body = lines.get(k + 3..latch).unwrap_or(&[]);
    if !matches_cond
        || v == n
        || region.iter().any(|l| is_label(l))
        || region
            .iter()
            .any(|l| l.contains(&format!("&{v}")) || l.contains(&format!("&{n}")))
        || assigned_values(region, &n) > 0
        || assigned_values(body, &v) != 1
        || continues_at_top(body)
        || breaks_at_top(body)
        || !dead_after(lines, close + 1, pad, &v)
    {
        return false;
    }
    let Some(raw_step) = step_of(body, inner + 2, &v) else {
        return false;
    };
    if raw_step != format!("{v} += 1") && raw_step != format!("{v} = {v} + 1") {
        return false;
    }
    let pad_s = " ".repeat(pad);
    let for_cond = format!("(int32_t){v} < (int32_t){n}");
    let dedent = |l: &String| l.strip_prefix("  ").unwrap_or(l).to_owned();
    let rewritten: Vec<String> =
        std::iter::once(format!("{pad_s}for ({v} = 0; {for_cond}; {v} += 1) {{"))
            .chain(body.get(..body.len() - 1).unwrap_or(&[]).iter().map(dedent))
            .chain(std::iter::once(format!("{pad_s}}}")))
            .collect();
    lines.splice(k..=close, rewritten);
    true
}

/// Splits a loop counter's initialization, `a = b = v = value;`, into the
/// earlier targets (`a = b`), the counter and its value.
///
/// A chain whose value reads any of its own targets is refused: rewritten
/// apart, `rax = rcx = rax + 1;` would give `rcx` the new `rax` plus one.
///
/// # Arguments
///
/// * `init` - The initialization line.
///
/// # Returns
///
/// The earlier targets (if any), the counter and its value, or `None` for
/// a line that is no pure assignment chain of names.
fn counter_init(init: &str) -> Option<(Option<String>, String, String)> {
    let (chain, value) = init.trim().strip_suffix(';')?.rsplit_once(" = ")?;
    let value = value.trim().to_owned();
    let (prefix, v) = match chain.rsplit_once(" = ") {
        Some((p, v)) => (Some(p.trim().to_owned()), v.trim().to_owned()),
        None => (None, chain.trim().to_owned()),
    };
    let clean = is_ident(&v)
        && !impure(&value)
        && prefix.as_ref().is_none_or(|p| {
            !mentions_ident(&value, &v)
                && p.split(" = ")
                    .all(|lhs| is_ident(lhs) && !mentions_ident(&value, lhs))
        });
    clean.then_some((prefix, v, value))
}

/// Rewrites the `v = init; while (C) { B; step }` at line `k` as a `for`,
/// the step found as [`entry::step`] finds it.
///
/// # Arguments
///
/// * `lines` - The body lines.
/// * `k` - The line of the assignment.
///
/// # Returns
///
/// Whether the loop became a `for`.
fn counted_while(lines: &mut Vec<String>, k: usize) -> bool {
    let (Some(init), Some(head)) = (lines.get(k), lines.get(k + 1)) else {
        return false;
    };
    let pad = indent_of(init);
    let Some((prefix, v, value)) = counter_init(init) else {
        return false;
    };
    let Some(cond) = head
        .trim()
        .strip_prefix("while (")
        .and_then(|r| r.strip_suffix(") {"))
        .filter(|c| indent_of(head) == pad && mentions_ident(c, &v))
        .map(str::to_owned)
    else {
        return false;
    };
    let Some(close) = closing(lines, k + 1, pad) else {
        return false;
    };
    if lines.get(close).is_none_or(|l| l.trim() != "}") {
        return false;
    }
    let body = lines.get(k + 2..close).unwrap_or(&[]);
    if body.iter().any(|l| is_label(l)) {
        return false;
    }
    let Some((at, step)) = entry::step(body, pad, &v) else {
        return false;
    };
    let pad_s = " ".repeat(pad);
    let mut rewritten: Vec<String> = Vec::new();
    if let Some(p) = prefix {
        rewritten.push(format!("{pad_s}{p} = {value};"));
    }
    rewritten.push(format!("{pad_s}for ({v} = {value}; {cond}; {step}) {{"));
    rewritten.extend(
        body.iter()
            .enumerate()
            .filter(|&(i, _)| i != at)
            .map(|(_, l)| l.clone()),
    );
    rewritten.push(format!("{pad_s}}}"));
    lines.splice(k..=close, rewritten);
    true
}

/// Rewrites a two-return counted `while (1)` at line `k` as a `for` loop.
///
/// The counter initialized on line `k` and checked by an opening
/// `if (C) return R;` and a second `if (C2) { return R; }` becomes a `for`
/// loop with `if (C2) { break; }` and `return R;` after the loop.
///
/// # Arguments
///
/// * `lines` - The body lines.
/// * `k` - The line of the counter initialization.
///
/// # Returns
///
/// Whether the loop became a `for`.
fn returning_while(lines: &mut Vec<String>, k: usize) -> bool {
    let (Some(init), Some(head)) = (lines.get(k), lines.get(k + 1)) else {
        return false;
    };
    let pad = indent_of(init);
    if indent_of(head) != pad || head.trim() != "while (1) {" {
        return false;
    }
    let Some((prefix, v, value)) = counter_init(init) else {
        return false;
    };
    let Some(close) =
        closing(lines, k + 1, pad).filter(|&c| lines.get(c).is_some_and(|l| l.trim() == "}"))
    else {
        return false;
    };
    if close < k + 7
        || (k + 2..close).any(|j| {
            lines.get(j).is_some_and(|l| is_label(l))
                || (lines.get(j).is_some_and(|l| breaks(l.trim())) && breaks_loop(lines, k + 1, j))
        })
    {
        return false;
    }
    let Some((exit_cond, ret)) = lines
        .get(k + 2)
        .filter(|l| indent_of(l) == pad + 2)
        .and_then(|l| l.trim().strip_prefix("if (")?.split_once(") return "))
        .and_then(|(c, r)| Some((c.to_owned(), r.strip_suffix(';')?.to_owned())))
        .filter(|(c, _)| mentions_ident(c, &v) && !impure(c))
    else {
        return false;
    };
    let Some(c2) = lines
        .get(k + 3)
        .filter(|l| indent_of(l) == pad + 2)
        .and_then(|l| if_opener(l.trim()))
        .map(str::to_owned)
    else {
        return false;
    };
    let same_ret = lines
        .get(k + 4)
        .is_some_and(|l| indent_of(l) == pad + 4 && l.trim() == format!("return {ret};"))
        && lines
            .get(k + 5)
            .is_some_and(|l| indent_of(l) == pad + 2 && l.trim() == "}");
    let Some(raw_step) = lines
        .get(k + 6..close)
        .filter(|_| same_ret)
        .and_then(|b| step_of(b, pad + 2, &v))
    else {
        return false;
    };
    let step = if raw_step == format!("{v} = {v} + 1") {
        format!("{v} += 1")
    } else {
        raw_step.to_owned()
    };
    let pad_s = " ".repeat(pad);
    let cond = invert_condition(&exit_cond);
    let mut rewritten: Vec<String> = Vec::new();
    if let Some(p) = prefix {
        rewritten.push(format!("{pad_s}{p} = {value};"));
    }
    rewritten.push(format!("{pad_s}for ({v} = {value}; {cond}; {step}) {{"));
    rewritten.push(format!("{pad_s}  if ({c2}) {{"));
    rewritten.push(format!("{pad_s}    break;"));
    rewritten.push(format!("{pad_s}  }}"));
    rewritten.extend(lines.get(k + 6..close - 1).unwrap_or(&[]).iter().cloned());
    rewritten.push(format!("{pad_s}}}"));
    rewritten.push(format!("{pad_s}return {ret};"));
    lines.splice(k..=close, rewritten);
    true
}

/// Moves the statements an endless loop runs on its way out after it:
/// `while (1) { A; if (C) { T; break; } B }` is `while (1) { A; if (C) {
/// break; } B } T`.
///
/// The `break` is the loop's only one, so the line after the loop is
/// reached only through it and `T` runs there exactly when it ran before.
/// `T` may hold no label, `break`, `continue` or `case`, which would bind
/// to something else once moved.
///
/// # Arguments
///
/// * `lines` - The body lines.
/// * `k` - The line of the `while (1) {`.
///
/// # Returns
///
/// Whether the exit's statements moved.
fn exit_arm(lines: &mut Vec<String>, k: usize) -> bool {
    let Some(open) = lines.get(k).filter(|l| l.trim() == "while (1) {") else {
        return false;
    };
    let pad = indent_of(open);
    let Some(close) =
        closing(lines, k, pad).filter(|&c| lines.get(c).is_some_and(|l| l.trim() == "}"))
    else {
        return false;
    };
    let owned: Vec<usize> = (k + 1..close)
        .filter(|&j| lines.get(j).is_some_and(|l| breaks(l.trim())) && breaks_loop(lines, k, j))
        .collect();
    let &[j] = owned.as_slice() else {
        return false;
    };
    let at = |n: usize, text: &str, ind: usize| {
        lines
            .get(n)
            .is_some_and(|l| l.trim() == text && indent_of(l) == ind)
    };
    if !at(j, "break;", pad + 4) || !at(j + 1, "}", pad + 2) {
        return false;
    }
    let Some(o) = (k + 1..j)
        .rev()
        .find(|&o| lines.get(o).is_some_and(|l| indent_of(l) <= pad + 2))
        .filter(|&o| lines.get(o).is_some_and(|l| if_opener(l.trim()).is_some()))
    else {
        return false;
    };
    let exit = lines.get(o + 1..j).unwrap_or(&[]);
    if exit.is_empty()
        || exit.iter().any(|l| {
            let t = l.trim();
            is_label(l) || t.contains("break;") || t.contains("continue;") || is_case(t)
        })
    {
        return false;
    }
    let moved: Vec<String> = exit
        .iter()
        .map(|l| l.get(4..).unwrap_or(l.trim_start()).to_owned())
        .collect();
    lines.splice(close + 1..close + 1, moved);
    lines.drain(o + 1..j);
    true
}

/// Turns a loop's `return R;` into `break;` when the loop is followed by
/// that same `return R;`: `for (...) { if (C) { return R; } } return R;`
/// is `for (...) { if (C) { break; } } return R;`.
///
/// Leaving the loop reaches the `return R;` right after it with nothing
/// run between, so `R` is read in the same state and the function returns
/// the same value; the one return is what the machine shares between both
/// ways out. A `return` inside a nested loop or `switch` stays, where a
/// `break` would leave that instead.
///
/// # Arguments
///
/// * `lines` - The body lines.
/// * `k` - The line of the loop's opener.
///
/// # Returns
///
/// Whether a `return` became a `break`.
fn shared_return(lines: &mut [String], k: usize) -> bool {
    let Some(open) = lines.get(k).map(|l| l.trim()) else {
        return false;
    };
    if !["while (", "for (", "do {"]
        .iter()
        .any(|p| open.starts_with(p))
        || !open.ends_with('{')
    {
        return false;
    }
    let pad = lines.get(k).map_or(0, |l| indent_of(l));
    let Some((close, ret)) = closing(lines, k, pad).and_then(|c| {
        lines
            .get(c + 1)
            .filter(|l| indent_of(l) == pad && l.trim().starts_with("return "))
            .map(|l| (c, l.trim().to_owned()))
    }) else {
        return false;
    };
    let inner: Vec<usize> = (k + 1..close)
        .filter(|&j| {
            lines.get(j).is_some_and(|l| {
                let t = l.trim();
                t == ret || t.starts_with("if (") && t.ends_with(&format!(") {ret}"))
            }) && breaks_loop(lines, k, j)
        })
        .collect();
    for &j in &inner {
        if let Some(l) = lines.get_mut(j)
            && let Some(head) = l.strip_suffix(ret.as_str())
        {
            *l = format!("{head}break;");
        }
    }
    !inner.is_empty()
}

/// Tells whether the `break` on line `j` leaves the loop opened on line
/// `k`, not a loop or `switch` nested in it.
///
/// # Arguments
///
/// * `lines` - The body lines.
/// * `k` - The loop's opening line.
/// * `j` - The `break`'s line.
fn breaks_loop(lines: &[String], k: usize, j: usize) -> bool {
    let Some(line) = lines.get(j) else {
        return false;
    };
    if is_case(line.trim()) {
        return false;
    }
    let mut ind = indent_of(line);
    for o in (k..j).rev() {
        let Some(l) = lines.get(o).filter(|l| !l.trim().is_empty()) else {
            continue;
        };
        if indent_of(l) >= ind {
            continue;
        }
        if o == k {
            return true;
        }
        ind = indent_of(l);
        let t = l.trim();
        if ["while (", "for (", "do {", "switch (", "default:"]
            .iter()
            .any(|p| t.starts_with(p))
            || is_case(t)
        {
            return false;
        }
    }
    false
}

/// Finds the line that closes the block opened on line `k`: the first
/// later line at or left of the opener's indentation.
///
/// # Arguments
///
/// * `lines` - The body lines.
/// * `k` - The opening line.
/// * `pad` - Its indentation.
pub(super) fn closing(lines: &[String], k: usize, pad: usize) -> Option<usize> {
    (k + 1..lines.len())
        .find(|&j| {
            lines
                .get(j)
                .is_some_and(|l| !l.trim().is_empty() && indent_of(l) <= pad)
        })
        .filter(|&j| {
            lines
                .get(j)
                .is_some_and(|l| indent_of(l) == pad && l.trim().starts_with('}'))
        })
}

/// The step a loop body ends with, for a `for` header.
///
/// It is the body's last line at its own level, when that line assigns
/// `v` and calls nothing, and the body never continues at its own level (a
/// `for` runs the step on the way to the test, which a `continue` in the
/// original skipped).
///
/// # Arguments
///
/// * `body` - The loop body's lines.
/// * `level` - The indentation of the body's own statements.
/// * `v` - The loop variable.
///
/// # Returns
///
/// The step without its semicolon, or `None`.
fn step_of<'b>(body: &'b [String], level: usize, v: &str) -> Option<&'b str> {
    let last = body.last()?;
    let t = last.trim();
    let step = t.strip_suffix(';')?;
    let (lhs, rhs) = step.split_once(' ')?;
    let assigns = matches!(
        rhs.split_once(' ').map(|(op, _)| op),
        Some("=" | "+=" | "-=" | "*=" | "<<=" | ">>=" | "&=" | "|=" | "^=")
    );
    (indent_of(last) == level && lhs == v && assigns && !impure(rhs) && !continues_at_top(body))
        .then_some(step)
}

/// Tells whether `v` is dead from line `from` on, where the text leaves
/// the block at indentation `pad`: written before any read on every path.
///
/// The scan is straight-line and conservative: it follows the text down,
/// out of an `if` arm it ends inside (skipping an `else`), and answers yes
/// at a plain assignment to `v` that does not read it, a `return` at the
/// level it scans that does not name `v`, or the end of the text. Such an
/// assignment inside a nested block skips the rest of that block, which
/// reads the new value. A label, a jump, a `case`, the end of a loop or a
/// switch, a read of `v` anywhere, or [`DEAD_SCAN_MAX`] lines say no.
///
/// # Arguments
///
/// * `lines` - The body lines.
/// * `from` - The first line after the rewritten region.
/// * `pad` - The indentation the region stood at.
/// * `v` - The variable.
fn dead_after(lines: &[String], from: usize, pad: usize, v: &str) -> bool {
    let mut level = pad;
    let mut j = from;
    let end = from.saturating_add(DEAD_SCAN_MAX);
    while j < lines.len() {
        if j >= end {
            return false;
        }
        let Some(l) = lines.get(j) else {
            return false;
        };
        let t = l.trim();
        let ind = indent_of(l);
        j += 1;
        if t.is_empty() {
            continue;
        }
        if is_label(l) || t.contains("goto ") || breaks(t) || continues(t) || is_case(t) {
            return false;
        }
        if ind < level {
            let Some(opener) = (0..j - 1)
                .rev()
                .find(|&o| {
                    lines
                        .get(o)
                        .is_some_and(|m| indent_of(m) == ind && !m.trim().is_empty())
                })
                .and_then(|o| lines.get(o))
            else {
                return false;
            };
            let o = opener.trim();
            let arm = o.starts_with("if (") || o.starts_with("} else if (") || o == "} else {";
            match t {
                "}" if arm => level = ind,
                "} else {" if arm => match closing(lines, j - 1, ind) {
                    Some(c) if lines.get(c).is_some_and(|m| m.trim() == "}") => {
                        level = ind;
                        j = c + 1;
                    }
                    _ => return false,
                },
                _ => return false,
            }
            continue;
        }
        if mentions_ident(t, v) {
            let write =
                plain_assignment(t).is_some_and(|(lhs, rhs)| lhs == v && !mentions_ident(rhs, v));
            if !write || ind == level {
                return write;
            }
            while let Some(m) = lines
                .get(j)
                .filter(|m| m.trim().is_empty() || indent_of(m) >= ind)
            {
                if is_label(m) {
                    return false;
                }
                j += 1;
            }
        }
        if ind == level && is_return(t) {
            return true;
        }
    }
    true
}

/// Tells whether two rendered conditions are the same test: equal as
/// expressions once `a > b` is read as `b < a` and an integer bound as the
/// strict one beside it (`x >= 65` is `x > 64`).
///
/// # Arguments
///
/// * `a` - One condition.
/// * `b` - The other.
fn same_condition(a: &str, b: &str) -> bool {
    let read = |s: &str| {
        let toks = c_tokens(s).ok()?;
        expression(&toks, &|n| named_type(n, 64).is_none(), 64)
            .ok()
            .map(strict)
    };
    matches!((read(a), read(b)), (Some(x), Some(y)) if x == y)
}

/// Writes a comparison as `<` with a strict integer bound where it can:
/// `a > b` as `b < a`, `a >= b` as `b <= a`, and `k <= x` as `k - 1 < x`,
/// `x <= k` as `x < k + 1` for an integer literal `k`.
///
/// # Arguments
///
/// * `e` - The expression.
fn strict(e: Ast) -> Ast {
    let e = match e {
        Ast::Bin(Bin::Gt, l, r) => Ast::Bin(Bin::Lt, r, l),
        Ast::Bin(Bin::Ge, l, r) => Ast::Bin(Bin::Le, r, l),
        other => other,
    };
    match e {
        Ast::Bin(Bin::Le, l, r) => match (*l, *r) {
            (Ast::Int(k, ty), x) if k > 0 => {
                Ast::Bin(Bin::Lt, Box::new(Ast::Int(k - 1, ty)), Box::new(x))
            }
            (x, Ast::Int(k, ty)) if k < u64::MAX => {
                Ast::Bin(Bin::Lt, Box::new(x), Box::new(Ast::Int(k + 1, ty)))
            }
            (l, r) => Ast::Bin(Bin::Le, Box::new(l), Box::new(r)),
        },
        other => other,
    }
}

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests {
    //! The loop rewrites on hand-written text, each beside the case that
    //! must keep its form.

    use std::collections::BTreeSet;

    use super::{decided_loops, guarded_loops, recover_loops};

    /// Runs the rewrites over a body, at a 64-bit word.
    ///
    /// # Arguments
    ///
    /// * `body` - The text, one statement per line.
    ///
    /// # Returns
    ///
    /// The text after the rewrites.
    pub(super) fn run(body: &str) -> String {
        run_at(body, Some(64), &BTreeSet::new())
    }

    /// Runs the rewrites over a body at a word, with the names a reader
    /// outside the function sees.
    ///
    /// # Arguments
    ///
    /// * `body` - The text, one statement per line.
    /// * `word` - The image's word in bits, `None` where it is not known.
    /// * `seen` - The names a reader outside the function sees.
    ///
    /// # Returns
    ///
    /// The text after the rewrites.
    fn run_at(body: &str, word: Option<u8>, seen: &BTreeSet<String>) -> String {
        let mut lines: Vec<String> = body.lines().map(str::to_owned).collect();
        recover_loops(&mut lines, word, seen);
        lines.join("\n") + "\n"
    }

    /// Runs the decided-entry rewrite over a function's text, at a 64-bit
    /// word.
    ///
    /// # Arguments
    ///
    /// * `text` - The text, one statement per line.
    ///
    /// # Returns
    ///
    /// The text after the rewrite.
    fn decide(text: &str) -> String {
        decided_loops(text.to_owned(), 64)
    }

    /// A guard that is the loop's own test makes the `do` a `while`.
    #[test]
    fn a_do_guarded_by_its_own_test_is_a_while() {
        let text = "if (rcx != 0) {\n  do {\n    rax += 1;\n    rcx -= 1;\n  } while (rcx != 0);\n}\nreturn rax;\n";
        assert_eq!(
            run(text),
            "while (rcx != 0) {\n  rax += 1;\n  rcx -= 1;\n}\nreturn rax;\n"
        );
        let bound = "if ((int32_t)rdi >= 65) {\n  do {\n    rdi -= 1;\n  } while ((int32_t)rdi > 64);\n}\nreturn 0;\n";
        assert_eq!(
            run(bound),
            "while ((int32_t)rdi > 64) {\n  rdi -= 1;\n}\nreturn 0;\n"
        );
        let other =
            "if (rdx != 0) {\n  do {\n    rcx -= 1;\n  } while (rcx != 0);\n}\nreturn rcx;\n";
        assert_eq!(run(other), other);
    }

    /// A guard that is the test with the first value put in makes a `for`,
    /// when the variable is dead on the path that skipped the loop.
    #[test]
    fn a_do_guarded_by_its_first_test_is_a_for() {
        let text = "if (*(uint64_t*)(r12 + 0x40) != 0) {\n  rbx = *(uint64_t*)(r12 + 0x40);\n  do {\n    sub_1(rbx);\n    rbx = *(uint64_t*)rbx;\n  } while (rbx != 0);\n}\nrbx = 0;\nreturn 0;\n";
        assert_eq!(
            run(text),
            "for (rbx = *(uint64_t*)(r12 + 0x40); rbx != 0; rbx = *(uint64_t*)rbx) {\n  sub_1(rbx);\n}\nrbx = 0;\nreturn 0;\n"
        );
        let read = "if (*(uint64_t*)(r12 + 0x40) != 0) {\n  rbx = *(uint64_t*)(r12 + 0x40);\n  do {\n    sub_1(rbx);\n    rbx = *(uint64_t*)rbx;\n  } while (rbx != 0);\n}\nreturn rbx;\n";
        assert_eq!(run(read), read);
        let continued = "if (a1 != 0) {\n  rcx = a1;\n  do {\n    if (rax != 0) continue;\n    rcx -= 1;\n  } while (rcx != 0);\n}\nreturn 0;\n";
        assert_eq!(
            run(continued),
            "rcx = a1;\nwhile (rcx != 0) {\n  if (rax != 0) continue;\n  rcx -= 1;\n}\nreturn 0;\n"
        );
    }

    /// The other first values set beside the loop variable stay in front of
    /// the `for`, each dead where the loop was skipped: a write inside a
    /// later block is a write on the paths through it.
    #[test]
    fn the_other_first_values_stay_in_front() {
        let text = "if (a1 != 0) {\n  rsi = a2;\n  rax = a1;\n  do {\n    sub_1(rax, rsi);\n    rax = *(uint64_t*)rax;\n  } while (rax != 0);\n}\nif (a3 != 0) {\n  rax = a3;\n  rsi = 0;\n  sub_2(rax);\n}\nreturn 0;\n";
        assert_eq!(
            run(text),
            "rsi = a2;\nfor (rax = a1; rax != 0; rax = *(uint64_t*)rax) {\n  sub_1(rax, rsi);\n}\nif (a3 != 0) {\n  rax = a3;\n  rsi = 0;\n  sub_2(rax);\n}\nreturn 0;\n"
        );
        let read = text.replace("  rsi = 0;\n", "  sub_3(rsi);\n");
        assert_eq!(run(&read), read);
    }

    /// What an endless loop runs on its one way out moves after it; with a
    /// second `break` out of the loop it stays, while a `break` out of a
    /// nested `switch` does not count.
    #[test]
    fn an_exit_arm_moves_after_its_loop() {
        let text = "while (1) {\n  rax = sub_1(rbx);\n  if (rax == 0) {\n    sub_2(rbx);\n    break;\n  }\n  switch (rax) {\n  case 1: break;\n  }\n}\nreturn 0;\n";
        assert_eq!(
            run(text),
            "while (1) {\n  rax = sub_1(rbx);\n  if (rax == 0) {\n    break;\n  }\n  switch (rax) {\n  case 1: break;\n  }\n}\nsub_2(rbx);\nreturn 0;\n"
        );
        let two = text.replace(
            "  case 1: break;\n",
            "  case 1: break;\n  }\n  if (rax == 2) {\n    break;\n",
        );
        assert_eq!(run(&two), two);
    }

    /// A loop's `return` of what the line after the loop returns is a
    /// `break`; one inside a nested `switch`, or another value, stays.
    #[test]
    fn a_return_the_loop_is_followed_by_is_a_break() {
        let text = "for (i = 0; t[i] != -1; i += 1) {\n  if (a1 == t[i]) {\n    return u[i];\n  }\n  if (i == a2) return u[i];\n  if (s(\"return u[i];\") == i) return u[i];\n  switch (i) {\n  case 3: return u[i];\n  }\n  if (i == 9) {\n    return 0;\n  }\n}\nreturn u[i];\n";
        assert_eq!(
            run(text),
            "for (i = 0; t[i] != -1; i += 1) {\n  if (a1 == t[i]) {\n    break;\n  }\n  if (i == a2) break;\n  if (s(\"return u[i];\") == i) break;\n  switch (i) {\n  case 3: return u[i];\n  }\n  if (i == 9) {\n    return 0;\n  }\n}\nreturn u[i];\n"
        );
        let arm = "for (i = 0; i < a1; i += 1) {\n  switch (t[i]) {\n  case 1: {\n    return 0;\n  }\n  default: {\n    return 0;\n  }\n  }\n}\nreturn 0;\n";
        assert_eq!(run(arm), arm);
    }

    /// A `while` whose variable is set right before it and stepped at the
    /// end of its body is a `for`; one with a label in its body is not.
    #[test]
    fn a_counted_while_is_a_for() {
        let text = "rcx = 0;\nwhile (rcx < a1) {\n  rax += rcx;\n  rcx += 1;\n}\nreturn rax;\n";
        assert_eq!(
            run(text),
            "for (rcx = 0; rcx < a1; rcx += 1) {\n  rax += rcx;\n}\nreturn rax;\n"
        );
        let tail =
            "rcx = 0;\nwhile (rcx != 3) {\n  sub_1(rcx);\n  rcx += 1;\n  rdx += 8;\n}\nreturn 0;\n";
        assert_eq!(
            run(tail),
            "for (rcx = 0; rcx != 3; rcx += 1) {\n  sub_1(rcx);\n  rdx += 8;\n}\nreturn 0;\n"
        );
        let labelled =
            "rcx = 0;\nwhile (rcx < a1) {\n  rax += rcx;\n  L_1:\n  rcx += 1;\n}\nreturn rax;\n";
        assert_eq!(run(labelled), labelled);
        let returning = "rax = rcx = 0;\nwhile (1) {\n  if (rcx >= 7) return 0;\n  if (table[rcx] == a1) {\n    return 0;\n  }\n  sub_1(rcx);\n  rcx = rcx + 1;\n}\n";
        let reads_itself = "rax = rcx = rax + 1;\nwhile (1) {\n  if (rcx >= 7) return rax;\n  if (table[rcx] == a1) {\n    return rax;\n  }\n  sub_1(rcx);\n  rcx = rcx + 1;\n}\n";
        assert_eq!(run(reads_itself), reads_itself);
        let counted_reads_itself = "rax = rcx = rax + 1;\nwhile (rcx < a1) {\n  rbx += rcx;\n  rcx += 1;\n}\nreturn rbx;\n";
        assert_eq!(run(counted_reads_itself), counted_reads_itself);
        assert_eq!(
            run(returning),
            "rax = 0;\nfor (rcx = 0; rcx < 7; rcx += 1) {\n  if (table[rcx] == a1) {\n    break;\n  }\n  sub_1(rcx);\n}\nreturn 0;\n"
        );
        let pos_guard = "if ((int32_t)a1 > 0) {\n  rbx = 0;\n  do {\n    sub_1(rbx);\n    rbx = rbx + 1;\n  } while ((uint32_t)a1 != rbx);\n}\nreturn 0;\n";
        assert_eq!(
            run(pos_guard),
            "for (rbx = 0; (int32_t)rbx < (int32_t)a1; rbx += 1) {\n  sub_1(rbx);\n}\nreturn 0;\n"
        );
        let do_const = "rax = 0;\ndo {\n  sub_1(rax);\n  rdx = rdx + 2;\n  rax = rax + 1;\n} while (rax != 0x100);\n";
        assert_eq!(
            decide(do_const),
            "for (rax = 0; rax != 0x100; rax += 1) {\n  sub_1(rax);\n  rdx = rdx + 2;\n}\n"
        );
    }

    /// A `do` whose first test the values set in front of it decide is a
    /// `for` at any depth: a count, a walk between two constants, or one
    /// base and two offsets.
    #[test]
    fn a_do_the_entry_values_decide_is_a_for() {
        let nested = "if (a1 != 0) {\n  rbx = 4;\n  do {\n    sub_1();\n    rbx -= 1;\n  } while (rbx != 0);\n}\nreturn 0;\n";
        assert_eq!(
            decide(nested),
            "if (a1 != 0) {\n  for (rbx = 4; rbx != 0; rbx -= 1) {\n    sub_1();\n  }\n}\nreturn 0;\n"
        );
        let walk = "r3 = 0x80010f4;\ndo {\n  sub_1(r3);\n  r3 += 8;\n} while (r3 != 0x8001124);\nreturn 0;\n";
        assert_eq!(
            decide(walk),
            "for (r3 = 0x80010f4; r3 != 0x8001124; r3 += 8) {\n  sub_1(r3);\n}\nreturn 0;\n"
        );
        let base = "void f(uint64_t a2)\n{\n  uint64_t var1;\n  var1 = a2;\n  do {\n    sub_1(var1);\n    var1 += 4;\n  } while (var1 != a2 + 120);\n  return;\n}\n";
        assert_eq!(
            decide(base),
            "void f(uint64_t a2)\n{\n  uint64_t var1;\n  for (var1 = a2; var1 != a2 + 120; var1 += 4) {\n    sub_1(var1);\n  }\n  return;\n}\n"
        );
        let registers = "r3 = r4;\ndo {\n  *(uint32_t*)r3 = 0;\n  r3 += 4;\n} while (r4 + 0x100 != r3 /* true on all 64 sampled inputs, not proven */);\n";
        assert_eq!(
            decide(registers),
            "for (r3 = r4; r4 + 0x100 != r3 /* true on all 64 sampled inputs, not proven */; r3 += 4) {\n  *(uint32_t*)r3 = 0;\n}\n"
        );
        let tail = "rax = 0;\ndo {\n  sub_1(rax);\n  rax += 1;\n  rdx += 8;\n} while (rax != 3);\nreturn 0;\n";
        assert_eq!(
            decide(tail),
            "for (rax = 0; rax != 3; rax += 1) {\n  sub_1(rax);\n  rdx += 8;\n}\nreturn 0;\n"
        );
    }

    /// Two frame slots are two addresses: a walk from one to the other is a
    /// `while`, and with two steps no `for`.
    #[test]
    fn a_walk_between_two_frame_slots_is_a_while() {
        let text = "rsi = &local_810;\nrdi = a3 + 0x604;\ndo {\n  *(uint8_t*)rsi = *(uint8_t*)rdi;\n  rsi += 1;\n  rdi += 1;\n} while (rsi != &local_751);\nreturn 0;\n";
        assert_eq!(
            decide(text),
            "rsi = &local_810;\nrdi = a3 + 0x604;\nwhile (rsi != &local_751) {\n  *(uint8_t*)rsi = *(uint8_t*)rdi;\n  rsi += 1;\n  rdi += 1;\n}\nreturn 0;\n"
        );
    }

    /// A first test the entry values do not decide, or decide false, keeps
    /// the `do`.
    #[test]
    fn an_undecided_first_test_keeps_the_do() {
        let kept = [
            "rbx = a1;\ndo {\n  sub_1();\n  rbx -= 1;\n} while (rbx != 0);\nreturn 0;\n",
            "rbx = 0;\ndo {\n  sub_1();\n  rbx += 1;\n} while (rbx != rsi);\nreturn 0;\n",
            "rbx = 5;\ndo {\n  sub_1();\n  rbx += 1;\n} while (rbx != 5);\nreturn 0;\n",
            "rbx = rdi;\nrdi = rsi;\ndo {\n  sub_1(rbx);\n  rbx += 4;\n} while (rbx != rdi + 120);\nreturn 0;\n",
            "rbx = 0x100;\ndo {\n  sub_1();\n  rbx += 1;\n} while ((uint8_t)rbx != 0);\nreturn 0;\n",
            "rbx = 4;\ndo {\n  L_1:\n  sub_1();\n  rbx -= 1;\n} while (rbx != 0);\nreturn 0;\n",
            "rbx = rdi;\ndo {\n  sub_1(rbx);\n  rbx += 4;\n} while (rbx != rdi + 0);\nreturn 0;\n",
            "rbx = 4;\nrbx = rdi;\ndo {\n  sub_1();\n  rbx -= 1;\n} while (rbx != 0);\nreturn 0;\n",
            "rbx = 4;\nsub_2();\ndo {\n  sub_1();\n  rbx -= 1;\n} while (rbx != 0);\nreturn 0;\n",
            "void f(uint8_t *a2)\n{\n  uint64_t var1;\n  var1 = a2;\n  do {\n    var1 += 4;\n  } while (var1 != (uint32_t)a2 + 0x100000000);\n  return;\n}\n",
            "g32_10 = 4;\ndo {\n  sub_1();\n} while (g32_10 != 0);\nreturn 0;\n",
        ];
        for text in kept {
            assert_eq!(decide(text), text);
        }
    }

    /// A step stays where it is when the line after it may read the
    /// variable through memory: a slot whose address a pointer holds.
    #[test]
    fn a_step_read_through_memory_stays_before_the_read() {
        let text = "rbx = &local_10;\nlocal_10 = 0;\nwhile (local_10 != 3) {\n  sub_1(rbx);\n  local_10 += 1;\n  rax = *(uint32_t*)rbx;\n}\nreturn rax;\n";
        assert_eq!(run(text), text);
    }

    /// A frame slot another declared slot shares bytes with, or a sum on a
    /// pointer the text may still count in bytes, decides nothing; a slot
    /// alone does.
    #[test]
    fn an_overlapped_slot_or_a_scaled_pointer_decides_nothing() {
        let alone = "uint64_t local_10;\nlocal_10 = 4;\ndo {\n  sub_1();\n  local_10 -= 1;\n} while (local_10 != 0);\nreturn 0;\n";
        assert_eq!(
            decide(alone),
            "uint64_t local_10;\nfor (local_10 = 4; local_10 != 0; local_10 -= 1) {\n  sub_1();\n}\nreturn 0;\n"
        );
        let overlapped = "uint64_t local_10;\nuint32_t local_c;\nlocal_10 = 0x100000000;\nlocal_c = 0;\ndo {\n  sub_1();\n  local_10 -= 1;\n} while (local_10 != 0);\nreturn 0;\n";
        assert_eq!(decide(overlapped), overlapped);
        let scaled = "void f(int32_t *a2)\n{\n  uint64_t var1;\n  var1 = a2 + 4;\n  do {\n    sub_1(var1);\n    var1 += 4;\n  } while (var1 != (uintptr_t)a2 + 4);\n  return;\n}\n";
        assert_eq!(decide(scaled), scaled);
        let slot_step = "uint32_t local_10;\nuint32_t local_c;\nrsi = &local_10 + 1;\ndo {\n  sub_1(rsi);\n  rsi += 4;\n} while (rsi != &local_c);\nreturn 0;\n";
        assert_eq!(decide(slot_step), slot_step);
    }

    /// A parameter a call's argument ends with is still typed by the
    /// function's header or its signature line: only the lines that
    /// declare give types.
    #[test]
    fn a_parameter_a_call_reads_keeps_its_header_type() {
        let loop_lines = "  uint64_t var1;\n  sub_2(var1 + a2);\n  var1 = a2;\n  do {\n    sub_1(var1);\n    var1 += 4;\n  } while (var1 != a2 + 120);\n  return;\n}\n";
        let counted = "  uint64_t var1;\n  sub_2(var1 + a2);\n  for (var1 = a2; var1 != a2 + 120; var1 += 4) {\n    sub_1(var1);\n  }\n  return;\n}\n";
        for head in [
            "void f(uint64_t a2)\n{\n",
            "// signature: void f(uint64_t a2)\nvoid f()\n{\n",
        ] {
            assert_eq!(
                decide(&format!("{head}{loop_lines}")),
                format!("{head}{counted}")
            );
        }
    }

    /// Runs the guarded-loop proof over a function's text, at a 64-bit
    /// word.
    ///
    /// # Arguments
    ///
    /// * `text` - The text, one statement per line.
    ///
    /// # Returns
    ///
    /// The text after the rewrite.
    fn prove(text: &str) -> String {
        guarded_loops(text.to_owned(), 64, &BTreeSet::new())
    }

    /// A guard that is the loop's test after every first value is put in,
    /// as an expression rather than a spelling, makes a `for`.
    #[test]
    fn a_guard_equal_to_the_test_after_the_first_values_is_a_for() {
        let unsigned = "void f(uint64_t a1)\n{\n  uint64_t var1;\n  if (a1 != 0) {\n    var1 = 0;\n    do {\n      sub_1(var1);\n      var1 += 1;\n    } while (a1 > var1);\n  }\n  return;\n}\n";
        assert_eq!(
            prove(unsigned),
            "void f(uint64_t a1)\n{\n  uint64_t var1;\n  for (var1 = 0; a1 > var1; var1 += 1) {\n    sub_1(var1);\n  }\n  return;\n}\n"
        );
        let turned = "void f(uint64_t a1)
{
  if (a1 != 0) {
    do {
      a1 = sub_1(a1);
    } while (0 != a1);
  }
  return;
}
";
        assert_eq!(
            prove(turned),
            "void f(uint64_t a1)
{
  while (0 != a1) {
    a1 = sub_1(a1);
  }
  return;
}
"
        );
        let two = "void f(uint64_t a1)\n{\n  uint64_t var1;\n  uint64_t var2;\n  if (a1 != 0) {\n    var1 = 0;\n    var2 = a1;\n    do {\n      sub_1(var1);\n      var1 += 1;\n    } while (var1 != var2);\n  }\n  return;\n}\n";
        assert_eq!(
            prove(two),
            "void f(uint64_t a1)\n{\n  uint64_t var1;\n  uint64_t var2;\n  var2 = a1;\n  for (var1 = 0; var1 != var2; var1 += 1) {\n    sub_1(var1);\n  }\n  return;\n}\n"
        );
        let scaled = "void f(uint64_t a1, uint32_t a2)\n{\n  uint64_t var1;\n  uint64_t var2;\n  if (a2 != 0) {\n    var1 = a1;\n    var2 = a1 + (uint64_t)a2 * 16;\n    do {\n      sub_1(var1);\n      var1 += 16;\n    } while (var1 != var2);\n  }\n  return;\n}\n";
        assert_eq!(
            prove(scaled),
            "void f(uint64_t a1, uint32_t a2)\n{\n  uint64_t var1;\n  uint64_t var2;\n  var2 = a1 + (uint64_t)a2 * 16;\n  for (var1 = a1; var1 != var2; var1 += 16) {\n    sub_1(var1);\n  }\n  return;\n}\n"
        );
    }

    /// A first value the path past the loop already holds moves out of the
    /// `if`; the walk from `a` to `b` by one under `a < b` tests `v < b`.
    #[test]
    fn a_held_value_moves_out_and_a_walk_to_its_bound_tests_below_it() {
        let held = "uint64_t f(uint64_t a1)\n{\n  uint64_t var1;\n  uint64_t var2;\n  var1 = 0;\n  if (a1 != 0) {\n    var2 = a1;\n    var1 = 0;\n    do {\n      var1 += 1;\n      var2 = *(uint64_t*)var2;\n    } while (var2 != 0);\n  }\n  return var1;\n}\n";
        assert_eq!(
            prove(held),
            "uint64_t f(uint64_t a1)\n{\n  uint64_t var1;\n  uint64_t var2;\n  var1 = 0;\n  var1 = 0;\n  for (var2 = a1; var2 != 0; var2 = *(uint64_t*)var2) {\n    var1 += 1;\n  }\n  return var1;\n}\n"
        );
        let walk = "void f(uint64_t a1, uint64_t a2)\n{\n  uint64_t var1;\n  if (a1 < a2) {\n    var1 = a1;\n    do {\n      sub_1(var1);\n      var1 += 1;\n    } while (var1 != a2);\n  }\n  return;\n}\n";
        assert_eq!(
            prove(walk),
            "void f(uint64_t a1, uint64_t a2)\n{\n  uint64_t var1;\n  for (var1 = a1; var1 < a2; var1 += 1) {\n    sub_1(var1);\n  }\n  return;\n}\n"
        );
    }

    /// A signed guard against an unsigned test, a multiple that can wrap, a
    /// walk by two and a first value the skipping path holds otherwise keep
    /// the guarded `do`.
    #[test]
    fn an_unproven_guard_keeps_the_guarded_do() {
        let kept = [
            "void f(uint64_t a1)\n{\n  uint32_t var1;\n  if ((int32_t)a1 > 0) {\n    var1 = 0;\n    do {\n      sub_1(var1);\n      var1 += 1;\n    } while (var1 != a1);\n  }\n  return;\n}\n",
            "void f(uint64_t a1, uint64_t a2)\n{\n  uint64_t var1;\n  uint64_t var2;\n  if (a2 != 0) {\n    var1 = a1;\n    var2 = a1 + a2 * 256;\n    do {\n      sub_1(var1);\n      var1 += 256;\n    } while (var1 != var2);\n  }\n  return;\n}\n",
            "void f(uint64_t a1, uint64_t a2)\n{\n  uint64_t var1;\n  if (a1 < a2) {\n    var1 = a1;\n    do {\n      sub_1(var1);\n      var1 += 2;\n    } while (var1 != a2);\n  }\n  return;\n}\n",
            "void f(uint64_t a1)
{
  if ((int32_t)a1 > 0) {
    do {
      sub_1();
    } while ((uint32_t)a1 != 0);
  }
  return;
}
",
            "uint64_t f(uint64_t a1)\n{\n  uint64_t var1;\n  var1 = 0;\n  if (a1 != 0) {\n    var1 = 1;\n    do {\n      sub_1();\n    } while (a1 != 0);\n  }\n  return var1;\n}\n",
            "void f(uint64_t a1, uint64_t a2)
{
  uint32_t *var1;
  if (a1 < a2) {
    var1 = a1;
    do {
      sub_1(var1);
      var1 += 1;
    } while (var1 != a2);
  }
  return;
}
",
            "void f(uint64_t a1)
{
  uint64_t var1;
  if (a1 != 0) {
    var1 = *(uint64_t*)(a1 + 8);
    do {
      var1 = sub_1(var1);
    } while (a1 != 0);
  }
  return;
}
",
        ];
        for text in kept {
            assert_eq!(prove(text), text);
        }
    }

    /// A chain of inits each squaring the one before is refused at the
    /// run's cap, fast, with no tree that doubles at every line.
    #[test]
    fn a_long_chain_of_inits_decides_nothing() {
        let chain: String = (2..=40)
            .map(|n| format!("    var{n} = var{} * var{};\n", n - 1, n - 1))
            .collect();
        let text = format!(
            "void f(uint64_t a1)\n{{\n  if (a1 != 0) {{\n    var1 = a1;\n{chain}    do {{\n      sub_1();\n    }} while (var40 != 0);\n  }}\n  return;\n}}\n"
        );
        assert_eq!(prove(&text), text);
        let widened: String = (2..=15)
            .map(|n| {
                let w = format!("(uint64_t)(uint32_t)(var{} + 1)", n - 1);
                format!("    var{n} = {w} + {w};\n")
            })
            .collect();
        let text = format!(
            "void f(uint64_t a1)\n{{\n  if (a1 != 0) {{\n    var1 = a1;\n{widened}    do {{\n      sub_1();\n    }} while (var15 != 0);\n  }}\n  return;\n}}\n"
        );
        assert_eq!(prove(&text), text);
    }

    /// Returns a function whose guarded loop counts `r` up from 0.
    ///
    /// # Arguments
    ///
    /// * `r` - The counter's name.
    fn counting(r: &str) -> String {
        format!(
            "void f(uint32_t a2)\n{{\n  if (a2 != 0) {{\n    {r} = 0;\n    do {{\n      sub_1();\n      {r} += 1;\n    }} while (a2 != {r});\n  }}\n  return;\n}}\n"
        )
    }

    /// Returns the names a reader outside the function sees, as a set.
    ///
    /// # Arguments
    ///
    /// * `names` - The names.
    fn seen(names: &[&str]) -> BTreeSet<String> {
        names.iter().map(|n| (*n).to_owned()).collect()
    }

    /// A register is a hoist target only where the image's word has it and
    /// it is no stack, frame or link register, and a name a reader outside
    /// the function sees is none whatever its spelling.
    #[test]
    fn only_a_general_register_of_the_word_is_a_hoist_target() {
        let kept = [
            ("rbp", &[][..], 64),
            ("x29", &[], 64),
            ("x30", &[], 64),
            ("r1", &[], 64),
            ("eax", &[], 64),
            ("r8", &["r8"], 64),
            ("r11", &[], 32),
            ("r7", &[], 32),
            ("lr", &[], 32),
            ("x5", &[], 32),
            ("rax", &[], 32),
            ("r1", &["r1"], 32),
        ];
        for (r, outside, word) in kept {
            let text = counting(r);
            assert_eq!(
                guarded_loops(text.clone(), word, &seen(outside)),
                text,
                "{r} at {word}"
            );
        }
        assert_eq!(
            guarded_loops(counting("x12"), 32, &seen(&["r8"])),
            "void f(uint32_t a2)\n{\n  for (x12 = 0; a2 != x12; x12 += 1) {\n    sub_1();\n  }\n  return;\n}\n"
        );
        assert_eq!(
            guarded_loops(counting("r8"), 64, &seen(&["r1"])),
            "void f(uint32_t a2)\n{\n  for (r8 = 0; a2 != r8; r8 += 1) {\n    sub_1();\n  }\n  return;\n}\n"
        );
    }

    /// The syntactic rule reads a register by the word it is given: arm32's
    /// `r4` is a local of a 32-bit image and x64's `rax` none of it.
    #[test]
    fn the_syntactic_rule_reads_registers_by_the_word() {
        let body = |r: &str| {
            format!(
                "if (a2 != 0) {{\n  {r} = 0;\n  do {{\n    sub_1({r});\n    {r} += 1;\n  }} while (a2 != {r});\n}}\nreturn 0;\n"
            )
        };
        assert_eq!(
            run_at(&body("r4"), Some(32), &BTreeSet::new()),
            "for (r4 = 0; a2 != r4; r4 += 1) {\n  sub_1(r4);\n}\nreturn 0;\n"
        );
        assert_eq!(
            run_at(&body("rax"), Some(32), &BTreeSet::new()),
            body("rax")
        );
        assert_eq!(run_at(&body("r4"), None, &BTreeSet::new()), body("r4"));
    }

    /// The register a second result comes back in stays under its guard:
    /// the `return` does not name it, and the caller reads it all the same.
    #[test]
    fn a_second_result_register_is_no_hoist_target() {
        let body = "if (a1 != 0) {\n  edx = 0;\n  do {\n    sub_1();\n    edx += 1;\n  } while (a1 != edx);\n}\nreturn eax;\n";
        assert_eq!(run_at(body, Some(32), &seen(&["edx"])), body);
        assert_eq!(
            run_at(body, Some(32), &BTreeSet::new()),
            "for (edx = 0; a1 != edx; edx += 1) {\n  sub_1();\n}\nreturn eax;\n"
        );
        let text = "void f(uint32_t a1)\n{\n  if (a1 != 0) {\n    edx = 0;\n    do {\n      sub_1();\n      edx += 1;\n    } while (a1 != edx);\n  }\n  return;\n}\n";
        assert_eq!(guarded_loops(text.to_owned(), 32, &seen(&["edx"])), text);
    }

    /// The positive-count `for` moves its counter's first value out of the
    /// guard too, so a name a reader outside sees stays under it there.
    #[test]
    fn a_positive_count_keeps_an_outside_name_under_its_guard() {
        let body = |v: &str| {
            format!(
                "if ((int32_t)a1 > 0) {{\n  {v} = 0;\n  do {{\n    sub_1();\n    {v} += 1;\n  }} while ({v} != (uint32_t)a1);\n}}\nreturn rax;\n"
            )
        };
        assert_eq!(run_at(&body("rdx"), Some(64), &seen(&["rdx"])), body("rdx"));
        assert_eq!(run_at(&body("r8"), Some(64), &seen(&["r8"])), body("r8"));
        assert_eq!(
            run_at(&body("rdx"), Some(64), &BTreeSet::new()),
            "for (rdx = 0; (int32_t)rdx < (int32_t)a1; rdx += 1) {\n  sub_1();\n}\nreturn rax;\n"
        );
    }

    /// An init that divides, or stores to a global, stays under its guard:
    /// moved out it would trap, or a reader outside would see the store.
    #[test]
    fn an_init_that_traps_or_is_seen_stays_under_its_guard() {
        let kept = [
            "void f(uint64_t a1, uint64_t a2)\n{\n  uint64_t var1;\n  uint64_t var2;\n  if (a2 != 0) {\n    var2 = a1 / a2;\n    var1 = 0;\n    do {\n      sub_1(var2);\n      var1 += 1;\n    } while (var1 < a2);\n  }\n  return;\n}\n",
            "void f(uint32_t *a1)\n{\n  if (*(uint32_t*)a1 != 0) {\n    counter = 0;\n    do {\n      sub_1();\n    } while (*(uint32_t*)a1 != 0);\n  }\n  return;\n}\n",
        ];
        for text in kept {
            assert_eq!(prove(text), text);
        }
    }

    /// The syntactic rule moves no init out of the `if` that reads memory
    /// the guard does not make on every path.
    ///
    /// The skipping path would read it too, and a read in the right side of
    /// `&&` is one the guard may skip. An arm32 register is a local of a
    /// 32-bit image and none of a 64-bit one.
    #[test]
    fn an_init_reading_other_memory_stays_under_its_guard() {
        let text = "if (*(uint64_t*)rcx != 0) {\n  rsi = *(uint64_t*)(rdx + 8);\n  rax = *(uint64_t*)rcx;\n  do {\n    sub_1(rax, rsi);\n    rax = *(uint64_t*)rax;\n  } while (rax != 0);\n}\nreturn 0;\n";
        assert_eq!(run(text), text);
        let arm = "if (a2 != 0) {
  r4 = 0;
  do {
    sub_1(r4);
    r4 += 1;
  } while (a2 != r4);
}
return 0;
";
        assert_eq!(run(arm), arm);
        let arm32 = "void f(uint32_t a2)
{
  if (a2 != 0) {
    r4 = 0;
    do {
      sub_1(r4);
      r4 += 1;
    } while (a2 != r4);
  }
  return;
}
";
        assert_eq!(
            guarded_loops(arm32.to_owned(), 32, &BTreeSet::new()),
            "void f(uint32_t a2)
{
  for (r4 = 0; a2 != r4; r4 += 1) {
    sub_1(r4);
  }
  return;
}
"
        );
        let short = "if (rcx != 0 && *(uint64_t*)rcx != 0) {\n  rsi = *(uint64_t*)rcx;\n  rax = rcx;\n  do {\n    sub_1(rax, rsi);\n    rax = *(uint64_t*)(rax + 8);\n  } while (rax != 0 && *(uint64_t*)rax != 0);\n}\nreturn 0;\n";
        assert_eq!(run(short), short);
    }
}
