//! The answer `decompile` gives: a function's text with the lines under
//! its first line that say what of it was checked against the binary, what
//! is known wrong in it and what to read next.
//!
//! The tool, the `borer://decompile` resource and the command line answer
//! with [`answer`]; the index stores the form [`decompile_shown_all`]
//! makes, without the repair search, and the batch counts the lines of
//! [`answer_header`].

use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::sync::Arc;

use super::replay::TextCheck;
use super::{
    Kept, Origins, checked_header, decompile_named, decompile_witnessed, finished, name_fields,
    origin, render_all, replay, skeleton, stack, unless_cut, warn,
};
use crate::analysis::{
    Analysis, NameSource, Overlay, decompiled_kept, name_of, referenced_signatures, render,
};
use crate::program::Program;

/// How much of a function's text an answer shows.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Detail {
    /// The whole text.
    Full,
    /// The control flow and the calls only ([`skeleton`]).
    Skeleton,
}

/// Returns the answer `decompile` gives for one function: its text at the
/// detail asked for, with [`answer_header`]'s lines under its first line.
///
/// The text is rendered under the names the repair search picks, which
/// runs only where the text check flags the function
/// ([`render::answered_flagged`]). When the search ends with the text still
/// differing in a value its run leaves behind (a result, a byte of a
/// buffer, an import called), its note ([`render::Repair::note`]) ends the
/// `// warn:` line; a disagreement only the replay finds gets none. The
/// header is read before the text, so the check memoizes the decompilation
/// with the lifter's witness and the text reads the same cell.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `analysis` - Its analysis.
/// * `overlay` - Names in force.
/// * `entry` - The function's entry.
/// * `detail` - The whole text or its skeleton.
///
/// # Returns
///
/// The answer, or `None` when the function does not decompile
/// ([`decompile_named`]).
///
/// # Examples
///
/// ```
/// use borer_engine::analysis::decompile::{Detail, answer};
/// use borer_engine::analysis::{Analysis, Overlay};
/// use borer_engine::program::{Arch, Program, Section};
///
/// // ASM: cmp ecx, 0x1337abcd ; sete al ; movzx eax, al ; ret
/// let code = vec![0x81, 0xf9, 0xcd, 0xab, 0x37, 0x13, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0xc3];
/// let section = Section::mapped(".text", 0x1000, 0, 13, false, true);
/// let p = Program::raw(code, Arch::X86_64, 0, Some(0x1000), vec![section]);
/// let a = Analysis::compute(&p);
/// let text = answer(&p, &a, &Overlay::default(), 0x1000, Detail::Full).expect("decompiles");
/// let mut lines = text.lines().skip(1);
/// assert!(lines.next().is_some_and(|l| l.starts_with("// checked vs binary")));
/// assert_eq!(
///     lines.next(),
///     Some("// next: borer://solve/0x1000,a1 (compares against 0x1337abcd: solve tries it as a1)")
/// );
/// ```
#[must_use]
pub fn answer(
    program: &Program,
    analysis: &Analysis,
    overlay: &Overlay,
    entry: u64,
    detail: Detail,
) -> Option<String> {
    let (overlay, header) = answered(program, analysis, overlay, entry);
    let text = decompile_named(program, analysis, &overlay, entry)?;
    let text = match detail {
        Detail::Full => text,
        Detail::Skeleton => skeleton(&text),
    };
    Some(with_header(&text, header.as_deref()))
}

/// Returns the answer [`answer`] gives at [`Detail::Full`] and the block
/// each of its lines stands for, its header lines none, in one call so the
/// two cannot come from different answers.
///
/// A line stands for the one block whose lifted code spells it, carried
/// through every text pass ([`Origins`]); a line no rule places stands for
/// none. The text is built traced, apart from the memoized untraced text a
/// plain [`answer`] reads, and is the same text; the one lift it takes keeps
/// the witness the answer's check reads too.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `analysis` - Its analysis.
/// * `overlay` - Names in force.
/// * `entry` - The function's entry.
///
/// # Returns
///
/// The answer and one origin per line of it, or `None` when the function
/// does not decompile.
///
/// # Examples
///
/// ```
/// use borer_engine::analysis::decompile::{Detail, answer, answer_with_origins};
/// use borer_engine::analysis::{Analysis, Overlay};
/// use borer_engine::program::{Arch, Program, Section};
///
/// // ASM: cmp ecx, 0x1337abcd ; sete al ; movzx eax, al ; ret
/// let code = vec![0x81, 0xf9, 0xcd, 0xab, 0x37, 0x13, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0xc3];
/// let section = Section::mapped(".text", 0x1000, 0, 13, false, true);
/// let p = Program::raw(code, Arch::X86_64, 0, Some(0x1000), vec![section]);
/// let a = Analysis::compute(&p);
/// let o = Overlay::default();
/// let (text, lines) = answer_with_origins(&p, &a, &o, 0x1000).expect("decompiles");
/// assert_eq!(Some(&text), answer(&p, &a, &o, 0x1000, Detail::Full).as_ref());
/// assert_eq!(lines.len(), text.lines().count());
/// assert_eq!(lines.line(1), None, "a header line stands for no block");
/// assert!((0..lines.len()).all(|i| lines.line(i).is_none_or(|b| b == 0x1000)));
/// assert!((0..lines.len()).any(|i| lines.line(i) == Some(0x1000)));
/// ```
#[must_use]
pub fn answer_with_origins(
    program: &Program,
    analysis: &Analysis,
    overlay: &Overlay,
    entry: u64,
) -> Option<(String, Arc<Origins>)> {
    let both = Kept::WITNESS.and(Kept::ORIGINS);
    decompiled_kept(
        program,
        analysis,
        overlay,
        overlay.fingerprint(),
        entry,
        both,
    );
    let (overlay, header) = answered(program, analysis, overlay, entry);
    let traced = origin::named(program, analysis, &overlay, entry);
    let text = traced.as_ref().as_ref()?;
    let under = header.as_deref().map_or(0, |h| h.lines().count());
    let lines = origin::under_header(text, under)?;
    Some((with_header(text, header.as_deref()), Arc::new(lines)))
}

/// Returns the names an answer is rendered under, which the repair search
/// picks ([`render::answered_flagged`]), and the lines it puts under its
/// first line ([`answer_header`]).
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `analysis` - Its analysis.
/// * `overlay` - Names in force.
/// * `entry` - The function's entry.
fn answered(
    program: &Program,
    analysis: &Analysis,
    overlay: &Overlay,
    entry: u64,
) -> (Overlay, Option<String>) {
    let (overlay, differs) = render::answered_flagged(program, analysis, overlay, entry);
    let header = answer_header(program, analysis, &overlay, entry, differs.as_deref());
    (overlay, header)
}

/// Returns the lines a `decompile` answer puts under its first line.
///
/// They are what the signature strings the function references say of it
/// ([`signature_notes`]), what of the text was checked against the binary
/// ([`checked_header`]), the note that the analysis ran out of budget when
/// it did ([`render::INCOMPLETE_NOTE`]), the `// warn:` line naming what is
/// known wrong in the text ([`warnings`]), then a `// next:` line per
/// resource the function's facts point at ([`render::next_steps`]). The
/// index stores another form ([`decompile_shown_all`], which lists how it
/// differs).
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `analysis` - Its analysis.
/// * `overlay` - Names in force.
/// * `entry` - The function's entry.
/// * `differs` - The repair search's note ([`render::answered_flagged`]),
///   which it gives only when its run of the text still leaves a value
///   differing ([`render::Repair::note`]).
///
/// # Returns
///
/// The lines without a final newline, or `None` when there are none.
#[must_use]
pub fn answer_header(
    program: &Program,
    analysis: &Analysis,
    overlay: &Overlay,
    entry: u64,
    differs: Option<&str>,
) -> Option<String> {
    let lines: Vec<String> = signature_notes(program, analysis, overlay, entry)
        .into_iter()
        .chain(header_lines(
            program,
            analysis,
            overlay,
            entry,
            HeaderFrom::Answer(differs),
        ))
        .collect();
    (!lines.is_empty()).then(|| lines.join("\n"))
}

/// What the lines under an answer's first line are read from: the two forms
/// a function's header takes.
#[derive(Debug, Clone, Copy)]
enum HeaderFrom<'a> {
    /// A `decompile` answer: the memoized check and text under the names in
    /// force, and the repair search's note ([`answer_header`] takes it).
    Answer(Option<&'a str>),
    /// The index's form: the check and the text the caller holds, both from
    /// one decompilation, without the repair search.
    Held {
        /// The check of the decompilation, `None` when nothing was checked.
        check: Option<&'a TextCheck>,
        /// The text made from that decompilation.
        text: &'a str,
    },
}

/// Returns the lines under a function's first line but the signature notes.
///
/// They are the check line, the note that the analysis ran out of budget,
/// the warning and the next steps, as `from` reads them: for an answer,
/// [`answer_header`]'s lines but the signature notes; for the index, its
/// own ([`decompile_shown_all`]).
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `analysis` - Its analysis.
/// * `overlay` - Names in force.
/// * `entry` - The function's entry.
/// * `from` - What the lines are read from.
///
/// # Returns
///
/// The lines without a final newline, or `None` when there are none.
fn header_lines(
    program: &Program,
    analysis: &Analysis,
    overlay: &Overlay,
    entry: u64,
    from: HeaderFrom<'_>,
) -> Option<String> {
    let next = |step: &String| format!("// next: {step}");
    let (check, warn, steps): (_, _, Vec<String>) = match from {
        HeaderFrom::Answer(differs) => (
            checked_header(program, analysis, overlay, entry),
            decompile_named(program, analysis, overlay, entry)
                .and_then(|text| warnings(program, analysis, overlay, entry, &text, differs)),
            render::next_steps(program, analysis, overlay, entry)
                .iter()
                .map(next)
                .collect(),
        ),
        HeaderFrom::Held { check, text } => (
            check.map(TextCheck::header),
            warnings(program, analysis, overlay, entry, text, None),
            render::next_steps_for(program, analysis, overlay, entry, text)
                .iter()
                .map(next)
                .collect(),
        ),
    };
    let incomplete = analysis
        .incomplete
        .then(|| format!("//{}", render::INCOMPLETE_NOTE.trim_start_matches('#')));
    let lines: Vec<String> = check
        .into_iter()
        .chain(incomplete)
        .chain(warn)
        .chain(steps)
        .collect();
    (!lines.is_empty()).then(|| lines.join("\n"))
}

/// Returns what the signature strings a function references say of it,
/// one line each.
///
/// First where its name and types came from when a signature string gave
/// them: the name by [`NameSource::Signature`] or, unsure, by
/// [`NameSource::Trace`], the types by the signature
/// the function keeps, which a later name (Qt metadata, a funclet's
/// parent) leaves in place. A name or prototype the overlay states is the
/// user's, so the line names only what the string still gives. Then one
/// `// references the signature of:` line per template signature it
/// references ([`referenced_signatures`]), and how many when more were
/// found than listed.
///
/// # Arguments
///
/// * `program` - The loaded image, for the template signatures.
/// * `analysis` - Its analysis.
/// * `overlay` - Names and prototypes in force.
/// * `entry` - The function's entry.
fn signature_notes(
    program: &Program,
    analysis: &Analysis,
    overlay: &Overlay,
    entry: u64,
) -> Vec<String> {
    let Some(f) = analysis.function(entry) else {
        return Vec::new();
    };
    let traced = f.name_source == NameSource::Trace;
    let name =
        (traced || f.name_source == NameSource::Signature) && !overlay.names.contains_key(&entry);
    let types = f.signature.is_some() && !overlay.prototypes.contains_key(&entry);
    let what = match (name, types) {
        (true, true) => Some("name and types"),
        (true, false) => Some("name"),
        (false, true) => Some("types"),
        (false, false) => None,
    };
    let refs = referenced_signatures(program, analysis, entry);
    let source = if name && traced {
        NameSource::Trace
    } else {
        NameSource::Signature
    };
    what.map(|w| format!("// {w}: {}", source.describe()))
        .into_iter()
        .chain(
            refs.lines
                .iter()
                .map(|l| format!("// references the signature of: {l}")),
        )
        .chain(
            refs.showing()
                .map(|s| format!("// signatures referenced: {s}")),
        )
        .collect()
}

/// Returns each function's index form: the text
/// [`decompile_named_all`](super::decompile_named_all) renders, with its
/// check, warning and next lines under its first line, made without the
/// repair search.
///
/// Each worker replays a function once, from the decompilation it just
/// made, and renders the lines from that check and the text made from the
/// same decompilation: no check is rebuilt from the memo, whatever the memo
/// keeps. Neither the check nor the next lines enter the memo, since
/// nothing reads a sweep's back.
///
/// The form differs from the [`answer`] under the same names in these
/// ways, and only these:
///
/// * a function the check flags has no repair note on its `// warn:` line
///   and keeps the text the decompiler wrote, where the answer shows the
///   rendering the repair search picked ([`render::answered_flagged`]);
/// * the notes on the signature strings the function references
///   ([`answer_header`]) are left out, so the lines after them are
///   numbered lower;
/// * its `// next:` lines read the text with its fields named, where the
///   answer's read the laid-out text with them unnamed
///   ([`decompile`](super::decompile)): the layout step can fire on one
///   and not the other, and so can the switch step, since a parameter an
///   assert names is renamed only in the named text, and `switch (a2)`
///   reads `switch (reader)` there, which the step does not take for an
///   argument. A different count of `// next:` lines moves every line
///   after them, so a line number `grep` gives can name another line of
///   the answer.
///
/// The index is built under the empty overlay, so it differs further from
/// an answer under a session's names: see the callers that say so.
///
/// # Arguments
///
/// * `program` - The loaded binary.
/// * `analysis` - Its analysis.
/// * `overlay` - Names and comments to apply.
/// * `entries` - Function entries, in any order.
///
/// # Returns
///
/// One result per entry, in the order of `entries`; `None` where the
/// function does not decompile or the request was cut before the entry was
/// taken, and the stopped line ([`unless_cut`]) for one cut while it ran.
pub fn decompile_shown_all(
    program: &Program,
    analysis: &Analysis,
    overlay: &Overlay,
    entries: &[u64],
) -> Vec<Option<String>> {
    render_all(program, analysis, overlay, entries, decompile_shown_afresh)
}

/// Returns one function's index form ([`decompile_shown_all`]), checked
/// from the decompilation its text is made from.
///
/// With no repair search, a function the check flags gets no note and
/// keeps the text the decompiler wrote ([`render::answered_flagged`]).
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `analysis` - Discovery results the function comes from.
/// * `overlay` - User names and comments.
/// * `entry` - The function's entry address.
///
/// # Returns
///
/// The index form, the stopped line once cut, or `None` when the function
/// does not decompile, naming its fields fails or leaves no text.
fn decompile_shown_afresh(
    program: &Program,
    analysis: &Analysis,
    overlay: &Overlay,
    entry: u64,
) -> Option<String> {
    let d = decompile_witnessed(program, analysis, overlay, entry)?;
    unless_cut(entry, || {
        let check = d.take_witness().and_then(|w| {
            crate::timing::timed(crate::timing::Step::Replay, || {
                replay::check_decompiled(program, analysis, overlay, entry, (&d, &w))
            })
        });
        let text = name_fields(program, analysis, overlay, entry, &d.text)
            .map(|out| finished(&out, program, analysis, overlay, entry, &d.shown))
            .filter(|text| !text.is_empty())?;
        let from = HeaderFrom::Held {
            check: check.as_ref(),
            text: &text,
        };
        let header = header_lines(program, analysis, overlay, entry, from);
        Some(with_header(&text, header.as_deref()))
    })
}

/// Returns a text with the lines of [`answer_header`] put under its first
/// line.
///
/// # Arguments
///
/// * `text` - The answer's text.
/// * `header` - The lines, or `None` to leave the text as it is.
///
/// # Returns
///
/// The text with the lines after its first line, or the text as it is
/// when there are none.
#[must_use]
pub fn with_header(text: &str, header: Option<&str>) -> String {
    let Some(header) = header else {
        return text.to_owned();
    };
    match text.split_once('\n') {
        Some((first, rest)) => format!("{first}\n{header}\n{rest}"),
        None => format!("{text}\n{header}\n"),
    }
}

/// Returns the `// warn:` line a `decompile` answer prints under its check
/// line: what keeps the text from being the C it claims.
///
/// Each item says what it means in a few words: a computed `goto`, a
/// callee of the binary with no prototype, a helper with no definition, a
/// name nothing declares, an operator C refuses on a float, a pointer or
/// an integer, a missing label, an instruction left as asm.
///
/// The decompile answer and the index carry it, like [`checked_header`]. Each
/// warning is a fact of the text, never a guess, so it flags no right
/// text; a text with no line may still be wrong in ways no fact of the
/// text shows. In the answer, never the index, the last item can be the
/// repair search's note: the input a run of the text still leaves a value
/// differing on ([`crate::analysis::render::Repair::note`]).
///
/// The text is read on a decompile's stack ([`stack::roomy`]): its
/// statements nest as deep as the function's, and a caller's thread may
/// have too little room for that.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `analysis` - Discovery results, which say what the function calls.
/// * `overlay` - The names the text was written under.
/// * `entry` - The function's entry.
/// * `text` - Its text as [`decompile_named`] wrote it.
/// * `differs` - The repair search's note, as [`answer_header`] takes it.
///
/// # Returns
///
/// The line without its newline, `None` when nothing is known wrong.
#[must_use]
pub fn warnings(
    program: &Program,
    analysis: &Analysis,
    overlay: &Overlay,
    entry: u64,
    text: &str,
    differs: Option<&str>,
) -> Option<String> {
    let word = if program.is_64 { 64 } else { 32 };
    let in_binary: BTreeSet<String> = analysis
        .function(entry)
        .map(|f| f.callees.as_slice())
        .unwrap_or_default()
        .iter()
        .filter_map(|&c| {
            let g = analysis.function(c)?;
            let target = g.bound.unwrap_or(c);
            (g.thunk.is_none() && target != entry).then(|| name_of(analysis, overlay, target))
        })
        .collect();
    let line = stack::roomy(|| warn::line(text, &in_binary, word));
    match (line, differs) {
        (Some(line), Some(d)) => Some(format!("{line}; {d}")),
        (None, Some(d)) => Some(format!("{} {d}", warn::WARN)),
        (line, None) => line,
    }
}

/// Lines of pseudo-C one `decompile` answer holds unless a limit says
/// otherwise.
pub const DECOMPILE_LINES_DEFAULT: usize = 300;

/// What a `decompile` asked for no lines is told: zero is refused, as
/// every list tool and resource refuses it, and the whole text is a limit
/// past its last line.
pub const LIMIT_ZERO: &str = "limit must be at least 1; a limit past the last line (the paged header gives the count) returns all";

/// Narrows a decompiled function to the lines a caller asked for.
///
/// A function of a few thousand instructions renders to a few thousand lines, and an agent
/// that wants one call site pays for all of them. The filter is spelled the way the rest of
/// borer spells one - plain text, case-insensitive, no pattern language to get wrong.
///
/// A function that fits the page is returned untouched when nothing was asked for, so the
/// usual answer and its determinism are exactly what they were; one longer than
/// [`DECOMPILE_LINES_DEFAULT`] lines is paged unasked, since a 2,500-line function was 98 KB
/// in one answer. Once anything is asked for, or the page cuts, every line is numbered from
/// one, because a filtered line is worth little without the address of the window to ask
/// for next. A cut page's header names that window, `offset=N continues`, and an unfiltered
/// page that starts inside the declarations says the line they end on
/// ([`super::declarations_end`]): on optimized code the first page can be mostly
/// declarations, and the agent paged blind past them.
///
/// A filtered or paged line is shown under the signature and the `if`/`else`/loop/`switch`/
/// `case` headers enclosing it ([`render::scope_headers`]), each once, numbered `^N` so it
/// reads as context and not as a line the filter kept: most lines of a function run only
/// under a condition the line does not carry, and the bare line states it as unconditional.
///
/// A filter that statements carry leaves out the declaration lines it also hits, and the
/// header counts them: one declaration line names every local, so a filter for a `local_N`
/// repeated it in every answer. A filter only declarations carry keeps them.
///
/// # Arguments
///
/// * `text` - The decompiled function.
/// * `filter` - Keep only lines containing this text, case-insensitively.
/// * `offset` - Lines to skip, counted after filtering.
/// * `limit` - Most lines to return; absent is the default page, zero is every line.
///
/// # Returns
///
/// The chosen lines with their enclosing headers, numbered, under a header saying what was
/// shown of what.
#[must_use]
pub fn window(text: &str, filter: Option<&str>, offset: Option<u32>, limit: Option<u32>) -> String {
    let wide = |n: u32| usize::try_from(n).unwrap_or(usize::MAX);
    let take = limit.map_or(DECOMPILE_LINES_DEFAULT, wide);
    let lines: Vec<&str> = text.lines().collect();
    let total = lines.len();
    if filter.is_none() && offset.is_none() && total <= take {
        return text.to_owned();
    }
    let needle = crate::text::Filter::new(filter);
    let mut picked: Vec<usize> = (0..total).filter(|&i| needle.accepts(lines[i])).collect();
    let declared = super::declarations_end(text);
    let mut left_out = String::new();
    if let (Some(_), Some(end)) = (needle.needle(), declared) {
        let declaration = |i: usize| i < end && !lines[i].starts_with("//");
        let kept: Vec<usize> = picked
            .iter()
            .copied()
            .filter(|&i| !declaration(i))
            .collect();
        if !kept.is_empty() && kept.len() < picked.len() {
            left_out = format!(
                " ({} more in the declarations, offset=0 limit={end} without filter reads them)",
                picked.len() - kept.len()
            );
            picked = kept;
        }
    }
    let from = wide(offset.unwrap_or(0));
    let shown: Vec<usize> = picked.iter().skip(from).take(take).copied().collect();
    let context = render::scope_headers(&lines, &shown);
    let next = from + shown.len();
    let more = if next < picked.len() {
        format!("; offset={next} continues")
    } else {
        String::new()
    };
    let mut out = match needle.needle() {
        Some(n) => format!(
            "// {} of {total} lines carry {n:?}{left_out}, showing {} from {from}{more}",
            picked.len(),
            shown.len()
        ),
        None => {
            let declared = declared
                .filter(|&end| from < end)
                .map_or(String::new(), |end| {
                    format!("; declarations end at line {end}")
                });
            format!(
                "// showing {} of {total} lines from {from}{declared}{more}",
                shown.len()
            )
        }
    };
    if !context.is_empty() {
        out.push_str(render::SCOPE_NOTE);
    }
    out.push('\n');
    let mut rows = shown;
    rows.extend(&context);
    rows.sort_unstable();
    for i in rows {
        let number = if context.contains(&i) {
            format!("^{}", i + 1)
        } else {
            (i + 1).to_string()
        };
        let _ = writeln!(out, "{number:>5}  {}", lines[i]);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::{HeaderFrom, header_lines};
    use crate::analysis::decompile::decompile_named;
    use crate::analysis::decompile::replay::TextCheck;
    use crate::analysis::decompile::replay::tests::{disagreeing, graded};
    use crate::analysis::{Analysis, Overlay};
    use crate::program::{Arch, Program, Section};

    /// The index's lines carry the check they are handed: a check that
    /// disagrees at a block gives a check line saying so, and with no
    /// repair search no `differs on` note.
    ///
    /// # Panics
    ///
    /// When the function does not decompile, or the lines miss the
    /// disagreement or carry a note.
    #[test]
    fn the_index_lines_carry_a_disagreeing_check_without_a_note() {
        let code = vec![
            0x81, 0xf9, 0xcd, 0xab, 0x37, 0x13, // ASM: cmp ecx, 0x1337abcd
            0x0f, 0x94, 0xc0, // ASM: sete al
            0x0f, 0xb6, 0xc0, // ASM: movzx eax, al
            0xc3, // ASM: ret
        ];
        let text = Section::mapped(".text", 0x1000, 0, 13, false, true);
        let p = Program::raw(code, Arch::X86_64, 0, Some(0x1000), vec![text]);
        let (a, o) = (Analysis::compute(&p), Overlay::default());
        let check = TextCheck::new(disagreeing(graded(0, 1, &[]), &[0x1000]));
        let body = decompile_named(&p, &a, &o, 0x1000).expect("decompiles");
        let from = HeaderFrom::Held {
            check: Some(&check),
            text: &body,
        };
        let lines = header_lines(&p, &a, &o, 0x1000, from).expect("header lines");
        let first = lines.lines().next().unwrap_or_default();
        assert!(first.contains("disagree at 0x1000"), "{lines}");
        assert!(!lines.contains("differs on"), "{lines}");
    }
}
