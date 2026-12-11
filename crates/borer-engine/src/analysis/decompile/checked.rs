//! Checked answers: each function's text replayed against the machine,
//! kept in [`Analysis::derived`], and the check line a `decompile` answer
//! prints from it.

use super::replay;
use crate::analysis::{Analysis, Overlay};
use crate::program::Program;

/// What the check of a function's answer found ([`replay::TextCheck`]),
/// once per overlay, through [`Analysis::derived`] beside the text.
///
/// The statements the lifter emitted for the function under `overlay` are
/// replayed against the emulator from fixed states within a fixed block
/// budget, so the result is a function of the binary, the names and the
/// entry alone. It is an item result, let go with the names it was read
/// under, like the text.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `analysis` - Discovery results, holding the memo.
/// * `overlay` - Names in force.
/// * `entry` - The function's entry.
///
/// # Returns
///
/// The check, `None` inside when the function does not decompile or the
/// image has no emulator.
pub fn text_check(
    program: &Program,
    analysis: &Analysis,
    overlay: &Overlay,
    entry: u64,
) -> std::sync::Arc<Option<replay::TextCheck>> {
    analysis.derived.get_or_build_item(
        "text_check",
        overlay.fingerprint(),
        entry,
        || {
            crate::timing::timed(crate::timing::Step::Replay, || {
                replay::check_answer(program, analysis, overlay, entry)
            })
        },
        |c| c.as_ref().map_or(0, replay::TextCheck::bytes),
    )
}

/// The header line a `decompile` answer prints under its first line: what
/// of the text was checked against the binary ([`text_check`]).
///
/// Only the tools' rendering carries it; the text every other reader
/// parses ([`decompile_named`](super::decompile_named),
/// [`decompile_plain`](super::decompile_plain) and the memo) does not.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `analysis` - Discovery results, holding the memo.
/// * `overlay` - Names in force.
/// * `entry` - The function's entry.
///
/// # Returns
///
/// The line, without its newline; `None` when nothing could be checked.
pub fn checked_header(
    program: &Program,
    analysis: &Analysis,
    overlay: &Overlay,
    entry: u64,
) -> Option<String> {
    text_check(program, analysis, overlay, entry)
        .as_ref()
        .as_ref()
        .map(replay::TextCheck::header)
}
