//! What the file's own tables answer, over MCP and at the CLI, before
//! anything analyses the binary's code: the import and export tables,
//! bytes and typed values, read without waiting for the analysis.

#![expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]

use crate::contract::{run_env, tiny_pe};
use crate::reload::Client;
use crate::resources::read;
use crate::without_evidence;

/// The line a symbol page with an import says when no analysis checked
/// what references the import slots.
const UNCHECKED: &str = "# references not yet analysed: no import is marked unreferenced\n";

/// What `borer://session` says of a loaded binary whose analysis has not
/// run.
const NOT_ANALYZED: &str = ", not analyzed yet;";

/// `symbols`, `hexdump`, `read` and `borer://addr` answer from the file
/// alone.
///
/// Over MCP the session still says the binary is not analyzed after them;
/// a symbol page says that what references an import is not known yet,
/// and `addr` that the function holding an address is, at the CLI as over
/// MCP, then names the function once the analysis is built.
#[test]
fn the_file_s_tables_answer_before_the_analysis() {
    let file = std::env::temp_dir().join(format!("borer_tables_{}.exe", std::process::id()));
    std::fs::write(&file, tiny_pe()).expect("the fixture is writable");
    let mut client = Client::start(&file.to_string_lossy());
    let dump = client.text("hexdump", r#"{"address":"0x140001000","length":4}"#);
    let value = client.text("read", r#"{"address":"0x140001000","kind":"u8"}"#);
    let before = read(&mut client, "borer://addr/rva:0x1000").expect("answers");
    let session = read(&mut client, "borer://session").expect("answers");
    client.text("functions", r#"{"count_only":true}"#);
    let after = read(&mut client, "borer://addr/rva:0x1000").expect("answers");
    client.finish();
    let (ok, addr_cli) = run_env(None, &[], &["addr", &file.to_string_lossy(), "rva:0x1000"]);
    std::fs::remove_file(&file).ok();
    let place = "va:       0x140001000\nrva:      0x1000\noffset:   0x200\nsection:  .text\n";
    let unknown = format!("{place}function: - (functions not yet analysed)\n");
    assert_eq!(without_evidence(&before), unknown);
    assert_eq!(
        without_evidence(&after),
        format!("{place}function: sub_140001000 (entry 0x140001000)\n")
    );
    assert!(ok, "{addr_cli}");
    assert_eq!(addr_cli, unknown);
    assert!(dump.contains("c3 cc cc cc"), "{dump}");
    assert!(value.contains("\n0x140001000 "), "{value}");
    assert!(session.contains(NOT_ANALYZED), "{session}");

    let exe = env!("CARGO_BIN_EXE_borer");
    let mut client = Client::start(exe);
    let listed = client.text("symbols", r#"{"filter":"kernel32","limit":2}"#);
    let session = read(&mut client, "borer://session").expect("answers");
    client.finish();
    assert!(listed.contains(UNCHECKED), "{listed}");
    assert!(session.contains(NOT_ANALYZED), "{session}");
    let (ok, at_cli) = run_env(None, &[], &["symbols", exe, "kernel32", "0", "2"]);
    assert!(ok, "{at_cli}");
    assert!(at_cli.contains(UNCHECKED), "{at_cli}");
}
