//! What the file's own tables answer, over MCP and at the CLI, before
//! anything analyzes the binary's code: the import and export tables,
//! bytes and typed values, read without waiting for the analysis.

#![expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]

use crate::contract::{put, run_env, tiny_pe};
use crate::reload::Client;
use crate::resources::read;
use crate::without_evidence;

/// The fixture's symbol page before the analysis: its one import, and the
/// line saying no analysis checked what references the slot.
const UNCHECKED: &str = "# showing 1 of 1 symbols\n# no import is marked unreferenced: not yet analyzed; a tool that reads code analyzes the binary first\n# kind addr name\n# module: KERNEL32.dll\nimport 0x140001160 Sleep\n";

/// What `borer://session` says of a loaded binary whose analysis has not
/// run.
const NOT_ANALYZED: &str = ", not analyzed yet;";

/// `symbols`, `hexdump`, `read` and `borer://addr` answer from the file
/// alone.
///
/// Over MCP the session still says the binary is not analyzed after them;
/// a symbol page says that what references an import is not known yet,
/// and `addr` that the function holding an address is, over MCP until the
/// analysis is built and at the CLI with the command that names it, which
/// does.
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
    let (ok_fn, named) = run_env(
        None,
        &[],
        &["function", &file.to_string_lossy(), "rva:0x1000"],
    );
    std::fs::remove_file(&file).ok();
    let place = "va:       0x140001000\nrva:      0x1000\noffset:   0x200\nsection:  .text\n";
    let unknown = format!(
        "{place}function: - (not yet analyzed; a tool that reads code analyzes the binary first)\n"
    );
    assert_eq!(without_evidence(&before), unknown);
    assert_eq!(
        without_evidence(&after),
        format!("{place}function: sub_140001000 (entry 0x140001000)\n")
    );
    assert!(ok, "{addr_cli}");
    assert_eq!(
        addr_cli,
        format!(
            "{place}function: - (not analyzed by this command; `borer function <binary> rva:0x1000` names it)\n"
        )
    );
    assert!(ok_fn, "{named}");
    assert_eq!(named.lines().next(), Some("name:    sub_140001000"));
    assert!(dump.contains("c3 cc cc cc"), "{dump}");
    assert!(value.contains("\n0x140001000 "), "{value}");
    assert!(session.contains(NOT_ANALYZED), "{session}");
}

/// A [`tiny_pe`] importing `KERNEL32.dll!Sleep`, its slot at
/// 0x140001160 and nothing referencing it.
///
/// The import directory, its lookup and address tables and the names sit
/// in `.text` past the `ret`, at RVA 0x1100 (file offset 0x300).
fn tiny_pe_importing() -> Vec<u8> {
    /// The import directory's entry in the optional header's data
    /// directories.
    const IMPORT_DIR: usize = 0x80 + 24 + 120;
    let mut b = tiny_pe();
    b[0x300..0x3c0].fill(0);
    put(&mut b, IMPORT_DIR, &0x1100u32.to_le_bytes());
    put(&mut b, IMPORT_DIR + 4, &40u32.to_le_bytes());
    put(&mut b, 0x300, &0x1140u32.to_le_bytes());
    put(&mut b, 0x30c, &0x11a0u32.to_le_bytes());
    put(&mut b, 0x310, &0x1160u32.to_le_bytes());
    put(&mut b, 0x340, &0x1190u64.to_le_bytes());
    put(&mut b, 0x360, &0x1190u64.to_le_bytes());
    put(&mut b, 0x392, b"Sleep\0");
    put(&mut b, 0x3a0, b"KERNEL32.dll\0");
    b
}

/// The import table lists at once, over MCP and at the CLI, and says that
/// what references an import is not known yet; once the analysis is held,
/// the import nothing references is marked so.
#[test]
fn an_import_table_lists_before_the_analysis() {
    let file = std::env::temp_dir().join(format!("borer_imports_{}.exe", std::process::id()));
    std::fs::write(&file, tiny_pe_importing()).expect("the fixture is writable");
    let shown = file.to_string_lossy().into_owned();
    let mut client = Client::start(&shown);
    let listed = client.text("symbols", "{}");
    let session = read(&mut client, "borer://session").expect("answers");
    client.text("functions", r#"{"count_only":true}"#);
    let held = client.text("symbols", "{}");
    client.finish();
    let (ok, at_cli) = run_env(None, &[], &["symbols", &shown]);
    let (ok_refs, refs) = run_env(None, &[], &["xrefs", &shown, "Sleep"]);
    std::fs::remove_file(&file).ok();
    assert_eq!(without_evidence(&listed), UNCHECKED);
    assert!(session.contains(NOT_ANALYZED), "{session}");
    assert_eq!(
        without_evidence(&held),
        "# showing 1 of 1 symbols\n# kind addr name\n# module: KERNEL32.dll\nimport 0x140001160 Sleep  unreferenced\n"
    );
    assert!(ok, "{at_cli}");
    assert_eq!(
        at_cli,
        "# showing 1 of 1 symbols\n# no import is marked unreferenced: not analyzed by this command; `borer xrefs <binary> <import>` lists what references one\n# kind addr name\n# module: KERNEL32.dll\nimport 0x140001160 Sleep\n"
    );
    assert!(ok_refs, "{refs}");
    assert_eq!(
        refs,
        "# 0 xrefs to 0x140001160 in 0 groups, showing 0 of 0 from 0\n# function: site kind, ...\n"
    );
}

/// The fixture's symbol page with its machine field set to RISC-V, which
/// the loader takes for an architecture it does not know.
const NEVER: &str = "# showing 1 of 1 symbols\n# no import is marked unreferenced: PE file, arch 'unknown': borer decodes only x86, x86-64, arm64, 32-bit arm and risc-v code, so no code analysis applies; triage, entropy and strings read any file\n# kind addr name\n# module: KERNEL32.dll\nimport 0x140001160 Sleep\n";

/// An import table of an architecture borer never analyzes marks nothing
/// unreferenced.
///
/// It says why, with or without a project whose class fields make the CLI
/// hold an empty analysis for the file.
#[test]
fn an_import_table_borer_never_analyzes_marks_nothing_unreferenced() {
    let dir = std::env::temp_dir().join(format!("borer-never-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a directory of the test's own");
    let (file, project) = (dir.join("rv32.exe"), dir.join("rv32.json"));
    let mut bytes = tiny_pe_importing();
    put(&mut bytes, 0x84, &0x5032u16.to_le_bytes());
    std::fs::write(&file, bytes).expect("the fixture is writable");
    let shown = file.to_string_lossy().into_owned();
    let fields = serde_json::json!({
        "program": shown, "names": {}, "comments": {},
        "fields": {"Cls": {"0x8": "m_x"}}
    });
    std::fs::write(&project, fields.to_string()).expect("the project is writable");
    let (ok, plain) = run_env(None, &[], &["symbols", &shown]);
    let with = ["symbols", &shown, "--project", &project.to_string_lossy()];
    let (ok_with, projected) = run_env(None, &[], &with);
    std::fs::remove_dir_all(&dir).ok();
    assert!(ok, "{plain}");
    assert_eq!(plain, NEVER);
    assert!(ok_with, "{projected}");
    assert!(projected.contains(NEVER), "{projected}");
    assert!(!projected.contains("unreferenced\n"), "{projected}");
}
