"""Tests of scripts/run/golden.py `check` over a temporary corpus, with the
borer runs stubbed out."""

from __future__ import annotations

import contextlib
import io
import os
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from run import golden  # noqa: E402

FILES = {
    "notepad.exe": b"notepad bytes",
    "notepad.pdb": b"notepad pdb bytes",
    "msvcrt32.dll": b"msvcrt32 bytes",
    "sqlite3.x64.dll": b"sqlite3 bytes",
}
"""The fake corpus: each file golden.py reads, with bytes of its own."""

TEXTS = {
    "notepad": [(0x1000, "main", "int main() {}")],
    "msvcrt32": [(0x2000, "strlen", "int strlen() {}")],
    "sqlite3": [(0x3000, "open", "int open() {}")],
}
"""The records the stubbed `index` returns per tag."""


class Check(unittest.TestCase):
    """`golden.py check`: its exit status and its last line."""

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory(prefix="golden-test-")
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        self.corpus = self.tmp / "corpus"
        self.corpus.mkdir()
        for name, data in FILES.items():
            (self.corpus / name).write_bytes(data)
        self.baseline = self.tmp / "golden.tsv"
        rows = {}
        for tag, name, pdb in golden.CORPUS:
            funcs = {e: golden.text_hash(t) for e, _, t in TEXTS[tag]}
            pdb_hash = golden.sha256(self.corpus / pdb) if pdb else None
            rows[tag] = golden.Row(golden.sha256(self.corpus / name), pdb_hash, funcs)
        golden.write_baseline(self.baseline, rows)
        self.texts = {tag: list(records) for tag, records in TEXTS.items()}

    def run_check(self, corpus: Path, *args: str) -> tuple[int, str]:
        """Runs `check` over `corpus` with `args` and returns its exit status
        and last line."""
        out = io.StringIO()
        with (
            mock.patch.dict(os.environ, {"BORER_GOLDEN_CORPUS": str(corpus)}),
            mock.patch.object(golden, "index", lambda _exe, t: self.texts[t.tag]),
            mock.patch.object(golden, "unapplied", lambda _exe, _t: None),
            contextlib.redirect_stdout(out),
        ):
            code = golden.check("borer", ["--baseline", str(self.baseline), "--quiet", *args])
        return code, out.getvalue().splitlines()[-1]

    def test_the_skip_status_is_three(self) -> None:
        self.assertEqual(golden.SKIPPED, 3)

    def test_every_binary_identical_exits_0(self) -> None:
        self.assertEqual(self.run_check(self.corpus), (0, "compared 3 of 3 binaries"))

    def test_a_changed_function_exits_1(self) -> None:
        self.texts["sqlite3"] = [(0x3000, "open", "int open() { return 1; }")]
        self.assertEqual(self.run_check(self.corpus), (1, "compared 3 of 3 binaries"))

    def test_no_corpus_exits_skipped_and_names_the_folder(self) -> None:
        gone = self.tmp / "nowhere"
        self.assertEqual(
            self.run_check(gone), (3, f"compared 0 of 3 binaries (no corpus at {gone})")
        )

    def test_a_missing_and_a_replaced_binary_exit_skipped_and_are_named(self) -> None:
        (self.corpus / "msvcrt32.dll").unlink()
        (self.corpus / "sqlite3.x64.dll").write_bytes(b"another sqlite3")
        self.assertEqual(
            self.run_check(self.corpus), (3, "compared 1 of 3 binaries (skipped msvcrt32, sqlite3)")
        )

    def test_a_difference_beside_a_skip_exits_1(self) -> None:
        (self.corpus / "msvcrt32.dll").unlink()
        self.texts["notepad"] = []
        self.assertEqual(
            self.run_check(self.corpus), (1, "compared 2 of 3 binaries (skipped msvcrt32)")
        )

    def test_a_missing_pdb_beside_the_recorded_binary_exits_1_and_is_named(self) -> None:
        (self.corpus / "notepad.pdb").unlink()
        self.assertEqual(
            self.run_check(self.corpus), (1, "compared 2 of 3 binaries (failed notepad)")
        )

    def test_another_pdb_beside_the_recorded_binary_exits_1_and_is_named(self) -> None:
        (self.corpus / "notepad.pdb").write_bytes(b"another pdb")
        self.assertEqual(
            self.run_check(self.corpus), (1, "compared 2 of 3 binaries (failed notepad)")
        )

    def test_a_skip_and_a_pdb_failure_are_both_named(self) -> None:
        (self.corpus / "notepad.pdb").unlink()
        (self.corpus / "msvcrt32.dll").unlink()
        self.assertEqual(
            self.run_check(self.corpus),
            (1, "compared 1 of 3 binaries (skipped msvcrt32; failed notepad)"),
        )

    def test_a_missing_baseline_file_exits_1_and_names_it(self) -> None:
        self.baseline.unlink()
        self.assertEqual(
            self.run_check(self.corpus),
            (1, f"[FAIL] no baseline at {self.baseline}; `golden.py record` writes one"),
        )

    def test_a_baseline_without_a_binary_skips_it(self) -> None:
        rows = golden.read_baseline(self.baseline)
        del rows["msvcrt32"]
        golden.write_baseline(self.baseline, rows)
        self.assertEqual(
            self.run_check(self.corpus), (3, "compared 2 of 3 binaries (skipped msvcrt32)")
        )

    def test_an_unknown_only_tag_is_refused_with_the_known_tags(self) -> None:
        args = ["--baseline", str(self.baseline), "--only", "notpad,sqlite3"]
        with self.assertRaises(SystemExit) as refused:
            golden.check("borer", args)
        self.assertEqual(
            refused.exception.code,
            "--only notpad: no corpus binary has that tag; the tags are notepad, msvcrt32, sqlite3",
        )

    def test_a_known_only_tag_checks_that_binary(self) -> None:
        self.assertEqual(
            self.run_check(self.corpus, "--only", "sqlite3"), (0, "compared 1 of 1 binaries")
        )

    def test_the_corpus_files_are_every_binary_and_pdb(self) -> None:
        with mock.patch.dict(os.environ, {"BORER_GOLDEN_CORPUS": str(self.corpus)}):
            files = golden.corpus_files()
        self.assertEqual(
            files,
            [
                self.corpus / "notepad.exe",
                self.corpus / "notepad.pdb",
                self.corpus / "msvcrt32.dll",
                self.corpus / "sqlite3.x64.dll",
            ],
        )


if __name__ == "__main__":
    unittest.main()
