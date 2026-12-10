"""Tests of scripts/gate.py: the golden step's cache key and how a golden
pass that skipped binaries is reported and remembered."""

from __future__ import annotations

import contextlib
import dataclasses
import io
import os
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import gate  # noqa: E402


class Fixture(unittest.TestCase):
    """A temporary directory per test."""

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory(prefix="gate-test-")
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)

    def golden_step(self, corpus: Path) -> gate.Step:
        """The gate's golden step as planned with `BORER_GOLDEN_CORPUS` at
        `corpus`, reading only golden.py from the checkout so a key is quick."""
        with (
            mock.patch.dict(os.environ, {"BORER_GOLDEN_CORPUS": str(corpus)}),
            contextlib.redirect_stdout(io.StringIO()),
        ):
            _, rest = gate.plan(False, False, str(self.tmp / "target"), True)
        step = next(s for s in rest if s.name == "golden")
        return dataclasses.replace(step, inputs=("scripts/run/golden.py",))


class GoldenKey(Fixture):
    """The golden step's key covers the corpus folder and each file's bytes."""

    def test_the_key_holds_while_nothing_changes(self) -> None:
        step = self.golden_step(self.tmp)
        (self.tmp / "notepad.exe").write_bytes(b"notepad")
        self.assertEqual(gate.Inputs().key(step), gate.Inputs().key(step))

    def test_a_corpus_file_that_appears_changes_the_key(self) -> None:
        step = self.golden_step(self.tmp)
        before = gate.Inputs().key(step)
        (self.tmp / "sqlite3.x64.dll").write_bytes(b"sqlite3")
        self.assertNotEqual(gate.Inputs().key(step), before)

    def test_new_bytes_of_the_same_size_and_time_change_the_key(self) -> None:
        pdb = self.tmp / "notepad.pdb"
        pdb.write_bytes(b"pdb one")
        st = pdb.stat()
        step = self.golden_step(self.tmp)
        before = gate.Inputs().key(step)
        pdb.write_bytes(b"pdb two")
        os.utime(pdb, ns=(st.st_atime_ns, st.st_mtime_ns))
        self.assertEqual((pdb.stat().st_size, pdb.stat().st_mtime_ns), (7, st.st_mtime_ns))
        self.assertNotEqual(gate.Inputs().key(step), before)

    def test_another_corpus_folder_changes_the_key(self) -> None:
        one, two = self.tmp / "one", self.tmp / "two"
        for folder in (one, two):
            folder.mkdir()
            (folder / "notepad.exe").write_bytes(b"notepad")
        self.assertNotEqual(
            gate.Inputs().key(self.golden_step(one)), gate.Inputs().key(self.golden_step(two))
        )


class GoldenOutcome(Fixture):
    """A golden run that skipped a binary is not cached and is named last."""

    def run_golden(self, last: str, code: int) -> tuple[str, gate.Cache, gate.Runner, str]:
        """Schedules the golden step with a command that prints `last` and
        exits `code`; returns the failed step, the cache, the runner and the key."""
        step = dataclasses.replace(
            self.golden_step(self.tmp / "corpus"),
            cmd=[sys.executable, "-c", f"print({last!r}); raise SystemExit({code})"],
        )
        runner = gate.Runner(self.tmp / "logs", strict=False)
        cache = gate.Cache(str(self.tmp / "cache.json"), True)
        inputs = gate.Inputs()
        with contextlib.redirect_stdout(io.StringIO()):
            failed = gate.schedule([step], runner, cache, inputs, False)
        return failed, cache, runner, inputs.key(step) or ""

    def test_an_all_skip_pass_is_not_cached_and_is_named(self) -> None:
        line = "compared 0 of 3 binaries (no corpus at C:/bench/corpus)"
        failed, cache, runner, _ = self.run_golden(line, 3)
        self.assertEqual((failed, cache.passed), ("", {}))
        self.assertEqual(
            gate.passed_line(1140, runner.notes),
            "GATE OK (1140s); golden compared 0 of 3 binaries (no corpus at C:/bench/corpus)",
        )

    def test_a_partly_skipped_pass_is_not_cached_and_is_named(self) -> None:
        line = "compared 1 of 3 binaries (skipped msvcrt32, sqlite3)"
        failed, cache, runner, _ = self.run_golden(line, 3)
        self.assertEqual((failed, cache.passed), ("", {}))
        self.assertEqual(
            gate.passed_line(1140, runner.notes),
            "GATE OK (1140s); golden compared 1 of 3 binaries (skipped msvcrt32, sqlite3)",
        )

    def test_a_full_pass_is_cached_and_the_line_is_plain(self) -> None:
        failed, cache, runner, key = self.run_golden("compared 3 of 3 binaries", 0)
        self.assertEqual((failed, cache.passed), ("", {"golden": key}))
        self.assertEqual(gate.passed_line(1140, runner.notes), "GATE OK (1140s)")

    def test_status_3_without_the_tally_line_fails(self) -> None:
        failed, cache, runner, _ = self.run_golden("Fatal Python error: Aborted", 3)
        self.assertEqual((failed, cache.passed, runner.notes), ("golden", {}, {}))

    def test_a_difference_fails_and_is_not_cached(self) -> None:
        failed, cache, runner, _ = self.run_golden("compared 3 of 3 binaries", 1)
        self.assertEqual((failed, cache.passed, runner.notes), ("golden", {}, {}))


if __name__ == "__main__":
    unittest.main()
