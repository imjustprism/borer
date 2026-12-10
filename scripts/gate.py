#!/usr/bin/env python3
"""The gate: every check that must pass before a commit, in one command.

    python scripts/gate.py             format, then verify everything
    python scripts/gate.py --check     verify only (what CI runs; formatting must already be clean,
                                       a missing tool fails instead of skipping, nothing is cached)
    python scripts/gate.py --fast      skip the slow tail (smoke, deny, doc, dogfood, app, bench)
    python scripts/gate.py --no-cache  rerun every step, passed before or not
    python scripts/gate.py --part P    run only the steps of one part (`PARTS`): CI runs each
                                       part in a job of its own, side by side

Helpers are grouped under this directory. `check` fails when a generated
table, the commit messages, or a comment drifts. `run` drives a built server.
`dev` installs the server a local client launches. `harness` is the shared
root path and MCP client. `tests` holds the scripts' own unit tests. This file is the only command CI runs.

The run is ordered for the fastest answer. The unpushed commits' messages
(scripts/check/commits.py) and cargo fmt go first, alone, since fmt rewrites
what the rest reads. Every other step then starts as soon as the steps it
needs have passed, side by side with the rest: the checks that take
seconds (typos, the comment check, ruff check and format, the scripts' unit
tests (scripts/tests), the type library
(scripts/check/typelib.py --check), the size budgets (scripts/check/sizes.py),
the modules that may name a decoder crate or a seeded map (scripts/check/paths.py),
the duplicate scan (scripts/check/dupes.py) and cargo deny (offline subset)); cargo clippy -D
warnings and then cargo doc with warnings as errors (private items
included); cargo check of the fuzz targets, a workspace of their own that
clippy never builds; the debug build, cargo test and the doctests; the corpus and
sweep builds, then the dogfood sweeps over real binaries, the GPUI desktop
app check (`scripts/run/app.py`), and, after every heavy step, the decompile
time bars (`timings` in tests/bench.rs); and, once the builds they drive are
done, the readability benchmark against its baseline
(scripts/run/readability.py), the golden diff of the `index` output
(scripts/run/golden.py), scripts/run/smoke.py and scripts/run/agent_eval.py.
Each step's output goes to `gate-logs/<step>.log` in the target directory;
the log prints a line as a step starts and ends, a step's `[skip]` lines,
and the whole output of the step that failed. The first failure stops the
run: the steps still running are killed, and the exit status is non-zero.
Tools that are not installed are reported and skipped, never silently
passed. At most two of the steps that hold every core for minutes (the
tests, the sweeps, app and smoke) run at once (`HEAVY_MAX`). A machine with
fewer than eight cores (a CI runner) runs one step at a time, in the order
the plan lists them.

Steps that share a cargo profile directory wait for each other, as cargo
would make them (its lock is per profile directory). Side by side, clippy
and doc build in a target directory of their own (`<target>/clippy`), so
the lint pass overlaps the test build instead of queueing behind it.

A step that passed is remembered by the hash of what it reads: the contents
of the tracked and untracked files under its inputs and of the files outside
the checkout it names, its command, its environment and the toolchain. The
same step over the same inputs is `[cached]` and skipped, so a gate after a
change to the scripts reruns no Rust test, and one after a change to the
engine reruns all of them. A step that passed over only part of what it
checks (golden without its corpus) is never remembered, and the gate's last
line names it with its own last line. The memory lives beside the build (`gate-cache.json` in the target directory);
`--check` and `--no-cache` ignore it, and a build step is never skipped,
since cargo answers an up-to-date one in a second anyway.

A linked worktree builds in its own `target-worktrees/<name>` directory
beside the main checkout unless `CARGO_TARGET_DIR` says otherwise
(`shared_target`): two checkouts of one workspace write the same artifact
names, so sharing the main `target` would link one checkout's crates into
the other. The machine lock below keeps two gates from building at once.
A worktree's first gate copies the dependencies another worktree's gate
built into its own directory (`seed`), so it builds only the workspace's
own crates. Worktrees may instead take turns in one `CARGO_TARGET_DIR`,
whose dependencies then stay built: a gate there first drops the units the
last checkout's own crates left (`claim`).

The sweep decompiles every function of the workspace's own server binary
built with the `corpus` profile (unoptimized throughout, the debug codegen
the sweep finds lifter bugs in), and requires well-formed text from all of
it. Smoke runs the optimized dev server against that same corpus binary. It
also checks the determinism contract, by analyzing that binary twice in one
process and comparing every renderer's bytes; running the commands twice
from the shell instead costs six minutes, which scripts/run/determinism.py
still does when a cross-process check is wanted. The fixture cannot stand in
for this: a defect that only a real binary's shapes reach, such as a header
line repeating an assert's quotes, has reached a commit before.
"""

from __future__ import annotations

import concurrent.futures
import contextlib
import dataclasses
import enum
import hashlib
import io
import json
import os
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
from collections.abc import Iterator
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from harness.root import ROOT  # noqa: E402
from run import golden  # noqa: E402

RUST = (
    "crates/",
    "Cargo.toml",
    "Cargo.lock",
    ".cargo/",
    "rust-toolchain.toml",
    "clippy.toml",
    "deny.toml",
    "rustfmt.toml",
)
"""What a root Rust build reads: the crates and every file that configures them."""

APP = ("app/",)
"""The GPUI desktop workspace under `app/`."""

SCRIPTS = ("scripts/", "ruff.toml")
"""What the Python checks read."""

STAGE = (
    "import os, shutil, sys; "
    "src, dst = (os.path.dirname(a) for a in sys.argv[1:3]); "
    "os.makedirs(dst, exist_ok=True); "
    "shutil.copy2(sys.argv[1], sys.argv[2]); "
    "shutil.copytree(os.path.join(src, 'examples'), os.path.join(dst, 'examples'), dirs_exist_ok=True)"
)
"""Copies the built server, and the examples built beside it, to where the steps
that run them load them from."""

EVERYTHING = ("",)
"""Every file in the checkout."""

WIDE_CORES = 8
"""Cores a machine needs for the gate to run its steps side by side."""

PARTS = ("checks", "sweeps", "app")
"""The parts CI splits the gate into, one runner each: `sweeps` (the dogfood
sweeps and the time bars, in the sweep build) and `app` (the GPUI desktop
workspace) each held a 4-core runner for over half an hour, so in one job
the gate ran past the 2-hour limit. Every check belongs to exactly one part;
only a build may belong to two, so each check still runs once per CI run."""

HEAVY_MAX = 2
"""Heavy steps run side by side at most. Each holds most of the cores on
its own; all of them at once (the tests, three sweeps and smoke) ran each
two to six times slower than alone, the text replay most."""


@dataclasses.dataclass(frozen=True)
class Step:
    """One gate step: a command and what decides whether it can be skipped."""

    name: str
    """What the log calls it."""
    cmd: list[str]
    """The command, run from the repo root."""
    env: dict[str, str] | None = None
    """Variables set for it on top of the gate's own."""
    tool: str | None = None
    """An executable that may not be installed; the step is skipped without it."""
    inputs: tuple[str, ...] | None = None
    """Path prefixes the step reads; `None` never caches it."""
    extra: tuple[str, ...] = ()
    """Files outside the checkout it reads, keyed by path and contents."""
    needs: tuple[str, ...] = ()
    """Steps that must pass before it starts; one the plan left out is not waited for."""
    rewrites: bool = False
    """Whether it rewrites files it reads (fmt), so its key is taken after it runs."""
    heavy: bool = False
    """Whether it runs work that holds every core for minutes (`HEAVY_MAX`)."""
    parts: tuple[str, ...] = ("checks",)
    """The `PARTS` it runs in; more than one only for a build two parts read."""
    partial: tuple[int, str] | None = None
    """How it says it passed over only part of what it checks: an exit
    status and the prefix its last output line must start with, `None` for
    none. The status alone is not enough: a crashing interpreter exits 3."""


class Outcome(enum.Enum):
    """How a step that ran ended."""

    PASSED = enum.auto()
    """It passed; the cache remembers it."""
    PARTIAL = enum.auto()
    """It passed over only part of what it checks (`Step.partial`): never
    cached, and its last output line joins the gate's last line."""
    FAILED = enum.auto()
    """It failed, or was stopped."""


class Runner:
    """Runs steps as child processes, each with its output in a log file."""

    def __init__(self, logs: Path, strict: bool) -> None:
        self.logs = logs
        self.strict = strict
        self.procs: dict[str, subprocess.Popen] = {}
        self.notes: dict[str, str] = {}
        """The last output line of each step that ended `Outcome.PARTIAL`."""
        self.lock = threading.Lock()
        self.stopped = False
        logs.mkdir(parents=True, exist_ok=True)

    def log(self, step: Step) -> Path:
        """The file a step's output goes to."""
        return self.logs / (step.name.replace(" ", "-") + ".log")

    def run(self, step: Step) -> Outcome:
        """Runs one step from the repo root and tells how it ended.

        A step whose tool is not installed is skipped locally, and fails
        when `strict` (the `--check` form CI runs): there a missing tool is
        a broken setup, and a skip would pass a check nobody ran.
        """
        if step.tool and shutil.which(step.tool) is None:
            if self.strict:
                print(f"[FAIL] {step.name}: `{step.tool}` is not installed", flush=True)
                return Outcome.FAILED
            print(f"[skip] {step.name}: `{step.tool}` is not installed", flush=True)
            return Outcome.PASSED
        t0 = time.time()
        print(f"[run ] {step.name}: {' '.join(step.cmd)}", flush=True)
        env = dict(os.environ)
        env.update(step.env or {})
        with open(self.log(step), "wb") as out, self.lock:
            if self.stopped:
                return Outcome.FAILED
            proc = subprocess.Popen(
                step.cmd,
                cwd=ROOT,
                env=env,
                stdin=subprocess.DEVNULL,
                stdout=out,
                stderr=subprocess.STDOUT,
                **spawn_flags(),
            )
            self.procs[step.name] = proc
        code = proc.wait()
        with self.lock:
            del self.procs[step.name]
            if self.stopped:
                return Outcome.FAILED
        text = self.log(step).read_text(encoding="utf-8", errors="replace")
        last = (text.strip().splitlines() or [""])[-1].strip()
        partial = step.partial is not None and (
            code == step.partial[0] and last.startswith(step.partial[1])
        )
        status = "ok  " if code == 0 or partial else "FAIL"
        print(f"[{status}] {step.name} ({time.time() - t0:.1f}s)", flush=True)
        for line in text.splitlines():
            if line.lstrip().startswith("[skip]"):
                print(f"       {line.strip()}", flush=True)
        if partial:
            with self.lock:
                self.notes[step.name] = last
            return Outcome.PARTIAL
        if code != 0:
            print(text.rstrip("\n"), flush=True)
            return Outcome.FAILED
        return Outcome.PASSED

    def stop(self) -> None:
        """Kills every step still running, with the processes each started."""
        with self.lock:
            self.stopped = True
            procs = list(self.procs.values())
        for proc in procs:
            if sys.platform == "win32":
                subprocess.run(
                    ["taskkill", "/T", "/F", "/PID", str(proc.pid)],
                    capture_output=True,
                )
            else:
                with contextlib.suppress(OSError):
                    os.killpg(proc.pid, signal.SIGKILL)


def spawn_flags() -> dict:
    """Popen arguments that start a step below normal priority, in a group
    of its own.

    A step's builds and tests use every core for minutes; at normal priority
    they starved the desktop. Cargo, rustc and the borer processes a
    step starts inherit the class, so the whole tree yields to interactive
    work and still takes every idle cycle. The group (a session on POSIX, a
    process tree Windows' taskkill follows) lets a failure elsewhere kill
    the step with everything it started.
    """
    if sys.platform == "win32":
        return {"creationflags": subprocess.BELOW_NORMAL_PRIORITY_CLASS}
    return {"preexec_fn": lambda: os.nice(10), "start_new_session": True}


@contextlib.contextmanager
def machine_lock() -> Iterator[None]:
    """Hold the one gate slot this machine has, waiting while another gate runs.

    A gate builds with every core and runs tests that each analyze a
    37 MB binary; two of them side by side (parallel worktrees) once ran
    forty such processes and stalled the machine. The lock is a byte-range
    lock on a file in the temp directory, so a crashed gate releases it.
    """
    path = os.path.join(tempfile.gettempdir(), "borer-gate.lock")
    with open(path, "a+b") as f:
        if sys.platform == "win32":
            import msvcrt

            waited = False
            while True:
                try:
                    f.seek(0)
                    msvcrt.locking(f.fileno(), msvcrt.LK_NBLCK, 1)
                    break
                except OSError:
                    if not waited:
                        print(f"[wait] another gate holds {path}", flush=True)
                        waited = True
                    time.sleep(2)
            try:
                yield
            finally:
                f.seek(0)
                msvcrt.locking(f.fileno(), msvcrt.LK_UNLCK, 1)
        else:
            import fcntl

            try:
                fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except OSError:
                print(f"[wait] another gate holds {path}", flush=True)
                fcntl.flock(f, fcntl.LOCK_EX)
            try:
                yield
            finally:
                fcntl.flock(f, fcntl.LOCK_UN)


def git(*args: str) -> str:
    """Runs git in the repo root and returns its output, empty when it fails."""
    proc = subprocess.run(["git", *args], cwd=ROOT, capture_output=True, text=True)
    return proc.stdout.strip() if proc.returncode == 0 else ""


def shared_target() -> str | None:
    """A linked worktree's own target directory beside the main checkout's.

    A worktree's own `.git` is a file naming the common directory; the main
    checkout's is that directory itself. Each worktree builds into
    `target-worktrees/<name>` next to the main checkout, never into the main
    `target`: cargo hashes a workspace's own crates by their path inside the
    workspace, so two checkouts of the same workspace write the same artifact
    names, and one checkout's build would link the other's crates.
    """
    git_dir = git("rev-parse", "--absolute-git-dir")
    common = git("rev-parse", "--path-format=absolute", "--git-common-dir")
    if not git_dir or not common or Path(git_dir) == Path(common):
        return None
    return str(Path(common).parent / "target-worktrees" / ROOT.name)


SEEDED = (
    "debug",
    "corpus",
    "sweep",
    os.path.join("clippy", "debug"),
    os.path.join("app", "debug"),
)
"""The profile directories, under a target directory, a fresh worktree seeds."""


def workspace_names() -> set[str]:
    """The names the workspace's own packages and targets give their build units."""
    proc = subprocess.run(
        ["cargo", "metadata", "--no-deps", "--format-version", "1", "--offline"],
        cwd=ROOT,
        capture_output=True,
        text=True,
    )
    if proc.returncode != 0:
        return set()
    names: set[str] = {"borer-app", "borer_app"}
    for package in json.loads(proc.stdout)["packages"]:
        names.add(package["name"])
        for target in package["targets"]:
            names.add(target["name"])
            names.add(target["name"].replace("-", "_"))
    return names


def own_unit(entry: str, own: set[str]) -> bool:
    """Whether a file or directory cargo wrote under a profile directory
    belongs to one of the workspace's own units (or cannot be told apart
    from one), going by the unit name before its hash."""
    unit = entry.split(".")[0].rpartition("-")[0]
    return not unit or unit in own or unit.removeprefix("lib") in own


def seed(target: str) -> None:
    """Copies the dependencies another worktree's gate built into this
    worktree's target directory, for each profile it has not built yet.

    A fresh worktree's first gate built every dependency four times over
    (debug, clippy, corpus, sweep) before its own crates. Another gate's
    directory (`gate-cache.json` marks one, and the machine lock keeps it
    still while this gate holds the lock) holds the same units under the
    same names: a unit's name hashes its package, version, features,
    profile and compiler, and cargo reruns a build script whose output names
    the directory it moved from. The workspace's own units are left behind:
    their freshness is judged by file times, and the other worktree's
    sources are not these. Cargo then builds only those, and any dependency
    the other directory lacks.
    """
    here = Path(target)
    if not here.parent.is_dir():
        return
    donors = [d for d in here.parent.iterdir() if d != here and (d / "gate-cache.json").is_file()]
    todo = [p for p in SEEDED if not (here / p / ".fingerprint").exists()]
    if not donors or not todo:
        return
    own = workspace_names()
    if not own:
        return
    for profile in todo:
        built = [d / profile for d in donors if (d / profile / ".fingerprint").is_dir()]
        if not built:
            continue
        src = max(built, key=lambda d: (d / ".fingerprint").stat().st_mtime)
        t0 = time.time()
        for sub in (".fingerprint", "build", "deps"):
            if not (src / sub).is_dir():
                continue
            (here / profile / sub).mkdir(parents=True, exist_ok=True)
            for entry in (src / sub).iterdir():
                if own_unit(entry.name, own):
                    continue
                dest = here / profile / sub / entry.name
                if entry.is_dir():
                    shutil.copytree(entry, dest, dirs_exist_ok=True)
                else:
                    shutil.copy2(entry, dest)
        units = sum(1 for _ in (here / profile / ".fingerprint").iterdir())
        print(f"[seed] {profile}: {units} dependency units from {src} ({time.time() - t0:.1f}s)")


def claim(target: str) -> None:
    """Makes cargo rebuild the workspace's own crates when the target
    directory last built another checkout, then names this one its owner.

    Gates of several worktrees may take turns in one directory (the machine
    lock keeps them from overlapping), so that each starts with every
    dependency built. Cargo would take the last checkout's own crates for
    this one's: it names them by their path inside the workspace and judges
    them fresh by file times, which a checkout made before that build
    passes. Dropping their fingerprints (`.fingerprint/<unit>-<hash>`, in
    every profile directory, the app's and the lint pass's included) makes
    cargo build them again from these sources; the dependencies stay. The
    owner is the checkout path in `gate-checkout.txt`; a directory without
    one is treated as another checkout's.
    """
    here = Path(target)
    mark = here / "gate-checkout.txt"
    with contextlib.suppress(OSError):
        if mark.read_text(encoding="utf-8") == str(ROOT):
            return
    prints = [*here.glob("*/.fingerprint"), *here.glob("*/*/.fingerprint")]
    if prints:
        own = workspace_names()
        if not own:
            raise SystemExit(
                "gate.py: cargo metadata failed, so the workspace's own units are unknown"
            )
        gone = 0
        for d in prints:
            for entry in d.iterdir():
                if own_unit(entry.name, own):
                    shutil.rmtree(entry)
                    gone += 1
        print(f"[claim] {target}: {gone} units of another checkout dropped", flush=True)
    here.mkdir(parents=True, exist_ok=True)
    mark.write_text(str(ROOT), encoding="utf-8")


class Inputs:
    """Content hashes of the checkout's files, read once per gate run."""

    def __init__(self) -> None:
        listing = subprocess.run(
            ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard"],
            cwd=ROOT,
            capture_output=True,
        ).stdout
        self.files = sorted({p for p in listing.decode("utf-8", "replace").split("\0") if p})
        self.hashes: dict[str, str] = {}
        self.toolchain = subprocess.run(
            ["rustc", "-V"], cwd=ROOT, capture_output=True, text=True
        ).stdout.strip()

    def of(self, path: str) -> str:
        """The hash of one file's contents, `-` when it is gone; `path` is
        relative to the checkout or absolute."""
        if path not in self.hashes:
            try:
                self.hashes[path] = hashlib.sha256((ROOT / path).read_bytes()).hexdigest()
            except OSError:
                self.hashes[path] = "-"
        return self.hashes[path]

    def key(self, step: Step) -> str | None:
        """What the step's last pass is remembered by, `None` when it is never cached."""
        if step.inputs is None:
            return None
        h = hashlib.sha256()
        h.update(json.dumps([step.cmd, step.env or {}, self.toolchain]).encode())
        for path in [*(p for p in self.files if p.startswith(step.inputs)), *step.extra]:
            h.update(path.encode() + b"\0" + self.of(path).encode() + b"\n")
        return h.hexdigest()


class Cache:
    """The steps that passed, by the hash of their inputs."""

    def __init__(self, path: str, enabled: bool) -> None:
        self.path = path
        self.enabled = enabled
        self.passed: dict[str, str] = {}
        if enabled:
            with contextlib.suppress(OSError, ValueError):
                self.passed = json.loads(Path(path).read_text(encoding="utf-8"))

    def hit(self, name: str, key: str | None) -> bool:
        """Whether the step passed before over these inputs."""
        return self.enabled and key is not None and self.passed.get(name) == key

    def record(self, name: str, key: str | None) -> None:
        """Remembers a pass and writes the memory out at once."""
        if not self.enabled or key is None:
            return
        self.passed[name] = key
        with contextlib.suppress(OSError):
            Path(self.path).parent.mkdir(parents=True, exist_ok=True)
            Path(self.path).write_text(json.dumps(self.passed, indent=1), encoding="utf-8")


# The dogfood sweeps that read a binary of another arch than the corpus.
OWN_BINARY_SWEEPS = (
    "the_arm64_lifter_agrees_with_the_emulator_on_every_block",
    "decompile_every_arm64_function",
    "the_arm64_text_agrees_with_the_machine_on_every_block",
    "the_arm32_lifter_agrees_with_the_emulator_on_every_block",
    "decompile_every_arm32_function",
    "the_arm32_text_agrees_with_the_machine_on_every_block",
)


def dogfood_skips(*names: str) -> list[str]:
    """`--skip NAME` for each sweep a dogfood step leaves out."""
    out: list[str] = []
    for n in names:
        out += ["--skip", n]
    return out


def plan(check_only: bool, fast: bool, target: str, wide: bool) -> tuple[list[Step], list[Step]]:
    """The gate's steps: the ones run alone first, then the rest, listed in
    an order that starts no step before the steps it needs. `wide` plans
    them to run side by side."""
    py = sys.executable
    fmt = ["cargo", "fmt", "--all"] + (["--check"] if check_only else [])
    app_fmt = [
        py,
        "-c",
        "import subprocess, sys; raise SystemExit(subprocess.call(['cargo', 'fmt', '--all', *sys.argv[1:]], cwd='app'))",
    ] + (["--check"] if check_only else [])
    first = [
        Step("commits", [py, os.path.join("scripts", "check", "commits.py")]),
        Step("fmt", fmt, inputs=RUST, rewrites=not check_only),
        Step(
            "app fmt",
            app_fmt,
            inputs=APP + ("rustfmt.toml",),
            rewrites=not check_only,
        ),
    ]
    # Side by side, clippy and doc check where the test build does not: in a
    # directory of their own they hold no lock the test build waits on, and
    # doc reads the dependencies' metadata clippy left there.
    lint = {"CARGO_TARGET_DIR": os.path.join(target, "clippy")} if wide else {}
    rest = [
        Step("typos", ["typos"], tool="typos", inputs=EVERYTHING),
        Step(
            "comments",
            [py, os.path.join("scripts", "check", "strip_comments.py"), "--check"],
            inputs=RUST + APP + SCRIPTS,
        ),
        Step("ruff check", ["ruff", "check", "scripts"], tool="ruff", inputs=SCRIPTS),
        Step("ruff format", ["ruff", "format", "--check", "scripts"], tool="ruff", inputs=SCRIPTS),
        Step(
            "script tests",
            [py, "-m", "unittest", "discover", "-s", os.path.join("scripts", "tests")],
            inputs=SCRIPTS,
        ),
        Step(
            "typelib",
            [py, os.path.join("scripts", "check", "typelib.py"), "--check"],
            inputs=RUST + SCRIPTS,
        ),
        Step(
            "sizes",
            [py, os.path.join("scripts", "check", "sizes.py")],
            inputs=RUST + APP + SCRIPTS,
        ),
        Step(
            "paths",
            [py, os.path.join("scripts", "check", "paths.py")],
            inputs=RUST + APP + SCRIPTS,
        ),
        # More duplicated Rust lines than scripts/check/dupes.tsv records fail.
        Step(
            "dupes",
            [py, os.path.join("scripts", "check", "dupes.py")],
            inputs=(
                "crates/",
                "app/",
                ".jscpd.json",
                "scripts/check/dupes",
                "scripts/check/ratchet.py",
                "scripts/harness/",
            ),
        ),
        Step(
            "clippy",
            ["cargo", "clippy", "--workspace", "--all-targets", "--", "-D", "warnings"],
            lint,
        ),
        Step(
            "fuzz check",
            ["cargo", "check", "--manifest-path", "fuzz/Cargo.toml", "--bins", "--locked"],
            lint,
            inputs=RUST + ("fuzz/",),
        ),
        # The crackme the ground-truth test decompiles is an example; the
        # engine's own examples are left to clippy, which compiles them
        # (--all-targets), since linking them in the test build bought
        # nothing but three more executables.
        Step("examples", ["cargo", "build", "-p", "borer-fixtures", "--examples"]),
        # `cargo test` builds no binary in a tree that has not been built
        # before (a fresh worktree), and the steps that drive the server
        # load one; built before the tests, they run while the tests do.
        Step("build", ["cargo", "build", "-p", "borer"], needs=("examples",)),
        Step(
            "test",
            ["cargo", "test", "--workspace", "--lib", "--bins", "--tests"],
            inputs=RUST,
            # After the copy, so the binary it may link again is not the one copied.
            needs=("build", "stage"),
            heavy=True,
        ),
        # Beside the tests, not after them: cargo holds the profile's lock
        # while it builds, not while the test binaries run.
        Step("doctest", ["cargo", "test", "--workspace", "--doc"], inputs=RUST, needs=("build",)),
    ]
    if fast:
        return first, rest
    # Named by platform, not by presence: the build step before the sweep
    # makes it, so it does not exist yet when this list is built.
    exe = "borer.exe" if sys.platform == "win32" else "borer"
    built = os.path.join(target, "debug", exe)
    server = os.path.join(target, "gate", exe)
    dogfood = os.path.join(target, "corpus", exe)
    sweep = ["cargo", "test", "-p", "borer-engine", "--profile", "sweep", "--test", "dogfood"]
    rest += [
        # The steps that drive the server run a copy of it: `cargo test
        # --workspace` may link debug/borer.exe again under the workspace's
        # features, and Windows refuses to replace an executable that runs.
        Step("stage", [py, "-c", STAGE, built, server], needs=("examples", "build")),
        # link.exe, not the rust-lld .cargo/config.toml names: the binary
        # the sweep reads stays linked as it always was.
        Step(
            "build corpus",
            ["cargo", "build", "-p", "borer", "--profile", "corpus"],
            {"CARGO_TARGET_X86_64_PC_WINDOWS_MSVC_LINKER": "link.exe"},
            parts=("checks", "sweeps"),
        ),
        Step("build sweep", [*sweep, "--test", "bench", "--no-run"], parts=("sweeps",)),
        Step(
            "dogfood",
            [*sweep, "--", "--ignored"]
            + dogfood_skips(
                # The text check runs in a step of its own below.
                "the_text_agrees_with_the_emulator_on_every_block",
                # Not a gate yet: running the final text of the small
                # functions finds defects the passes after the lifter leave
                # (two-register returns, sunk stores, slot and shift widths,
                # calls typed as values). The unwritten-frame-read model
                # (2026-10-15) took the corpus from 3381 differing inputs to
                # 34, each now a distinct width/callee-modeling defect; it
                # joins at 0.
                "the_final_text_agrees_with_the_emulator_on_small_functions",
                # Not a gate yet: the closure sweep lists the lines that read
                # a value no line sets; most pass a register to a callee whose
                # signature lists more parameters than the caller sets
                # (corpus census 2026-10-15: 3850 lines in 2955 functions,
                # 90% register arity r8-15/rax/rcx/rdx), which the
                # whole-callgraph arity work owns.
                "every_value_the_text_reads_is_set_or_an_input",
                # The arm sweeps read their own binaries (BORER_DOGFOOD_A64,
                # BORER_DOGFOOD_A32), which a fresh clone does not have: set
                # one to a build of that arch and run them by name.
                *OWN_BINARY_SWEEPS,
            ),
            {"BORER_DOGFOOD": dogfood},
            inputs=RUST,
            needs=("build corpus", "build sweep"),
            heavy=True,
            parts=("sweeps",),
        ),
        # The text check alone: its replay takes 35 s by itself and 409 s
        # beside the sweeps above, which hold every core as it does.
        Step(
            "dogfood text",
            [
                *sweep,
                "--",
                "--ignored",
                "--exact",
                "the_text_agrees_with_the_emulator_on_every_block",
            ],
            {"BORER_DOGFOOD": dogfood},
            inputs=RUST,
            needs=("dogfood",),
            heavy=True,
            parts=("sweeps",),
        ),
    ]
    # The corpus is x86-64 only. A 32-bit binary with x87 math catches what
    # it cannot: an fxch fix landed green here and broke 63 blocks of
    # d3dx9_43, which every 32-bit Windows carries the like of in msvcrt.
    system = os.environ.get("SYSTEMROOT", r"C:\Windows")
    x86 = os.path.join(system, "SysWOW64", "msvcrt.dll")
    if os.path.isfile(x86):
        rest.append(
            Step(
                "dogfood x86",
                [*sweep, "--", "--ignored"]
                + dogfood_skips(
                    "the_final_text_agrees_with_the_emulator_on_small_functions",
                    "every_value_the_text_reads_is_set_or_an_input",
                    *OWN_BINARY_SWEEPS,
                ),
                {"BORER_DOGFOOD": x86},
                inputs=RUST,
                extra=(x86,),
                needs=("build sweep", "dogfood text"),
                heavy=True,
                parts=("sweeps",),
            )
        )
    else:
        print(f"[skip] dogfood x86: no {x86} on this machine")
    rest += [
        # The pseudo-C's noise and distance to source against the baseline
        # (scripts/run/readability.py): a rate that rose beyond its
        # tolerance fails. Inputs this machine lacks (the sqlite builds
        # without BORER_READABILITY_CORPUS, the Windows binaries elsewhere)
        # are skipped by the script itself.
        Step(
            "readability",
            [
                py,
                os.path.join("scripts", "run", "readability.py"),
                "run",
                server,
                "--baseline",
                os.path.join("scripts", "run", "readability.tsv"),
                "--quiet",
            ],
            inputs=RUST + SCRIPTS,
            needs=("stage",),
        ),
        # Every function's `index` text over the notepad, msvcrt32 and
        # sqlite3 corpus against the hashes in scripts/run/golden.tsv
        # (scripts/run/golden.py): a change of output names the functions
        # it changed, and a commit that means to change them records the
        # new hashes with `golden.py record`. A missing binary is skipped,
        # and a run that skipped one is never cached and named in the last
        # line; notepad is indexed with notepad.pdb beside it, never a symbol
        # cache, and fails when that file is missing or not the recorded one.
        Step(
            "golden",
            [py, os.path.join("scripts", "run", "golden.py"), "check", server, "--quiet"],
            inputs=RUST + SCRIPTS,
            extra=tuple(str(p) for p in golden.corpus_files()),
            needs=("stage",),
            partial=(golden.SKIPPED, golden.TALLY),
        ),
        Step(
            "doc",
            ["cargo", "doc", "--workspace", "--no-deps", "--document-private-items"],
            {**lint, "RUSTDOCFLAGS": "-D warnings"},
            inputs=RUST,
            needs=("clippy",),
        ),
        Step(
            "deny",
            ["cargo", "deny", "check", "bans", "licenses", "sources"],
            tool="cargo-deny",
            inputs=("Cargo.toml", "Cargo.lock", "deny.toml", "crates/"),
        ),
        Step(
            "smoke",
            [py, os.path.join("scripts", "run", "smoke.py"), server, dogfood],
            inputs=RUST + SCRIPTS,
            needs=("stage", "build corpus"),
            heavy=True,
        ),
        # Seconds: the tasks replay on the crackme the examples step built.
        Step(
            "agent eval",
            [py, os.path.join("scripts", "run", "agent_eval.py"), server],
            inputs=RUST + SCRIPTS,
            needs=("examples", "stage"),
        ),
        Step(
            "app",
            [py, os.path.join("scripts", "run", "app.py")] + (["--check"] if check_only else []),
            # The engine's library only: the app builds no test, bench or
            # example of a crate outside its workspace.
            inputs=(
                "app/",
                "crates/borer-engine/src/",
                "crates/borer-engine/Cargo.toml",
                "Cargo.toml",
                "README.md",
                "clippy.toml",
                "rustfmt.toml",
                ".cargo/",
                "scripts/run/app.py",
                "scripts/harness/",
            ),
            heavy=True,
            parts=("app",),
        ),
    ]
    # The decompile time bars (`timings` in tests/bench.rs: the p95 and the
    # slowest function) on the notepad every Windows carries, in the sweep's
    # optimized build. It waits for every heavy step: beside one, the time
    # it reads is the machine's load, not the engine's speed.
    notepad = os.path.join(system, "System32", "notepad.exe")
    if os.path.isfile(notepad):
        bench = ["cargo", "test", "-p", "borer-engine", "--profile", "sweep", "--test", "bench"]
        rest.append(
            Step(
                "bench",
                [*bench, "--", "--ignored", "--exact", "timings", "--nocapture"],
                {"BORER_BENCH": notepad},
                inputs=RUST,
                extra=(notepad,),
                needs=("build sweep", "test", "dogfood text", "dogfood x86", "smoke", "app"),
                heavy=True,
                parts=("sweeps",),
            )
        )
    else:
        print(f"[skip] bench: no {notepad} on this machine")
    return first, rest


def schedule(steps: list[Step], runner: Runner, cache: Cache, inputs: Inputs, wide: bool) -> str:
    """Runs `steps`, each once the steps it needs have passed, and returns
    the name of the first that failed, empty when none did.

    A step that passed before over the same inputs is `[cache]`d and counts
    as passed; one that passed over part of what it checks is not
    remembered. `wide` starts every step that may start, but no more than
    `HEAVY_MAX` heavy ones; otherwise one runs at a time, in the order of
    `steps`.
    An interrupt (Ctrl-C) kills the running steps before it returns: a step
    in its own process group does not see it.
    """
    planned = {s.name for s in steps}
    passed: set[str] = set()
    pending = list(steps)
    running: dict[concurrent.futures.Future, Step] = {}
    failed = ""
    with concurrent.futures.ThreadPoolExecutor(max_workers=len(steps)) as pool:
        try:
            while not failed and (pending or running):
                for s in list(pending):
                    if running and not wide:
                        break
                    if any(n in planned and n not in passed for n in s.needs):
                        continue
                    if cache.hit(s.name, inputs.key(s)):
                        print(f"[cache] {s.name}", flush=True)
                        pending.remove(s)
                        passed.add(s.name)
                        continue
                    if s.heavy and sum(r.heavy for r in running.values()) >= HEAVY_MAX:
                        continue
                    pending.remove(s)
                    running[pool.submit(runner.run, s)] = s
                if not running:
                    break
                # A timeout, so that Windows delivers Ctrl-C to this wait.
                done, _ = concurrent.futures.wait(
                    running, timeout=1, return_when=concurrent.futures.FIRST_COMPLETED
                )
                for f in done:
                    s = running.pop(f)
                    match f.result():
                        case Outcome.PASSED:
                            passed.add(s.name)
                            cache.record(s.name, (Inputs() if s.rewrites else inputs).key(s))
                        case Outcome.PARTIAL:
                            passed.add(s.name)
                        case Outcome.FAILED:
                            if not failed:
                                failed = s.name
                                runner.stop()
        except BaseException:
            runner.stop()
            raise
    if pending and not failed:
        raise SystemExit(f"gate.py: {pending[0].name} needs a step that never ran")
    return failed


def passed_line(took: float, notes: dict[str, str]) -> str:
    """The gate's last line when no step failed: the seconds it `took`, then
    each step that passed over only part of what it checks with its note."""
    return f"GATE OK ({took:.0f}s)" + "".join(f"; {name} {note}" for name, note in notes.items())


def main(argv: list[str]) -> int:
    for stream in (sys.stdout, sys.stderr):
        if isinstance(stream, io.TextIOWrapper):
            stream.reconfigure(encoding="utf-8", errors="replace")
    check_only = "--check" in argv
    fast = "--fast" in argv
    use_cache = not check_only and "--no-cache" not in argv
    part = ""
    if "--part" in argv:
        part = next(iter(argv[argv.index("--part") + 1 :]), "")
        if part not in PARTS:
            raise SystemExit(f"gate.py: --part takes one of {', '.join(PARTS)}")
    if not os.environ.get("CARGO_TARGET_DIR") and (shared := shared_target()):
        os.environ["CARGO_TARGET_DIR"] = shared
        print(f"[info] linked worktree: building in {shared}", flush=True)
        seed(shared)
    # The build lands where cargo puts it: CARGO_TARGET_DIR when set.
    target = os.environ.get("CARGO_TARGET_DIR") or os.path.join(ROOT, "target")
    claim(target)
    wide = (os.cpu_count() or 1) >= WIDE_CORES
    first, rest = plan(check_only, fast, target, wide)
    if part:
        first = [s for s in first if part in s.parts]
        rest = [s for s in rest if part in s.parts]
    cache = Cache(os.path.join(target, "gate-cache.json"), use_cache)
    runner = Runner(Path(target) / "gate-logs", check_only)
    t0 = time.time()

    def finish(failed: str) -> int:
        took = time.time() - t0
        if not failed:
            print(f"\n{passed_line(took, runner.notes)}")
            return 0
        print(f"\nGATE FAILED at: {failed} ({took:.0f}s); every step's log is in {runner.logs}")
        return 1

    # fmt rewrites files, so each first step's inputs are read after the one
    # before it, and the rest's after them all.
    for s in first:
        if failed := schedule([s], runner, cache, Inputs(), wide):
            return finish(failed)
    return finish(schedule(rest, runner, cache, Inputs(), wide))


if __name__ == "__main__":
    with machine_lock():
        sys.exit(main(sys.argv[1:]))
