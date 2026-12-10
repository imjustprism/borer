#!/usr/bin/env python3
"""Golden diff of borer's `index` output: which functions' text changed.

Usage:
  python scripts/run/golden.py record <borer.exe> [--baseline FILE] [--full DIR] [--only TAG,TAG]
  python scripts/run/golden.py check  <borer.exe> [--baseline FILE] [--full DIR] [--only TAG,TAG]
                                       [--allow FILE] [--quiet]
  python scripts/run/golden.py show   <borer.exe> <tag> <entry>

`record` runs `borer index` on each corpus binary (notepad, msvcrt32,
sqlite3) and writes the baseline (default scripts/run/golden.tsv): per
binary its sha256, function count and the sha256 of the PDB it was indexed
with (`-` for none), then per function its entry and a 16-hex-digit hash of
its text. With --full DIR it also writes every text to DIR/<tag>/<entry>.c,
the full text kept off the repository.

`check` indexes again and compares with the baseline. It prints, per binary,
`identical` or the functions that changed, appeared or went away, then a
last line `compared N of M binaries` naming why any was not; it exits 1 when
the baseline file is missing, a function changed or a binary failed,
`SKIPPED` when none did but a binary was skipped, and 0 when every binary
was compared. With --full DIR (a directory an earlier `record --full` wrote)
it also prints a unified diff of each changed function. With --allow FILE
(one `<tag> <entry>` per line, `#` comments) the listed functions may
change: a step that changes only the functions it means to stays green.
`show` prints one function's text as `index` writes it now.

The corpus is read from BORER_GOLDEN_CORPUS, else from `bench/corpus` beside
the main checkout. A binary that is missing, or whose bytes differ from the
ones the baseline recorded, is skipped with `[skip]`, never failed: the hash
of a text only means something for the bytes it was decompiled from. Every
borer run here gets an empty cache directory, no packs and an empty symbol
cache of its own, so neither a pack directory nor a symbol cache on the
machine can change the answer.

A binary whose PDB `CORPUS` names is indexed with that PDB beside it in the
corpus folder; every other binary is indexed with `--no-pdb`. With the
binary the baseline recorded present, a PDB that is missing, is not the one the baseline recorded,
or that `borer info` does not report applied fails that binary with a
message naming the fix, and it is not indexed; `record` and `show` refuse
the same way before they index anything.
"""

from __future__ import annotations

import difflib
import hashlib
import os
import struct
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import NamedTuple

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from harness.root import ROOT  # noqa: E402

CORPUS = [
    ("notepad", "notepad.exe", "notepad.pdb"),
    ("msvcrt32", "msvcrt32.dll", None),
    ("sqlite3", "sqlite3.x64.dll", None),
]
"""The corpus: tag, file name in the corpus folder, and the file name of the
PDB beside it the baseline is made with (its debug record's own name), or
None for a binary indexed without one."""

BASELINE = ROOT / "scripts" / "run" / "golden.tsv"
"""Where the hashes live unless --baseline says otherwise."""

MAGIC = b"BORERIDX"
"""The first bytes of an index file (crates/borer/src/index.rs)."""

FORMAT = 4
"""The index file layout this reader knows."""

SKIPPED = 3
"""The exit status of a `check` that found no difference but skipped at
least one binary (0 is every binary compared, 1 a difference or a failure,
2 a usage error); the gate never caches such a pass."""

TALLY = "compared "
"""How the last line of every `check` starts; the gate takes `SKIPPED` for a
skip only after a line that starts so, never from a crash that exits 3."""


class Target(NamedTuple):
    """One corpus binary to run."""

    tag: str
    """The corpus tag."""
    binary: Path
    """The binary's path."""
    pdb: Path | None
    """The PDB beside it the baseline is made with, None for none."""


class Row(NamedTuple):
    """One binary's baseline entry."""

    binary: str
    """The binary's sha256."""
    pdb: str | None
    """The sha256 of the PDB it was indexed with, None for none."""
    funcs: dict[int, str]
    """Each function's text hash by entry address."""


def corpus_dir() -> Path:
    """The folder the corpus binaries are read from."""
    named = os.environ.get("BORER_GOLDEN_CORPUS")
    if named:
        return Path(named)
    common = subprocess.run(
        ["git", "rev-parse", "--path-format=absolute", "--git-common-dir"],
        cwd=ROOT,
        capture_output=True,
        text=True,
    ).stdout.strip()
    main = Path(common).parent if common else ROOT
    return main.parent / "bench" / "corpus"


def sha256(path: Path) -> str:
    """The hex sha256 of a file's bytes."""
    return hashlib.sha256(path.read_bytes()).hexdigest()


def text_hash(text: str) -> str:
    """The compact hash a function's text is stored by."""
    return hashlib.sha256(text.encode("utf-8")).hexdigest()[:16]


def read_index(path: Path) -> list[tuple[int, str, str]]:
    """The (entry, name, text) records of an index file, in file order."""
    data = path.read_bytes()
    if data[:8] != MAGIC:
        raise SystemExit(f"{path}: not an index file")
    (fmt,) = struct.unpack_from("<I", data, 8)
    if fmt != FORMAT:
        raise SystemExit(f"{path}: index format {fmt}, this script reads {FORMAT}")
    (count,) = struct.unpack_from("<I", data, 28)
    at = 40
    out = []
    for _ in range(count):
        (entry,) = struct.unpack_from("<Q", data, at)
        at += 8
        fields = []
        for _ in range(2):
            (n,) = struct.unpack_from("<I", data, at)
            at += 4
            fields.append(data[at : at + n].decode("utf-8", "replace"))
            at += n
        out.append((entry, fields[0], fields[1]))
    return out


def borer_env(scratch: str) -> dict[str, str]:
    """The environment of every borer run here: the caller's without packs or
    a budget, with the cache and the symbol cache inside `scratch`, so no
    cache on the machine can supply an index or a PDB."""
    env = {k: v for k, v in os.environ.items() if k not in {"BORER_PACKS", "BORER_BUDGET"}}
    env["BORER_CACHE_DIR"] = scratch
    env["BORER_AUTO_PACKS"] = "0"
    env["BORER_SYMCACHE"] = os.path.join(scratch, "symsrv")
    return env


def index(exe: str, target: Target) -> list[tuple[int, str, str]]:
    """Runs `borer index` on a binary in a fresh cache and returns its records."""
    flags = [] if target.pdb else ["--no-pdb"]
    with tempfile.TemporaryDirectory(prefix="borer-golden-") as cache:
        argv = [exe, *flags, "index", str(target.binary)]
        proc = subprocess.run(argv, env=borer_env(cache), capture_output=True, text=True)
        if proc.returncode != 0:
            raise SystemExit(
                f"index {target.binary} exited {proc.returncode}: {proc.stderr[-400:]}"
            )
        files = list(Path(cache).rglob("*.pcidx"))
        if len(files) != 1:
            raise SystemExit(f"index {target.binary}: expected one index file, found {len(files)}")
        return read_index(files[0])


def missing_pdb(target: Target, recorded: str | None) -> str:
    """The failure for a PDB `CORPUS` names that is not in the corpus folder,
    with how to get it; `recorded` is the sha256 the baseline names, if any."""
    made = (
        f"the baseline was recorded with it applied (sha256 {recorded[:16]})"
        if recorded
        else "the baseline is made with it applied"
    )
    return (
        f"[FAIL] {target.tag}: {target.pdb} is missing; {made}. "
        f"`borer fetch-pdb {target.binary}` downloads it into the symbol cache "
        f"and prints where; copy that file to {target.pdb}"
    )


def unapplied(exe: str, target: Target) -> str | None:
    """The failure when `borer info`, run as `index` runs, does not report the
    target's PDB applied; None when it does."""
    with tempfile.TemporaryDirectory(prefix="borer-golden-") as cache:
        argv = [exe, "info", str(target.binary)]
        proc = subprocess.run(argv, env=borer_env(cache), capture_output=True, text=True)
    lines = [" ".join(x.lstrip("# ").split()) for x in proc.stdout.splitlines()]
    said = next((x for x in lines if x.startswith("pdb:")), None)
    if proc.returncode != 0:
        return (
            f"[FAIL] {target.tag}: info {target.binary} exited {proc.returncode}: "
            f"{proc.stderr[-400:]}"
        )
    if said and "symbols applied" in said:
        return None
    why = f"info said `{said}`" if said else "info printed no pdb line"
    return f"[FAIL] {target.tag}: borer did not apply {target.pdb}; {why}"


def refusal(exe: str, target: Target) -> str | None:
    """Why the target cannot be recorded or shown: its PDB is missing or does
    not apply; None when it takes none or it applies."""
    if target.pdb is None:
        return None
    if not target.pdb.is_file():
        return missing_pdb(target, None)
    return unapplied(exe, target)


def pdb_problem(exe: str, target: Target, recorded: str | None) -> str | None:
    """The failure when the target's PDB is not the one the baseline recorded
    (`recorded`, None for none) or does not apply; None when it matches."""
    tag, pdb = target.tag, target.pdb
    if pdb is None:
        if recorded is None:
            return None
        return f"[FAIL] {tag}: the baseline was recorded with a pdb CORPUS no longer names; record again"
    if not pdb.is_file():
        return missing_pdb(target, recorded)
    digest = sha256(pdb)
    if digest != recorded:
        was = recorded[:16] if recorded else "none"
        return (
            f"[FAIL] {tag}: {pdb} is not the pdb the baseline recorded (sha256 {digest[:16]}, "
            f"recorded {was}); restore it, or record again if the change is meant"
        )
    return unapplied(exe, target)


def read_baseline(path: Path) -> dict[str, Row]:
    """The baseline: per tag the binary's and its PDB's sha256 and each entry's
    text hash; a `binary` line without the PDB column is refused."""
    out: dict[str, Row] = {}
    if not path.is_file():
        return out
    tag = ""
    for line in path.read_text(encoding="utf-8").splitlines():
        parts = line.split("\t")
        if parts[0] == "binary":
            tag = parts[1]
            if len(parts) != 5:
                raise SystemExit(f"{path}: `binary {tag}` has no pdb column; record again")
            pdb = parts[4] if parts[4] != "-" else None
            out[tag] = Row(parts[2], pdb, {})
        elif len(parts) == 2 and tag:
            out[tag].funcs[int(parts[0], 16)] = parts[1]
    return out


def write_baseline(path: Path, rows: dict[str, Row]) -> None:
    """Writes the baseline, binaries in corpus order and entries ascending."""
    lines = ["# golden.py: per binary its sha256, count and pdb sha256, then entry and text hash"]
    for tag, _, _ in CORPUS:
        if tag not in rows:
            continue
        row = rows[tag]
        lines.append(f"binary\t{tag}\t{row.binary}\t{len(row.funcs)}\t{row.pdb or '-'}")
        lines += [f"{e:x}\t{h}" for e, h in sorted(row.funcs.items())]
    path.write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")


def read_allow(path: str | None) -> set[tuple[str, int]]:
    """The `<tag> <entry>` pairs a check lets change."""
    if not path:
        return set()
    out = set()
    for line in Path(path).read_text(encoding="utf-8").splitlines():
        words = line.split("#", 1)[0].split()
        if len(words) == 2:
            out.add((words[0], int(words[1], 16)))
    return out


def option(args: list[str], name: str) -> str | None:
    """The value after `name` in the arguments, if any."""
    return args[args.index(name) + 1] if name in args and args.index(name) + 1 < len(args) else None


def selected(args: list[str]) -> list[Target]:
    """The corpus binaries to run, filtered by --only; a tag `CORPUS` does not
    name is refused with the known tags."""
    only = option(args, "--only")
    keep = set(only.split(",")) if only else None
    tags = [t for t, _, _ in CORPUS]
    if unknown := sorted((keep or set()) - set(tags)):
        raise SystemExit(
            f"--only {','.join(unknown)}: no corpus binary has that tag; "
            f"the tags are {', '.join(tags)}"
        )
    folder = corpus_dir()
    return [
        Target(t, folder / f, folder / p if p else None)
        for t, f, p in CORPUS
        if keep is None or t in keep
    ]


def corpus_files() -> list[Path]:
    """Every corpus file a full `check` reads, binaries and PDBs, under the
    folder `corpus_dir` resolves; the gate keys the golden step by them."""
    return [p for t in selected([]) for p in (t.binary, t.pdb) if p]


def tally(folder: Path, total: int, compared: int, skipped: list[str], refused: list[str]) -> str:
    """The last line of a `check`: how many of the `total` binaries it
    compared, and either that `folder` holds no corpus or which tags it
    skipped and which it refused over their PDB."""
    line = f"{TALLY}{compared} of {total} binaries"
    if not folder.is_dir():
        return f"{line} (no corpus at {folder})"
    pairs = (("skipped", skipped), ("failed", refused))
    why = [f"{word} {', '.join(tags)}" for word, tags in pairs if tags]
    return f"{line} ({'; '.join(why)})" if why else line


def record(exe: str, args: list[str]) -> int:
    """Writes the baseline (and with --full the texts) from a fresh index,
    once every selected binary's PDB is checked; a refusal writes nothing."""
    path = Path(option(args, "--baseline") or BASELINE)
    full = option(args, "--full")
    rows = read_baseline(path)
    targets = []
    for target in selected(args):
        if target.binary.is_file():
            targets.append(target)
        else:
            print(f"[skip] {target.tag}: no {target.binary}")
    refusals = [r for r in (refusal(exe, t) for t in targets) if r]
    if refusals:
        print("\n".join(refusals))
        print(f"baseline not written: {path}")
        return 1
    for target in targets:
        records = index(exe, target)
        pdb = sha256(target.pdb) if target.pdb else None
        funcs = {e: text_hash(t) for e, _, t in records}
        rows[target.tag] = Row(sha256(target.binary), pdb, funcs)
        if full:
            out = Path(full) / target.tag
            out.mkdir(parents=True, exist_ok=True)
            for e, _, t in records:
                (out / f"{e:x}.c").write_text(t, encoding="utf-8", newline="\n")
        used = f"{target.pdb.name} applied" if target.pdb else "no pdb"
        print(f"[ok  ] {target.tag}: {len(records)} functions, {used}", flush=True)
    write_baseline(path, rows)
    print(f"baseline written: {path}")
    return 0


def check(exe: str, args: list[str]) -> int:
    """Compares a fresh index with the baseline; 1 when there is no baseline
    file, a function changed or a PDB is not the one the baseline recorded,
    else `SKIPPED` when a binary was skipped, else 0."""
    path = Path(option(args, "--baseline") or BASELINE)
    if not path.is_file():
        print(f"[FAIL] no baseline at {path}; `golden.py record` writes one")
        return 1
    base = read_baseline(path)
    full = option(args, "--full")
    allow = read_allow(option(args, "--allow"))
    quiet = "--quiet" in args
    failed = 0
    targets = selected(args)
    skipped: list[str] = []
    refused: list[str] = []
    compared = 0
    for target in targets:
        tag, binary = target.tag, target.binary
        if not binary.is_file():
            print(f"[skip] {tag}: no {binary}")
            skipped.append(tag)
            continue
        if tag not in base:
            print(f"[skip] {tag}: not in the baseline")
            skipped.append(tag)
            continue
        row = base[tag]
        want = row.funcs
        if sha256(binary) != row.binary:
            print(f"[skip] {tag}: {binary} is not the binary the baseline recorded")
            skipped.append(tag)
            continue
        problem = pdb_problem(exe, target, row.pdb)
        if problem:
            failed += 1
            refused.append(tag)
            print(problem)
            continue
        compared += 1
        records = index(exe, target)
        got = {e: text_hash(t) for e, _, t in records}
        texts = {e: (n, t) for e, n, t in records}
        changed = sorted(e for e in got.keys() & want.keys() if got[e] != want[e])
        added = sorted(got.keys() - want.keys())
        gone = sorted(want.keys() - got.keys())
        moved = [e for e in changed + added + gone if (tag, e) not in allow]
        allowed = len(changed) + len(added) + len(gone) - len(moved)
        if not moved:
            note = f", {allowed} allowed change(s)" if allowed else ""
            print(f"[ok  ] {tag}: identical over {len(got)} functions{note}")
            continue
        failed += 1
        print(
            f"[FAIL] {tag}: {len(changed)} changed, {len(added)} new, {len(gone)} gone "
            f"of {len(want)}" + (f", {allowed} allowed" if allowed else "")
        )
        for e in moved:
            kind = "changed" if e in changed else "new" if e in added else "gone"
            name = texts.get(e, ("", ""))[0]
            print(f"  {kind}\t{tag}\t{e:x}\t{name}")
            old = Path(full) / tag / f"{e:x}.c" if full else None
            if quiet or kind != "changed" or old is None or not old.is_file():
                continue
            diff = difflib.unified_diff(
                old.read_text(encoding="utf-8").splitlines(),
                texts[e][1].splitlines(),
                f"baseline/{e:x}",
                f"now/{e:x}",
                lineterm="",
            )
            print("\n".join(f"    {d}" for d in diff))
    print(tally(corpus_dir(), len(targets), compared, skipped, refused))
    return 1 if failed else SKIPPED if skipped else 0


def show(exe: str, args: list[str]) -> int:
    """Prints one function's current text."""
    tag, entry = args[0], int(args[1], 16)
    for target in selected([]):
        if target.tag == tag:
            if not target.binary.is_file():
                print(f"no {target.binary}")
                return 1
            problem = refusal(exe, target)
            if problem:
                print(problem)
                return 1
            for e, _, text in index(exe, target):
                if e == entry:
                    print(text, end="")
                    return 0
            print(f"no function at {entry:#x} in {tag}")
            return 1
    print(f"no corpus binary {tag}")
    return 1


def main(argv: list[str]) -> int:
    args = argv[1:]
    if len(args) < 2 or args[0] not in {"record", "check", "show"}:
        print(__doc__)
        return 2
    command, exe, rest = args[0], os.path.abspath(args[1]), args[2:]
    return {"record": record, "check": check, "show": show}[command](exe, rest)


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
