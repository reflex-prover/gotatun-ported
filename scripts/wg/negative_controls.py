#!/usr/bin/env python3
"""Mutate copies of the case. A compiler error, timeout or failed baseline never counts.

With --evidence FILE, also write each change and Verus's whole output to FILE.
With --jobs N, N copies of the case are mutated side by side. Every control still runs, each on a copy that no other
control is using, and the output is in the order of the list."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import io
import json
import os
import queue
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from controls import CASES

CASE = Path(__file__).resolve().parents[2]
# The reflex checkout this repository is mounted in (scripts/wg/reflex.sh).
REFLEX = Path(os.environ.get("REFLEX_ROOT") or subprocess.run(
    ["git", "-C", str(CASE), "rev-parse", "--show-superproject-working-tree"],
    text=True, stdout=subprocess.PIPE, check=True).stdout.strip() or "/nonexistent")
MOUNT = "cases/gotatun-ported"
VERUS = os.environ.get("VERUS_BIN", "verus")
P = "ports/wg/"
EXPECTED = Path(__file__).parent / "expected.json"


def verify(path, module=None):
    cmd = [VERUS, "--cfg", "vstd_hash_wf", "--crate-type=lib", f"{MOUNT}/src/wg_harness.rs"]
    if module:
        cmd.extend(["--verify-only-module", "ports::wg::" + module])
    return subprocess.run(cmd, cwd=path, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, timeout=7200, env={**os.environ, "VTIMEOUT": "900"})


def gates(case):
    """The gate that reads the text (scripts/wg/gates.py), on the changed copy."""
    return subprocess.run([sys.executable, str(Path(__file__).with_name("gates.py")), "--src", str(case)], text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, timeout=600)


def state(path):
    """The commit at path, and a hash of the files that differ from it (scripts/wg/reflex.sh)."""
    git = lambda *a: subprocess.run(["git", "-C", str(path), *a], text=True, stdout=subprocess.PIPE,
                                    check=True).stdout
    head = git("rev-parse", "HEAD").strip()
    dirty = sorted(line[3:] for line in git("status", "--porcelain", "--untracked-files=all",
                                            "--ignore-submodules=all").splitlines())
    if not dirty:
        return head
    content = b"".join((path / f).read_bytes() for f in dirty if (path / f).is_file())
    return f"{head} plus {len(dirty)} changed files, content {hashlib.sha256(content).hexdigest()[:16]}"


def copy_case(root):
    """The files Verus reads, under `root`; returns the copy's src."""
    if not (REFLEX / "src/protocol/ghost_log_core.rs").is_file():
        raise SystemExit("Run inside a reflex checkout (scripts/wg/reflex.sh)")
    framework = root / "src/protocol"
    framework.mkdir(parents=True)
    for name in ("core", "handle", "io", "local", "node"):
        shutil.copy(REFLEX / f"src/protocol/ghost_log_{name}.rs", framework)
    case = root / MOUNT / "src"
    (case / "protocol").mkdir(parents=True)
    shutil.copy(CASE / "src/wg_harness.rs", case)
    shutil.copytree(CASE / "src/protocol/WireGuard", case / "protocol/WireGuard")
    shutil.copytree(CASE / "src/ports/wg", case / "ports/wg")
    return case


def run(root, case, label, edits, how, evidence=None):
    """Keep every primary error, its exact location in the mutant, and its source line."""
    originals = {}
    for file, old, new in edits:
        source = case / file
        current = source.read_text()
        originals.setdefault(source, current)
        if current.count(old) != 1:
            raise SystemExit(f"{label}: stale mutation site in {file}")
        source.write_text(current.replace(old, new))
    module = None
    if how is None and len({e[0] for e in edits}) == 1 and edits[0][0].startswith(P):
        module = edits[0][0].removeprefix(P).removesuffix(".rs").removesuffix("/mod").replace("/", "::")
    elif how and how.startswith("in "):
        module = how[3:]
    result = gates(case) if how == "gate" else verify(root, module)
    changed = {str(source.relative_to(case)): source.read_text().split("\n") for source in originals}
    for source, text in originals.items():
        source.write_text(text)
    out = result.stdout
    if evidence:
        evidence.write(f"\n=== {label}\n" + ("(read by gates.py, not verified)\n" if how == "gate" else f"(verified only ports::wg::{module})\n" if module else ""))
        for file, old, new in edits:
            evidence.write(f"--- src/{file}\n-{old}\n+{new}\n")
        evidence.write(f"exit {result.returncode}\n{out}")
    if "resource limit" in out or "timed out" in out or "error[" in out:
        raise SystemExit(f"{label}: not a proof outcome\n{out}")
    summary = re.search(r"^gates: .*, (\d+) errors$" if how == "gate" else r"verification results:: \d+ verified, (\d+) errors?", out, re.M)
    if not summary:
        raise SystemExit(f"{label}: no verification result\n{out}")
    found = []
    pattern = r"^error: (.*)\n\s*--> " + re.escape(MOUNT) + r"/src/(\S+?):(\d+)(:\d+)?$"
    for kind, file, line, column in re.findall(pattern, out, re.M):
        text = changed.get(file) or (case / file).read_text().split("\n")
        found.append((f"{file}:{line}{column}", kind, text[int(line) - 1].strip()))
    if len(found) != len(re.findall(r"^error: (?!aborting due to )", out, re.M)):
        raise SystemExit(f"{label}: unrecognized diagnostic\n{out}")
    if (result.returncode != 0) != (int(summary.group(1)) > 0):
        raise SystemExit(f"{label}: exit {result.returncode} with {summary.group(0)}\n{out}")
    if how == "gate":  # it prints no source; what it says is the error
        out += "\n".join(text for _, _, text in found)
        module = "the text"
    return int(summary.group(1)), sorted(found), out, module


def printed(text, out):
    """Whether Verus shows the line `text`. It replaces the start or the end of a long one with `...`."""
    shown = re.findall(r"^\s*\d+\s*\| ?[/|]?(.*\.\.\..*)$", out, re.M)
    parts = [p.strip() for line in shown for p in line.split("...")]
    return text in out or any(len(p) >= 40 and p in text for p in parts)


def one(root, case, control, expected):
    """Run one control on its own copy: (kind, the line to print, the evidence)."""
    label, edits, how = control
    evidence = io.StringIO()
    try:
        errors, found, out, module = run(root, case, label, edits, how, evidence)
        want = [tuple(x) for x in expected[label]["at"]]
        if errors != expected[label]["errors"] or found != want or any(text and not printed(text, out) for _, _, text in want):
            raise SystemExit(f"{label}: expected {expected[label]}, got {errors} at {found}\n{out}")
        if how == "ok":
            if errors:
                raise SystemExit(f"{label}: expected to verify")
            return "accepted", f"accepted: {label}", evidence.getvalue()
        if not errors or not found:
            raise SystemExit(f"{label}: expected to be rejected")
        where = ", ".join(f"{site} {kind} `{t[:70]}`" for site, kind, t in found)
        return "rejected", f"rejected: {label} ({errors} errors" + (" by gates.py" if how == "gate" else f" in ports::wg::{module}" if module else "") + f": {where})", evidence.getvalue()
    except (SystemExit, subprocess.TimeoutExpired) as e:
        return "failed", f"FAILED: {label}: {e}", evidence.getvalue()


def main():
    args = argparse.ArgumentParser()
    args.add_argument("--evidence")
    args.add_argument("--jobs", type=int, default=1)
    args = args.parse_args()
    expected = json.loads(EXPECTED.read_text())
    labels = [c[0] for c in CASES]
    if sorted(labels) != sorted(expected) or len(set(labels)) != len(labels):
        raise SystemExit("controls.py and expected.json name different controls: " + str(set(labels) ^ set(expected)))
    version = subprocess.run([VERUS, "--version"], text=True, stdout=subprocess.PIPE).stdout.strip()
    header = f"{version}\nreflex {state(REFLEX)}\ncase {state(CASE)}"
    print(header, flush=True)
    evidence = open(args.evidence, "w") if args.evidence else None
    if evidence:
        evidence.write(header + "\n")
    with tempfile.TemporaryDirectory(prefix="wg-controls-") as scratch:
        copies = queue.SimpleQueue()
        for i in range(max(1, args.jobs)):
            root = Path(scratch) / str(i)
            root.mkdir()
            copies.put((root, copy_case(root)))

        def task(control):
            root, case = copies.get()
            try:
                return one(root, case, control, expected)
            finally:
                copies.put((root, case))

        # The unmodified copy must verify, or no control means anything.
        root, case = copies.get()
        baseline = verify(root)
        copies.put((root, case))
        if baseline.returncode or " 0 errors" not in baseline.stdout:
            raise SystemExit("baseline failed\n" + baseline.stdout)
        root, case = copies.get()
        text = gates(case)
        copies.put((root, case))
        if text.returncode or not text.stdout.rstrip().endswith(", 0 errors"):
            raise SystemExit("baseline failed\n" + text.stdout)
        print(baseline.stdout.strip(), flush=True)
        print(text.stdout.strip(), flush=True)
        count = {"rejected": 0, "accepted": 0, "failed": 0}
        with ThreadPoolExecutor(max(1, args.jobs)) as pool:
            for kind, line, text in pool.map(task, CASES):
                count[kind] += 1
                print(line, flush=True)
                if evidence:
                    evidence.write(text)
        if sum(count.values()) != len(CASES):
            raise SystemExit("not every control ran")
        if count["failed"]:
            raise SystemExit(f"{count['failed']} controls failed")
        print(f"Rejected {count['rejected']} changes and accepted {count['accepted']}, as expected.")


if __name__ == "__main__":
    main()
