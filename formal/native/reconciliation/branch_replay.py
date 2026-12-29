#!/usr/bin/env python3
"""Replay the integrated branch and memory projections from a checked source bundle."""
import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from . import branch_helpers as helpers, memory_calls
else:
    import branch_helpers as helpers
    import memory_calls

check, read, digest = helpers.check, helpers.read, helpers.digest
BRANCHES = "036f49aa0b9d49d53930406a70b496b978c84c6548786d63b75fa657354be253"


def inputs(folder):
    base, full, requests = helpers.inputs(folder)
    old = json.loads(read(folder/"all-reports.json", 8 << 20, "bad reports"))
    check(old.keys() == full.keys(), "unexpected module list")
    helpers.bodies.verify(old, base)
    arm = folder/"arm64"
    memory = memory_calls.extension(
        read(arm/"memory"/"memory-calls.json", 2 << 20, "bad memory input"), full)
    prior = json.loads(read(arm/"memory"/"memory-reports.json", 1 << 20, "bad memory reports"))
    raw = read(arm/"branches.json", 1 << 20, "missing branch report")
    check(digest(raw) == BRANCHES, "changed branch report")
    report = json.loads(raw)
    helpers.verify_probe(report["probes"])
    extra = helpers.verify_models(report["models"])
    check(extra == report["sources"], "changed branch module")
    helpers.verify_extension(report["reports"], prior)
    check(len(report["controls"]) == 15 and report["controls"][-1] == "false-identity",
          "missing negative controls")
    check(len(json.loads(helpers.trials("scenarios", requests))) == 1308, "unexpected branch cases")
    files = full | memory | extra
    check(len(files) == 827 and files.keys() - helpers.bodies.trajectory.closure(
        files, "BranchExecution").keys() == {"MemoryCallsControls"}, "combined dependency closure")
    return base, full, memory, extra, report


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--bundle", type=Path, required=True)
    p.add_argument("--lean-bin", type=Path)
    p.add_argument("--jobs", type=int, default=1, choices=range(1, 21))
    p.add_argument("--trusted-objects", type=Path, help="already checked local 809-module cache")
    p.add_argument("--sources-only", action="store_true", help="skip Lean replay")
    args = p.parse_args()
    if not args.lean_bin and not args.sources_only:
        p.error("supply --lean-bin for replay")
    base, full, memory, extra, report = inputs(args.bundle)
    print("Authenticated 827 source modules and their reports.", flush=True)
    if args.sources_only:
        print("Skipped kernel replay (--sources-only).")
        return
    lean = args.lean_bin.resolve(strict=True)
    check(subprocess.check_output([lean/"lean", "--version"], text=True).startswith(
        "Lean (version 4.30.0,"), "requires Lean 4.30.0")
    args.controls = True
    with TemporaryDirectory(prefix="branch-proof-") as temp:
        logs = helpers.qualify(base, full, memory, extra, lean, args, Path(temp).resolve())
    check(logs == report["reports"], "changed proof reports")
    print("Checked 27 branch conclusions, 48 memory conclusions and the false equality control.")


if __name__ == "__main__":
    main()
