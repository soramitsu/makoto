#!/usr/bin/env python3
"""Check CountTrace mutations with a fresh local count_verify.py output tree.

Supply trusted local builds only. Lean imports compiled modules from --proof.
Never point it at a downloaded archive.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


CONTROLS = (
    ("late writeback", "pc == 284", "pc == 285", "entry"),
    ("missed restore", "pc == 290", "pc == 289", "entry"),
    ("repeated restore MOV", "pc == 290", "pc == 291", "entry"),
    ("skipped count read", "fast then 66 else 120", "fast then 67 else 120", "row"),
    ("reversed CCMP HS", "x ≤ y ∧ z = w", "y ≤ x ∧ z = w", "row"),
)


def check(proof, lean_bin):
    grouped, count = proof / "grouped-proof", proof / "count-proof"
    source = Path(__file__).with_name("CountTrace.lean").read_text()
    if source != (count / "CountTrace.lean").read_text():
        raise ValueError("rebuild --proof with the current CountTrace.lean")
    for path in (grouped / "GroupedWriteback.olean", count / "CountStores.olean"):
        if not path.is_file():
            raise ValueError(f"missing local proof dependency {path}")

    # Stop immediately after the relevant projection to avoid cascading errors.
    entry = source.index("\ntheorem rowProjection ")
    row = source.index("\nvariable {m : Memory}", entry)
    targets = {"entry": source[:entry].rstrip(), "row": source[:row].rstrip()}
    with TemporaryDirectory(prefix="count-trace-") as tmp:
        path = Path(tmp) / "TraceTest.lean"

        def run(body):
            path.write_text(body + "\nend NiuePay.A64.Count.Trace\n")
            return subprocess.run([lean_bin / "lean", "-j1", "-s65536", "--json", path.name],
                                  cwd=tmp, text=True, capture_output=True,
                                  env={"LEAN_PATH": os.pathsep.join(map(str, (grouped, count)))})

        baseline = run(targets["row"])
        if baseline.returncode or baseline.stdout or baseline.stderr:
            raise ValueError("unmodified projections failed: " + baseline.stdout + baseline.stderr)
        for label, old, new, target in CONTROLS:
            body = targets[target]
            if body.count(old) != 1 or not body.endswith("rfl"):
                raise ValueError(f"stale mutation site for {label}")
            result = run(body.replace(old, new))
            if result.returncode != 1 or result.stderr:
                raise ValueError(f"{label}: expected Lean rejection, got {result}")
            # Require one diagnostic at the final rfl, including the expected goal.
            error = json.loads(result.stdout)
            lines = body.splitlines()
            pos = {"line": len(lines), "column": len(lines[-1]) - 3}
            if not (error["fileName"] == path.name and error["severity"] == "error"
                    and error["pos"] == pos and error["data"].startswith("Tactic `rfl` failed:")
                    and f"⊢ {target}Path " in error["data"]
                    and "is not definitionally equal" in error["data"]):
                raise ValueError(f"{label}: unexpected Lean diagnostic {error}")
            print(f"Rejected {label} in {target}Projection", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--proof", type=Path, required=True)
    parser.add_argument("--lean-bin", type=Path, required=True)
    args = parser.parse_args()
    check(args.proof.resolve(), args.lean_bin.resolve())
