#!/usr/bin/env python3
"""Require semantic failures after editing the projection proofs.

Use a trusted local Lean rebuild for imports. The retained archive supplies
data for a byte comparison only. Each edit is made on a disposable source.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from . import seed_archive
else:
    import seed_archive

HERE = Path(__file__).resolve().parent
NS = "NiuePay.A64.Deferred.Capture.Projection"
require = seed_archive.require

# Each edit changes either a computation or the claim it is meant to prove.
PROOF_EDITS = (
    ("ProjectionLive", "directRows", "Tactic `rfl` failed", "reversed input",
     "rs.foldl (fun vs r", "rs.reverse.foldl (fun vs r"),
    ("ProjectionBuffer", "spareEq", "unsolved goals", "full buffer",
     "decide ((vs c).len < (vs c).cap)", "decide ((vs c).len ≤ (vs c).cap)"),
    ("ProjectionChunks", "covered", "Tactic `rfl` failed", "counted refused row",
     "out.totals,next,out.code", "out.totals,next+1,out.code"),
    ("ProjectionPrefix", "retry", "Tactic `rewrite` failed", "skipped retry",
     "rows.drop o.accepted", "rows.drop (o.accepted+1)"),
    ("ProjectionRead", "readTrace", "Type mismatch", "omitted read-ahead",
     "List.range (readEnd width rows.length o)", "List.range o.accepted"),
)


def proof_controls(root, rebuilt, lean_bin):
    """Check exactly one failure in each target theorem, with the expected cause."""
    seed_archive.prior.caller.compare_proofs(root / "proof", rebuilt)
    env = dict(os.environ, LEAN_PATH=str(rebuilt.resolve()))
    lean = lean_bin.resolve() / "lean"
    rejected = []
    with TemporaryDirectory(prefix="projection-lean-") as tmp:
        for module, theorem, reason, label, old, new in PROOF_EDITS:
            edited = Path(tmp) / (module + ".lean")
            original = (rebuilt / edited.name).read_bytes()
            require(original == (HERE / edited.name).read_bytes(), "different local source " + module)
            source = original.decode("utf-8")

            # Stop at the end of the theorem. Downstream diagnostics cannot
            # substitute for a failure of the intended proof.
            start = source.index("theorem " + theorem + " ")
            prefix = source[:source.index("\n\n", start)]
            require(prefix.count(old) == 1, "missing or ambiguous edit for " + theorem)
            first, last = source.count("\n", 0, start) + 1, len(prefix.splitlines())
            edited.write_text(prefix.replace(old, new) + f"\n#print axioms {theorem}\nend {NS}\n",
                              encoding="utf-8")
            result = subprocess.run(
                [lean, "-j1", "-s65536", "-DautoImplicit=false", "-DwarningAsError=true", "--json", edited.name],
                cwd=tmp, env=env, text=True, capture_output=True)
            messages = [json.loads(line) for line in result.stdout.splitlines()]
            errors = [m for m in messages if m["severity"] == "error"]
            failed = any(m["data"].startswith(f"'{NS}.{theorem}' depends on axioms:") and "sorryAx" in m["data"]
                         for m in messages if m["severity"] == "information")
            require(result.returncode == 1 and failed and len(errors) == 1
                    and errors[0]["fileName"] == edited.name
                    and first <= errors[0]["pos"]["line"] <= last and errors[0]["data"].startswith(reason),
                    f"expected {label} to fail {NS}.{theorem}: {(result.stderr + result.stdout)[:600]}")
            rejected.append(label)
    return rejected


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, required=True, help="extracted projection qualification")
    parser.add_argument("--rebuilt", type=Path, required=True, help="trusted local proof rebuild")
    parser.add_argument("--lean-bin", type=Path, required=True, help="Lean 4.30.0 binary directory")
    args = parser.parse_args()
    result = proof_controls(args.archive, args.rebuilt, args.lean_bin)
    print(json.dumps({"lean_changes": result}, indent=2))
