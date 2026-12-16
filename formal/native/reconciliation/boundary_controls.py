#!/usr/bin/env python3
"""Check that concrete mistakes break the corresponding Lean theorems.

Supply a trusted local build. The archived proof directory is used
only for a byte comparison. Mutations use disposable source files.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from . import boundary_verify as audit, caller_archive
else:
    import boundary_verify as audit
    import caller_archive

require = audit.require
EDITS = (
    ("BoundaryReserve", "dropOrder", "omitted flags release",
     "(List.range 8).filter", "(List.range 7).filter", "Tactic `decide`"),
    ("BoundaryImage", "matched", "changed refusal branch",
     "branch 214 259 2", "branch 214 259 3", "Tactic `decide`"),
    ("BoundaryControl", "guards", "allowed full refusal",
     "x0.toNat ≥ x28.toNat", "x0.toNat > x28.toNat", "unsolved goals"),
    ("BoundaryLoop", "lockstep", "skipped producer index",
     "pushes c n.toNat lo n", "pushes c n.toNat (lo+1) n", "Tactic `rewrite` failed"),
)


def exercise(build, lean_bin):
    env = dict(os.environ, LEAN_PATH=str(build.resolve()))
    rejected = []
    with TemporaryDirectory(prefix="boundary-controls-") as tmp:
        for module, theorem, label, original, replacement, diagnostic in EDITS:
            path = Path(tmp) / (module + ".lean")
            source = (build / path.name).read_text()
            start = source.index("theorem " + theorem + " ")
            prefix = source[:source.index("\n\n", start)]
            require(prefix.count(original) == 1, "missing or ambiguous edit " + label)
            ns = "NiuePay." + audit.PRINTS[module][0]
            path.write_text(prefix.replace(original, replacement) + "\nend " + ns + "\n")
            proc = subprocess.run([lean_bin.resolve() / "lean", "-j1", "-s65536", "--json",
                                   "-DautoImplicit=false", "-DwarningAsError=true", path.name],
                                  cwd=tmp, env=env, text=True, capture_output=True)
            errors = [m for line in proc.stdout.splitlines() if (m := json.loads(line))["severity"] == "error"]
            first, last = source.count("\n", 0, start)+1, len(prefix.splitlines())
            require(proc.returncode == 1 and errors and errors[0]["data"].startswith(diagnostic) and
                    all(m["fileName"] == path.name and first <= m["pos"]["line"] <= last for m in errors),
                    f"expected {label} to fail {theorem}: {(proc.stderr + proc.stdout)[:800]}")
            rejected.append(label)
    return rejected


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for key in ("archive", "rebuilt", "lean-bin"):
        p.add_argument("--" + key, type=Path, required=True)
    args = p.parse_args()
    caller_archive.compare_proofs(args.archive / "proof", args.rebuilt)
    print(json.dumps({"lean_changes": exercise(args.rebuilt, args.lean_bin)}, indent=2))
