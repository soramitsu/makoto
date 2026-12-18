#!/usr/bin/env python3
"""Check that altered producer semantics fail the intended Lean theorems.

Only the trusted local rebuild supplies imports. The archive is used for
a byte comparison. Each edit is applied to a disposable proof prefix.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from . import caller_archive, refill_verify as audit
else:
    import caller_archive
    import refill_verify as audit

require = audit.require
EDITS = (
    ("RefillImage", "matched", "shifted maintenance branch",
     "def billTarget := 143", "def billTarget := 144",
     "Tactic `decide` proved that the proposition", "bodyWords = assemble"),
    ("RefillReady", "scheduled", "misplaced final tariff",
     "(schedule s).stk 640 = 1000", "(schedule s).stk 648 = 1000",
     "Tactic `rfl` failed", ".stk 640 1000 648 = 1000"),
    ("RefillDraws", "number", "extra payment unit",
     "1 + (second s).1 % 3", "2 + (second s).1 % 3",
     "Application type mismatch", "(second s).fst % 3 + 1 = units s"),
    ("RefillSlot", "payLayout", "quantity in fee field",
     "setBytes t 56 8 f", "setBytes t 56 8 n",
     "Application type mismatch", "Encoding.slot (feeRow n f) (stale old) 7 = n"),
    ("RefillSlot", "billLayout", "reversed waiver subtraction",
     "setBytes t 104 8 (v-w)", "setBytes t 104 8 (w-v)",
     "Application type mismatch", "Encoding.slot (monthRow v w) (stale old) 13 = w - v"),
)


def exercise(build, lean_bin):
    env = dict(os.environ, LEAN_PATH=str(build.resolve()))
    rejected = []
    with TemporaryDirectory(prefix="refill-controls-") as tmp:
        for module, theorem, label, original, replacement, diagnostic, goal in EDITS:
            path = Path(tmp) / (module + ".lean")
            source = (build / path.name).read_text()
            start = source.index("\ntheorem " + theorem + " ") + 1
            prefix = source[:source.index("\n\n", start)]
            require(prefix.count(original) == 1, "missing or ambiguous edit " + label)
            ns, printed = audit.PRINTS[module]
            require(theorem in printed.split(), "unreported theorem " + theorem)
            path.write_text(prefix.replace(original, replacement) + "\nend NiuePay." + ns + "\n")
            proc = subprocess.run([lean_bin.resolve() / "lean", "-j1", "-s65536", "--json",
                                   "-DautoImplicit=false", "-DwarningAsError=true", path.name],
                                  cwd=tmp, env=env, text=True, capture_output=True)
            errors = [m for line in proc.stdout.splitlines() if (m := json.loads(line))["severity"] == "error"]
            first, last = source.count("\n", 0, start) + 1, len(prefix.splitlines())
            require(proc.returncode == 1 and len(errors) == 1 and errors[0]["fileName"] == path.name and
                    first <= errors[0]["pos"]["line"] <= errors[0]["endPos"]["line"] <= last and
                    errors[0]["data"].startswith(diagnostic) and goal in errors[0]["data"],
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
