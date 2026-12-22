#!/usr/bin/env python3
"""Recheck the internal depth bound against the certified top-level programs."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

MODULES = {
    "TopControl": "c7c2545bb918936690116668d8c19f2b3fd396351c6578c357a8312e65bda0aa",
    "TopWrappers": "106666beab0ca0f086e3a4560b4e7f1104664261b5c06f56ccb1bd5d79b7f6c5",
    "TopPaths": "5cad3e79163d0d4dcdb626fdda8922c70f7bbe3f2f6731e0f542c246381a5c53",
    "TopRepair": "27b2460d240c58d7a7b06b493b0f785075379ea61a1c8de30804b0ce03f9ff98",
    "TopCorrected": "393f0d82a59a03290e8ce81e921be19b222721d851eeeaf25b96672b6fe06ace",
}
THEOREMS = [
    "source_ranked", "generated_ranked", "guarded_ranked", "corrected_ranked",
    "eval_smaller", "stabilize", "seven", "corrected_step", "six_short", "seven_sufficient",
]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--corrected", required=True, type=Path)
    parser.add_argument("--lean-bin", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    base = args.output.resolve()
    base.mkdir(parents=True, exist_ok=False)
    lean = args.lean_bin.resolve()
    env = dict(os.environ, LEAN_PATH=str(base), LEAN_NUM_THREADS="1")
    modules = dict(MODULES)
    here = Path(__file__).resolve().parent
    for name, pin in MODULES.items():
        raw = (args.corrected / (name + ".lean")).read_bytes()
        if sha256(raw).hexdigest() != pin:
            raise ValueError("unexpected module " + name)
        (base / (name + ".lean")).write_bytes(raw)
    raw = (here / "TopDepth.lean").read_bytes()
    modules["TopDepth"] = sha256(raw).hexdigest()
    (base / "TopDepth.lean").write_bytes(raw)
    shutil.copyfile(here / "top_depth.py", base / "top_depth.py")
    commands = []
    flags = ["lean", "-j1", "-s262144", "-M3000", "-DwarningAsError=true"]

    def execute(cmd):
        result = subprocess.run([str(lean / cmd[0]), *cmd[1:]], cwd=base, env=env,
                                text=True, stderr=subprocess.STDOUT, stdout=subprocess.PIPE)
        commands.append({"command": cmd, "status": result.returncode, "output": result.stdout})
        (base / "lean.json").write_text(json.dumps(commands, indent=2)+"\n")
        if result.returncode:
            raise ValueError("failed " + cmd[-1] + "\n" + result.stdout[:1000])
        return result.stdout

    for name in modules:
        execute([*flags, "-o", name + ".olean", name + ".lean"])
        execute(["leanchecker", name])
    names = ["NiuePay.TopControl." + thm for thm in THEOREMS]
    (base / "DepthAxioms.lean").write_text(
        "import TopDepth\n" + "".join("#print axioms " + name + "\n" for name in names))
    ledger = {}
    for line in execute([*flags, "DepthAxioms.lean"]).splitlines():
        m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])", line)
        if m is None or m[1] in ledger:
            raise ValueError("unexpected proof output " + line)
        ledger[m[1]] = m[2].split(", ") if m[2] else []
        if not set(ledger[m[1]]) <= {"propext", "Quot.sound", "Classical.choice"}:
            raise ValueError("unexpected axiom " + line)
    if list(ledger) != names:
        raise ValueError("missing proof check")
    for name in modules:
        (base / (name + ".olean")).unlink()
    result = {"modules": modules, "axioms": ledger, "max_internal_depth": 7}
    (base / "report.json").write_text(json.dumps(result, indent=2) + "\n")
    print("All four programs ranked, seven internal levels sufficient. Six fail on haltLater.")


if __name__ == "__main__":
    main()

