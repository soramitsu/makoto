"""Replay the data-dependent return paths of the two linked disjoint slice copies."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import linkage, words
from macho import Image, require
from norito import sha, write_json
import text_copy
from release.control_bounds import lean_module


RUNNER = """open Norito.Release.Bounds Norito.Native.Flow
-- Count linked instructions through RET. The only allowed ABI call is returning memcpy.
def lengthToRet (read : Nat → Option Transfer) (taken : Nat → Bool) : Nat → Nat → Option Nat
  | 0, _ => none
  | n+1, pc => do
    match ← read pc with
    | .ret => return 1
    | .go d => return (← lengthToRet read taken n d) + 1
    | .choose a b => return (← lengthToRet read taken n (if taken pc then b else a)) + 1
    | _ => none
"""


def prove_copy(image, core, out, rules, full_source):
    out.mkdir(exist_ok=True, parents=True)
    checked = text_copy.run(image, core, out, full_source=full_source)
    pc, raw = image.core_entries(core)[checked["id"]]
    code = words(raw)
    imports, _ = linkage(image)
    memcpy, = [p for p, name in imports.items() if name == "_memcpy"]
    lines = ["import ControlBounds", "import CopyCandidate", "set_option linter.unusedVariables false",
             "set_option maxRecDepth 8192", "set_option maxHeartbeats 2000000", RUNNER,
             f"def raw : Array Nat := #[{','.join(map(str, code))}]",
             f"def entry : Nat := {pc}",
             f"def env : Env := ⟨#[],#[{memcpy}],#[],#[]⟩",
             "def readAt (body : Array Nat) (p : Nat) : Option Transfer := do",
             "  guard (entry ≤ p && (p-entry)%4 == 0)",
             "  decode env false entry (entry+4*body.size) p (← body[(p-entry)/4]?)"]
    lengths = {}
    for positive, label in ((False, "zero"), (True, "nonzero")):
        branches = []
        decls, goals, seen, _ = text_copy.trace(code, pc, imports, positive, full_source,
                                                branch_conditions=branches)
        require(branches and len(seen) <= len(code), "missing symbolic copy path")
        count = len(seen)
        choices = "false"
        for address, test, _ in reversed(branches):
            choices = f"(if p = {address} then decide ({test}) else {choices})"
        length = f"lengthToRet (readAt raw) (fun p => {choices}) {count} entry = some {count}"
        proof = [f"  have h := {label} out outLen atByte src srcLen n validOut validSrc within fits reads disjoint count"]
        names = [f"guard{i}" for i in range(len(branches))]
        if len(goals) > len(branches):
            parts = names + ["_"]
        else:
            parts = names
        if len(parts) == 1:
            proof += [f"  have {parts[0]} := h"]
        else:
            proof += ["  obtain ⟨" + ", ".join(parts) + "⟩ := h"]
        # Explicit decide reductions use the signed slice preconditions via CopyCandidate.
        # Keep all address tests until the kernel evaluates the actual words.
        # Two tests can express the same predicate. Both symbolic observations remain in the path proof.
        rewrites = [f"{'decide_eq_true' if taken else 'decide_eq_false'} {name}"
                    for name, (_, _, taken) in zip(names, branches)]
        rewrites = list(dict(((test, taken), rewrite) for (_, test, taken), rewrite in zip(branches, rewrites)).values())
        proof += ["  simp only [" + ", ".join(rewrites) + "]", "  decide +kernel"]
        lines.append(text_copy.theorem(label+"Returns", decls, [length], positive, proof="\n".join(proof)))
        lengths[label] = count
    lines += [f"example : lengthToRet (readAt (raw.set! 0 0x14000000)) (fun _ => false) {max(lengths.values())} entry = none := by decide +kernel",
              "#print axioms zeroReturns", "#print axioms nonzeroReturns"]
    module = out / "CopyProgress.lean"
    module.write_text("\n".join(lines) + "\n")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (out, rules, text_copy.FORMAL / ".lake/build/lib/lean"))))
    result = subprocess.run(["lean", "-DwarningAsError=true", "-R", out, "-o", module.with_suffix(".olean"), module],
                            env=env, cwd=text_copy.FORMAL, capture_output=True, text=True)
    (out / "copy-progress-lean.log").write_text(result.stdout + result.stderr)
    require(result.returncode == 0, f"copy Lean replay failed in {out}: {result.stdout}{result.stderr}")
    require("sorryAx" not in result.stdout and "Lean.ofReduceBool" not in result.stdout, "unexpected proof axiom")
    subprocess.run(["leanchecker", "CopyProgress"], env=env, cwd=text_copy.FORMAL, check=True)
    return checked["name"], {"pc": pc, "instruction_bound_including_ret": max(lengths.values()),
                             "counts_including_ret": lengths, "proof_sha256": sha(module.read_bytes()),
                             "symbolic_path_sha256": sha((out / "CopyCandidate.lean").read_bytes())}


def run(image, core, out):
    out = out.resolve()
    out.mkdir(exist_ok=True, parents=True)
    lean_module(out, "Flow", (HERE.parent / "Flow.lean").read_text())
    lean_module(out, "ControlBounds", (HERE / "ControlBounds.lean.inc").read_text())
    entries = dict(prove_copy(image, core, out / name, out, full)
                   for name, full in (("payload", True), ("text", False)))
    report = {"image_sha256": sha(image.data), "entries": entries,
              "domain": "source slice bounds, disjoint loans, valid ABI stack and returning Darwin memcpy",
              "unit": "linked ARM64 instructions from entry through RET, including BL to memcpy"}
    write_json(out / "copy-progress.json", report)
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("image", "core", "out"):
        parser.add_argument(key, type=Path)
    args = parser.parse_args()
    print(run(Image(args.image), json.loads(args.core.read_bytes()), args.out)["entries"])
