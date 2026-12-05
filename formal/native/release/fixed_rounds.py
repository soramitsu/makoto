"""Prove exact entry-to-RET bounds for the linked SHA-256 and SHA-512 compression functions."""

import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import signed, words
from macho import Image, require
from norito import sha, write_json
from release.control_bounds import lean_module


def run(image, core, out, *, modules=("sha2", "sha512")):
    out = out.resolve()
    out.mkdir(exist_ok=True, parents=True)
    lean_module(out, "FixedRounds", (HERE / "FixedRounds.lean.inc").read_text())
    rounds = {"sha2": (48, 64), "sha512": (128, 64, 80)}
    require(bool(modules) and set(modules) <= rounds.keys(), "unknown SHA compressor")
    reports = {}
    for fid, (pc, raw) in image.core_entries(core).items():
        fn = core["fns"][fid]["name"]
        if fn["name"] != "compress" or fn["module"] not in modules:
            continue
        name = fn["module"]
        code = words(raw)
        branches = [(i, signed((w >> 5) % 2**19, 19)) for i, w in enumerate(code)
                    if w & 0xff00001f == 0x54000001]
        require(len(branches) == len(rounds[name]) and all(d < 0 for _, d in branches),
                "compression control skeleton changed")
        # This is a candidate instruction count. The kernel checks it by abstract execution.
        count = len(code) + sum((1-d)*(n-1) for (_, d), n in zip(branches, rounds[name]))
        branch = branches[0][0]
        mutant = code.copy()
        mutant[branch] &= ~(0x7ffff << 5)
        module = "Compressor" + name.capitalize()
        source = f"""import FixedRounds
open Norito.Native.FixedRounds
namespace {module}
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def machineWords : List Nat := {code}
def machine : Array Op := (lift machineWords).getD #[]
def unknownEntry : Abs := ⟨none,none,none⟩
theorem exactCount : checked machine {count} 0 unknownEntry = true := by decide +kernel
theorem allInputs (initial : Concrete) (oracle : Nat → Nat × Nat) :
    returns machine oracle {count} 0 initial = true :=
  sound machine oracle {count} 0 unknownEntry initial (by simp [unknownEntry,CoversRegs,Covers]) exactCount

-- Turn the first B.NE into a branch to its own PC. Show the changed machine
-- reaches the branch with Z clear and then cannot return under any data effects.
def mutated : Array Op := (lift {mutant}).getD #[]
theorem mutatedBranch : mutated[{branch}]? = some (.bne {branch}) := by decide +kernel
def walk : Nat → (Nat × Concrete) → Option (Nat × Concrete)
  | 0, s => some s
  | n+1, (p,s) => do
    let o ← mutated[p]?
    guard (o != .ret)
    walk n (concreteStep o p s (0,0))
theorem reached : ((walk {branch} (0,⟨0,0,false⟩)).map (fun (p,s) => (p,s.z))) =
    some ({branch},false) := by decide +kernel
theorem stuck (s : Concrete) (z : s.z = false) (oracle : Nat → Nat × Nat) (fuel : Nat) :
    returns mutated oracle fuel {branch} s = false := by
  induction fuel with
  | zero => rfl
  | succ n ih => simpa [returns, mutatedBranch, concreteStep, z] using ih
end {module}
"""
        lean_module(out, module, source)
        reports[name+"::compress"] = {
            "pc": pc, "distinct_words": len(code), "instructions_including_ret": count,
            "machine_sha256": sha(raw), "proof_sha256": sha(source.encode()),
            "nonterminating_mutated_backedge": pc+4*branch,
        }
    require(reports.keys() == {name + "::compress" for name in modules}, "incomplete compressor progress proofs")
    result = {"image_sha256": sha(image.data), "entries": reports,
              "model_sha256": sha((out/"FixedRounds.lean").read_bytes()),
              "domain": "valid block, state and stack memory, normal ARM64 execution and valid return address",
              "projection": "every instruction from entry through RET; data writes to the control registers may yield arbitrary values"}
    write_json(out/"fixed-rounds.json", result)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("image","core","out"):
        parser.add_argument(key, type=Path)
    args = parser.parse_args()
    checked = run(Image(args.image), json.loads(args.core.read_bytes()), args.out)
    for name,row in checked["entries"].items():
        print(name, row["instructions_including_ret"], "instructions")
