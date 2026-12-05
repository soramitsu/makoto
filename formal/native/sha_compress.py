"""Prove the linked SHA-256/512 compression functions at every schedule and round cutpoint."""

import argparse
import json
import os
from pathlib import Path
import subprocess

from macho import Image, require
from sha_arm import checkpoints as native
from sha_core import checkpoints as source
from sha_terms import Equations

FORMAL = Path(__file__).resolve().parents[1] / "lean"


def run(img, core, out):
    result = []
    module = [
        "import Lean\nimport Std.Tactic.BVDecide",
        "theorem shaChoice {w} (a b c : BitVec w) : (a &&& b) ||| (c &&& (~~~a)) = (a &&& b) ^^^ ((~~~a) &&& c) := by\n"
        "  ext i hi; simp [BitVec.getElem_or, BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_not]; cases a[i] <;> simp",
        "theorem shaMajor {w} (a b c : BitVec w) : ((b ^^^ c) &&& a) ^^^ (b &&& c) = ((a &&& b) ^^^ (a &&& c)) ^^^ (b &&& c) := by\n"
        "  ext i hi; simp [BitVec.getElem_xor, BitVec.getElem_and]; cases a[i] <;> simp",
        "theorem shaMajorR {w} (a b c : BitVec w) : (a &&& (b ^^^ c)) ^^^ (b &&& c) = ((a &&& b) ^^^ (a &&& c)) ^^^ (b &&& c) := by\n"
        "  rw [BitVec.and_comm a (b ^^^ c), shaMajor]",
        "set_option linter.unusedSimpArgs false",
        "set_option maxHeartbeats 2000000",
    ]
    module.append((Path(__file__).parent / "core_axioms.lean.inc").read_text())
    for fid, (addr, bytes_) in img.core_entries(core).items():
        f = core["fns"][fid]
        name = f["name"]
        bits = {"sha2": 32, "sha512": 64}.get(name["module"])
        if not bits or name["name"] != "compress":
            continue
        seen = set()
        eq = Equations(bits)
        checks = 0
        for (left, ls), (right, rs) in zip(
            source(core, fid, bits), native(img, addr, bytes_, bits, seen), strict=True
        ):
            require(left == right, "schedule or round index mismatch")
            for a, b in zip(ls, rs, strict=True):
                eq.prove(a, b)
            checks += 1
        require(len(seen) * 4 == len(bytes_), "unaccounted compression machine word")
        module.extend(eq.module())
        module.extend(f"run_cmd checkCoreAxioms `step{bits}_{n} false" for n in eq.forms.values())
        result.append(
            {
                "name": name["module"] + "::compress",
                "reachable_words": len(seen),
                "cutpoints": checks,
                "universal_equations": len(eq.forms),
                "domain": "any state and message block, valid disjoint fixed-array loans",
            }
        )
    require(len(result) == 2, "missing compression entry")
    out.mkdir(parents=True, exist_ok=True)
    path = out / "Compression.lean"
    path.write_text("\n".join(module) + "\n")
    env = dict(os.environ, LEAN_PATH=str(out))
    subprocess.run(
        ["lean", "-DwarningAsError=true", "-R", out, "-o", path.with_suffix(".olean"), path],
        cwd=FORMAL,
        env=env,
        check=True,
    )
    subprocess.run(["leanchecker", "Compression"], cwd=FORMAL, env=env, check=True)
    return result


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("image", type=Path)
    p.add_argument("core", type=Path)
    p.add_argument("out", type=Path)
    a = p.parse_args()
    print(json.dumps(run(Image(a.image), json.loads(a.core.read_bytes()), a.out.resolve())))
