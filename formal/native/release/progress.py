"""Prove instruction-step bounds for the three native Norito width computations."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core_verify import FORMAL
from flow import words
from macho import Image, require


def run(image, core, out):
    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    entries = image.core_entries(core)
    expected = {"varint_width": "plain", "prefix_width": "selected", "length_size": "selected"}
    lines = [
        "import Lean",
        "set_option maxRecDepth 16384",
        "set_option maxHeartbeats 1600000",
        (HERE / "progress.lean.inc").read_text(),
        "open Norito.Release.Progress",
    ]
    rows = {}
    for fid, (address, raw) in entries.items():
        fn = core["fns"][fid]["name"]
        name = fn["name"]
        if fn["module"] != "payload" or name not in expected:
            continue
        model = expected[name]
        value = 0 if model == "plain" else 1
        code = words(raw)
        symbol = "words" + str(fid)
        lines.extend([
            f"def {symbol} : List Nat := {code}",
            f"theorem decode{fid} : decodeAll {symbol} = some {model} := by decide +kernel",
            f"theorem progresses{fid} (regs : Regs) (lo : Bool) (hv : regs {value} < 2^64) :",
            f"    ((decodeAll {symbol}).map (fun p => returnsIn p 41 0 regs lo)) = some true := by",
            f"  rw [decode{fid}]; exact congrArg some ({model}_progress regs lo hv)",
            f"theorem tight{fid} : ((decodeAll {symbol}).map (fun p =>",
            "    returnsIn p 40 0 (fun _ => 2^64-1) false)) = some false := by decide +kernel",
        ])
        if model == "plain":
            # Set imm19=0 in the actual CBNZ. For the example value the tested
            # register remains nonzero at this self-edge, for every future step.
            index, = [i for i, w in enumerate(code) if w & 0xFF000000 == 0xB5000000]
            mutation = code.copy()
            mutation[index] &= ~(0x7FFFF << 5)
            lines.extend([
                f"def mutatedWords : List Nat := {mutation}",
                "def stuck := plain.set 7 (.cbnz64 9 7)",
                "theorem decode_mutation : decodeAll mutatedWords = some stuck := by decide +kernel",
                "theorem mutation_refutes_bound : (decodeAll mutatedWords).map (fun p =>",
                "    returnsIn p 41 0 (fun _ => 16384) false) = some false := by decide +kernel",
                "theorem mutation_stays_at_backedge (fuel : Nat) (r : Regs) (lo : Bool) (nz : r 9 ≠ 0) :",
                "    returnsIn stuck fuel 7 r lo = false := self_branch_stuck stuck 7 9 r lo (by decide +kernel) nz fuel",
            ])
        rows["payload::" + name] = {
            "address": address,
            "machine_sha256": hashlib.sha256(raw).hexdigest(),
            "max_instructions_including_ret": 41,
            "bound_attained": True,
        }
    require(set(rows) == {"payload::" + n for n in expected}, "incomplete release loop-progress inputs")
    source = out / "ReleaseProgress.lean"
    source.write_text("\n".join(lines) + "\n")
    env = dict(os.environ, LEAN_PATH=str(out))
    subprocess.run(
        ["lean", "-j1", "-DwarningAsError=true", "-R", out, "-o", source.with_suffix(".olean"), source],
        cwd=FORMAL, env=env, check=True,
    )
    subprocess.run(["leanchecker", "ReleaseProgress"], cwd=FORMAL, env=env, check=True)
    report = {
        "image_sha256": hashlib.sha256(image.data).hexdigest(),
        "obligation_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
        "entries": rows,
        "mutation": "CBNZ self-edge violates the 41-instruction bound at input 16384",
    }
    (out / "progress.json").write_text(json.dumps(report, indent=2) + "\n")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--object", type=Path, required=True)
    parser.add_argument("--core", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    run(Image(args.object), json.loads(args.core.read_bytes()), args.out)
