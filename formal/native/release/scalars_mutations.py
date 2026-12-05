"""Kernel-check concrete counterexamples to mutations of inlined release word and tag operations."""

import argparse
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from core_verify import FORMAL, equivalence
from flow import words
from macho import Image, require


def check(imagefile, corefile):
    core = json.loads(corefile.read_bytes())
    image = Image(imagefile)
    entries = image.core_entries(core)
    cases = [
        # STRB w3,[x8],#1 -> STRB wzr,[x8],#1 loses the written byte.
        ("write_word", 0x38001503, 0x3800151F, (1, 0, 1, 5), "fun _ => 0"),
        # SXTB -> UXTB changes sign extension of the high-bit input byte.
        ("read_signed", 0x13001D8E, 0x53001D8E, (1, 0, 1, 1), "fun _ => 128"),
        # LDRB w14,[x11],#1 -> #2 skips the second byte of a compact tag.
        (
            "read_tag", 0x3840156E, 0x3840256E, (3, 0, 2, 2),
            "fun i => if i == 0 then 129 else if i == 1 then 1 else 0",
        ),
    ]
    with tempfile.TemporaryDirectory(prefix="release-scalar-controls-") as tmp:
        stage = Path(tmp)
        env = dict(os.environ, LEAN_PATH=str(stage))
        for name, original, changed, arguments, memory in cases:
            (fid,) = [i for i in entries if core["fns"][i]["name"] == {"module": "payload", "name": name}]
            addr, body = entries[fid]
            code = words(body)
            require(code.count(original) == 1, f"ambiguous {name} mutation site")
            mutated = bytearray(body)
            struct.pack_into("<I", mutated, 4 * code.index(original), changed)
            lines = [
                "import Std.Tactic.BVDecide",
                "set_option maxRecDepth 65536",
                "set_option maxHeartbeats 2000000",
                "set_option linter.unusedVariables false",
            ]
            for label, raw, verdict in (("original", body, "true"), ("mutated", mutated, "false")):
                t, claim, _ = equivalence(core, fid, raw, addr, image)
                require(t.memory and not t.extra_memories, "unexpected mutation memory model")
                inputs = dict(zip(("a0len", "a1", "a2", "a3"), arguments, strict=True))
                values = [f"({inputs.get(key, 0)} : BitVec {w})" for key, w in t.vars.items()]
                # The signed-register and memory witnesses exercise actual Core return paths.
                lets = "\n  ".join(f"let {term.name} := {expr}" for term, expr in t.lines)
                lines.append(f"def {label} {t.binders()} : Bool :=\n  {lets}\n  {claim.name}")
                lines.append(
                    f"theorem {label}Witness : {label} {' '.join(values)} ({memory}) = {verdict} := by decide +kernel"
                )
            module = "ScalarWitness" + str(fid)
            source = stage / (module + ".lean")
            source.write_text("\n".join(lines) + "\n")
            subprocess.run(
                ["lean", "-DwarningAsError=true", "-R", stage, "-o", stage / (module + ".olean"), source],
                cwd=FORMAL, env=env, check=True,
            )
            subprocess.run(["leanchecker", module], cwd=FORMAL, env=env, check=True)
            print(f"Rejected {name} mutation", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--image", required=True, type=Path)
    parser.add_argument("--core", required=True, type=Path)
    args = parser.parse_args()
    check(args.image, args.core)
