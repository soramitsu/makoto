"""Refute changes to linked length and alignment calculations with concrete ABI and register inputs."""

import argparse
import json
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from flow import words
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module
from saniwa.length_loop import generate as loop_goals, locate
from saniwa.width_goals import generate as width_goals


def check(imagefile, corefile, out):
    image = Image(imagefile)
    core = json.loads(corefile.read_bytes())
    entries = {"::".join(core["fns"][i]["name"][k] for k in ("module", "name")): (pc, raw)
               for i, (pc, raw) in image.core_entries(core).items()}
    out.mkdir(parents=True, exist_ok=True)
    source = ["import Lean", "set_option linter.unusedVariables false"]
    receipts = []

    def mutant(label, name, index, original, replacement, generate):
        pc, raw = entries[name]
        require(words(raw)[index] == original, f"{label}: native word changed")
        patched = bytearray(image.data)
        at = pc + 4*index
        struct.pack_into("<I", patched, image.text.offset + at - image.text.addr, replacement)
        file = out / (label + ".dylib")
        file.write_bytes(patched)
        receipts.append(dict(label=label, address=at, original=hex(original),
                             replacement=hex(replacement), image_sha256=sha(patched)))
        return generate(file, corefile)

    # Exercise every instruction of the optimized loop with real, still-decodable
    # AArch64 instructions. Each theorem exhibits two distinguishable states.
    name = "encoder::write_length"
    index, seq = next(locate(words(entries[name][1])))
    scratch, value, count = (w % 32 for w in seq[:3])
    for label, i, replacement, reg, value_input in (
        ("shiftFourteen", 0, seq[0] - (1 << 16), scratch, 8192),
        ("shiftSeven", 1, seq[1] - (1 << 16), value, 128),
        ("doubleIncrement", 2, seq[2] + (1 << 10), count, 0),
        ("redirectBackedge", 3, seq[3] + (1 << 5), None, 16384),
        ("invertBackedge", 3, seq[3] ^ (1 << 24), None, 0),
    ):
        goals = mutant(label, name, index+i, seq[i], replacement, loop_goals)
        claim = goals[name + "/length-loop-1"]["proposition"]
        observe = "s.1" if reg is None else f"s.2 {reg}"
        source += [f"theorem {label} : ¬ ({claim}) := by", "  intro h",
                   f"  have one := congrFun h.2.1 (fun i => if i = {value} then {value_input} else 0)",
                   f"  have impossible := congrArg (fun (s : Int × (Nat → BitVec 64)) => {observe}) one",
                   "  exact (by decide +kernel : _ ≠ _) impossible", f"#print axioms {label}"]

    # These controls distinguish the entire native return from signed Core,
    # including both layout wrappers, a changed alignment test and the first wide threshold.
    for label, name, index, original, replacement, args in (
        ("wrongAlignmentMask", "frame::payload_start", 1, 0xca080029, 0xaa080029, "0 6 0 0 0 0"),
        ("wrongAlignedOffset", "frame::payload_start", 3, 0x5280060b, 0x528005eb, "0 16 0 0 0 0"),
        ("wrongWidth", "payload::varint_width", 4, 0xd34efd09, 0xd34dfd09, "8192 0 0 0 0"),
        ("wrongLayoutWidth", "payload::length_size", 9, 0x52800100, 0x528000e0, "0 0 0 0 0 0"),
        ("wrongPrefixWidth", "payload::prefix_width", 9, 0x52800100, 0x528000e0, "0 0 0 0 0 0"),
    ):
        goals = mutant(label, name, index, original, replacement, width_goals)
        claim = goals[name]["proposition"]
        source += [f"theorem {label} : ¬ ({claim}) := by", "  intro everyInput",
                   f"  exact Bool.noConfusion (everyInput {args})", f"#print axioms {label}"]

    digest = compile_module(out.resolve(), "WidthCounterexamples", "\n".join(source)+"\n", [out.resolve()])
    result = dict(image_sha256=sha(image.data), counterexamples=receipts, proof_sha256=digest)
    write_json(out / "width-controls.json", result)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("image", "core", "out"):
        parser.add_argument(key, type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.image, args.core, args.out), indent=2))
