"""Check counterexamples for the native encoder initializer and boolean reader."""
from pathlib import Path
import argparse
import json
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from core_verify import equivalence
from flow import words
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module


def check(imagefile, corefile, out):
    core = json.loads(corefile.read_bytes())
    image = Image(imagefile)
    entries = {"::".join(core["fns"][i]["name"][k] for k in ("module", "name")): (i, pc, raw)
               for i, (pc, raw) in image.core_entries(core).items()}
    out.mkdir(parents=True, exist_ok=True)
    cases = [
        ("wrongAlignedStart", "encoder::start", 4, 0x5280060d, 0x528005ed, {"a1": 16}, 0),
        ("wrongFieldMarker", "encoder::start", 24, 0x92800009, 0x92800029, {"a1": 8}, 0),
        ("acceptTwo", "payload::read_bool", 7, 0xf100093f, 0xf1000d3f, {"a0len": 1, "a2": 1}, 2),
        ("advanceTwo", "payload::read_bool", 9, 0x9100042a, 0x9100082a, {"a0len": 1, "a2": 1}, 1),
    ]
    proofs = ["import Std", "set_option linter.unusedVariables false"]
    controls = []
    for label, name, index, before, after, inputs, byte in cases:
        fid, pc, raw = entries[name]
        require(words(raw)[index] == before, f"{label}: unexpected instruction")
        data = bytearray(image.data)
        address = pc + 4*index
        struct.pack_into("<I", data, image.text.offset + address - image.text.addr, after)
        file = out / (label + ".dylib")
        file.write_bytes(data)
        changed = Image(file)
        pc, raw = changed.core_entries(core)[fid]
        terms, claim, _ = equivalence(core, fid, raw, pc, changed)
        require(inputs.keys() <= terms.vars.keys() and not terms.extra_memories, "unexpected native ABI")
        args = [str(inputs.get(arg, 0)) for arg in terms.vars]
        if terms.memory:
            args.append(f"(fun _ => {byte})")
        proofs += [f"theorem {label} : ¬ (∀ {terms.binders()},\n  {terms.proposition(claim)}) := by",
                   "  intro everyInput", f"  exact Bool.noConfusion (everyInput {' '.join(args)})",
                   f"#print axioms {label}"]
        controls.append(dict(label=label, entry=name, address=address, original=hex(before),
                             replacement=hex(after), image_sha256=sha(data)))
    digest = compile_module(out.resolve(), "EntryCounterexamples", "\n".join(proofs)+"\n", [out.resolve()])
    result = dict(image_sha256=sha(image.data), core_sha256=sha(corefile.read_bytes()),
                  counterexamples=controls, proof_sha256=digest)
    write_json(out / "entry-controls.json", result)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("image", "core", "out"):
        parser.add_argument(key, type=Path)
    args = parser.parse_args()
    check(args.image, args.core, args.out)
