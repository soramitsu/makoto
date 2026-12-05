"""Refute real mutations of the signed SHA padding stores, branching and external call."""

import argparse
import json
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from flow import linkage, words
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module
from saniwa.padding_goals import generate


def check(imagefile, corefile, out):
    core = json.loads(corefile.read_bytes())
    image = Image(imagefile)
    entries = {"::".join(core["fns"][i]["name"][k] for k in ("module", "name")): (pc, body)
               for i, (pc, body) in image.core_entries(core).items()}
    out.mkdir(parents=True, exist_ok=True)
    source = ["import Lean", "set_option linter.unusedVariables false", "set_option maxRecDepth 4096"]
    receipts = []
    callpc = entries["sha2::clear_tail"][0] + 32
    memcpy, = [pc for pc, sym in linkage(image)[0].items() if sym == "_memcpy"]
    wrong_call = (0x25 << 26) | (((memcpy-callpc)//4) % 2**26)

    for label, name, idx, original, changed, at, start in (
        ("omitReversal", "sha2::write_length", 0, 0xdac00c28, 0xd340fc28, 56, None),
        ("earlierWord", "sha2::write_length", 1, 0xf9001c08, 0xf9001808, 56, None),
        ("wrongShift", "sha512::write_length", 2, 0xd348fc28, 0xd350fc28, 118, None),
        ("wrongHalf", "sha512::write_length", 1, 0x3901fc02, 0x3901fc01, 127, None),
        ("skipLastByte", "sha2::clear_tail", 0, 0xf100fc3f, 0xf100f83f, 63, 63),
        ("shortZero", "sha512::clear_tail", 4, 0x52801008, 0x52800fe8, 127, 0),
        ("wrongImport", "sha2::clear_tail", 8, words(image.read(callpc,4))[0], wrong_call, None, None),
        ("wrongReturn", "sha512::write_length", 31, 0xd65f03c0, 0xd65f0020, None, None),
    ):
        pc, body = entries[name]
        offset = pc + 4*idx
        require(words(body)[idx] == original and changed != original, f"{label}: candidate changed")
        data = bytearray(image.data)
        struct.pack_into("<I", data, image.text.offset + offset - image.text.addr, changed)
        path = out / (label+".dylib")
        path.write_bytes(data)
        claim = generate(path, corefile)[name]["proposition"]
        source.extend([f"theorem {label} : ¬ ({claim}) := by", "  intro h"])
        if at is None:
            # The imported target or return register left the stated ABI domain.
            source.append("  exact Bool.noConfusion h.1")
        else:
            if start is None:
                args = ["(fun _ => 255)", "(fun r j => BitVec.ofNat 8 (8*r+j))", f"({at} : Int)"]
            else:
                args = [str(start), "(fun _ => 255)", f"({at} : Int)"]
            for i, arg in enumerate(args):
                prev = "h.2.2" if i == 0 else f"obs{i-1}"
                source.append(f"  have obs{i} := congrFun {prev} {arg}")
            source.append(f"  exact (by decide +kernel : _ ≠ _) obs{i}")
        source.append(f"#print axioms {label}")
        receipts.append(dict(label=label, name=name, pc=offset, original=hex(original),
                             changed=hex(changed), observed_byte=at, start=start,
                             image_sha256=sha(data)))
    proof = compile_module(out.resolve(), "PaddingCounterexamples", "\n".join(source)+"\n", [out.resolve()])
    result = dict(image_sha256=sha(image.data), counterexamples=receipts, proof_sha256=proof)
    write_json(out / "padding-controls.json", result)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("image", "core", "out"):
        parser.add_argument(name,type=Path)
    args=parser.parse_args()
    print(json.dumps(check(args.image,args.core,args.out),indent=2))
