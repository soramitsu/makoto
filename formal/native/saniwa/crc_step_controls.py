"""Exhibit concrete disagreements for changed CRC instructions, table data and signed Core."""
import argparse
import json
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module
from saniwa.crc_step_goals import generate, NAME


def check(imagefile, corefile, out):
    image = Image(imagefile)
    core = json.loads(corefile.read_bytes())
    [(index, (pc, raw))] = [(i, pair) for i, pair in image.core_entries(core).items()
                            if core["fns"][i]["name"] == {"module": "frame", "name": "extend_crc"}]
    out.mkdir(parents=True, exist_ok=True)
    source = ["import Lean", "set_option linter.unusedVariables false", "set_option maxRecDepth 65536"]
    controls = {}

    def counterexample(label, changed_image, changed_core):
        goal = generate(changed_image, changed_core)[NAME]["proposition"]
        source.extend([f"theorem {label} : ¬ ({goal}) := by", "  intro universal",
                       "  exact Bool.noConfusion (universal 0 0 0 0 0 0)", f"#print axioms {label}"])
        controls[label] = dict(image_sha256=sha(changed_image.read_bytes()), core_sha256=sha(changed_core.read_bytes()))

    # Both changes still decode. In the first, one right shift uses three instead
    # of four bits. In the second, EOR takes the place of the final EON.
    for label, i, old, new in [("shiftThree", 8, 0xca481128, 0xca480d28),
                               ("omitComplement", 11, 0xca681120, 0xca481120)]:
        require(struct.unpack_from("<I", raw, i*4)[0] == old, "different CRC instruction")
        changed = bytearray(image.data)
        struct.pack_into("<I", changed, image.text.offset + pc - image.text.addr + 4*i, new)
        file = out / (label + ".dylib")
        file.write_bytes(changed)
        counterexample(label, file, corefile)

    # At previous=0 and byte=0 the first CRC lookup selects nibble 15.
    signature = struct.pack("<QQQ", 15006518869663149738, 6263731030979658865, 3131865515489829432)
    require(image.data.count(signature) == 1, "ambiguous linked CRC table")
    offset = image.data.index(signature) + 16
    changed = bytearray(image.data)
    changed[offset] ^= 0x20
    file = out / "changedTable.dylib"
    file.write_bytes(changed)
    counterexample("changedTable", file, corefile)

    ret = core["fns"][index]["body"][-1]["kind"]["Return"]["value"]
    require(ret == {"Copy": 18}, "different source return")
    ret["Copy"] = 17
    changed_core = out / "changed.core.json"
    write_json(changed_core, core)
    counterexample("changedSource", imagefile, changed_core)
    proof = compile_module(out.resolve(), "StreamingCrcCounterexamples", "\n".join(source)+"\n", [out.resolve()])
    result = dict(image_sha256=sha(image.data), core_sha256=sha(corefile.read_bytes()), proof_sha256=proof,
                  counterexamples=controls, previous=0, byte=0)
    write_json(out/"crc-step-controls.json", result)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("image", "core", "out"):
        parser.add_argument(key, type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.image, args.core, args.out), indent=2))
