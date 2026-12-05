"""Closed goal emitter for Saniwa. Inputs are linked machine bytes and canonical Core."""

import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from core_verify import KERNEL, equivalence
from macho import Image, require

REQUIRED_LEAVES = {
    "main::main",
    "encoder::unfinished_fields_and_failed_writes_cannot_seal",
    "payload::boolean_and_character_payloads",
    "payload::signed_and_nonzero_payloads",
}
SCALAR_ENTRIES = KERNEL | {"literal::digit", "encoder::start", "payload::read_bool"}
ROTATE_WIDTHS = {"sha2::rotate_right": 32, "sha512::rotate_right": 64}


def generate(image, corefile):
    img = Image(image)
    core = json.loads(corefile.read_bytes())
    adapter, code = img.symbol("_norito_generated_main")
    require(
        len(code) == 8 and img.export_address("_norito_generated_main") == adapter,
        "invalid exported entry",
    )

    def unit(address):
        return {"kind": "Unit", "offset": img.text.offset + address - img.text.addr, "address": address}

    goals = {"_norito_generated_main": unit(adapter)}
    for fid, (address, code) in img.core_entries(core).items():
        f = core["fns"][fid]
        name = f["name"]["module"] + "::" + f["name"]["name"]
        # Source replay establishes termination and the empty effect set. For a
        # closed Unit function the two native instructions must return zero and
        # preserve every other register and caller byte. The kernel checks their
        # actual operands, including for newly inlined tests in a release build.
        closed_unit = (not any(f[k] for k in ("params", "effects", "requires"))
                       and f["ret"] == "Unit")
        if name in REQUIRED_LEAVES or (closed_unit and len(code) == 8):
            require(
                closed_unit and len(code) == 8,
                "changed pure Unit leaf",
            )
            if name == "main::main":
                require(
                    core["entry"] == fid
                    and len(f["body"]) == 1
                    and f["body"][0]["kind"] == {"Return": {"value": None}},
                    "changed program entry",
                )
            goals[name] = unit(address)
        elif name in SCALAR_ENTRIES or (name in ROTATE_WIDTHS and len(code) == 8):
            terms, claim, _ = equivalence(core, fid, code, address, img)
            # The symbolic interpreters construct all identifiers from numeric
            # slots and use a closed instruction/operator vocabulary.
            goals[name] = {
                "kind": "Equivalent",
                "address": address,
                "binders": len(terms.vars) + int(terms.memory) + len(terms.extra_memories),
                "proposition": f"∀ {terms.binders()},\n  {terms.proposition(claim)}",
            }
            if name in ROTATE_WIDTHS:
                goals[name]["rotate_width"] = ROTATE_WIDTHS[name]
    require((REQUIRED_LEAVES | SCALAR_ENTRIES | {"_norito_generated_main"}) <= goals.keys(), "missing linked entry")
    return goals


if __name__ == "__main__":
    print(json.dumps(generate(*(Path(arg) for arg in sys.argv[1:]))))
