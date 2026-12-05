"""Regenerate Saniwa obligations for the release variable-width length and frame alignment calculations."""

import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from core_verify import equivalence
from macho import Image, require

WIDTHS = {"frame::payload_start", "payload::length_size", "payload::varint_width", "payload::prefix_width"}


def equivalent_entries(imagefile, corefile, names):
    image = Image(imagefile)
    core = json.loads(corefile.read_bytes())
    goals = {}
    for fid, (address, raw) in image.core_entries(core).items():
        function = core["fns"][fid]["name"]
        name = function["module"] + "::" + function["name"]
        if name in names:
            terms, result, _ = equivalence(core, fid, raw, address, image)
            goals[name] = dict(kind="Equivalent", address=address, binders=len(terms.vars),
                               proposition=f"∀ {terms.binders()},\n  {terms.proposition(result)}")
    require(goals.keys() == names, "missing a requested scalar entry")
    return goals


def generate(imagefile, corefile):
    return equivalent_entries(imagefile, corefile, WIDTHS)


if __name__ == "__main__":
    print(json.dumps(generate(*(Path(arg) for arg in sys.argv[1:]))))
