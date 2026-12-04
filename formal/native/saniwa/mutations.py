"""Require the portable native evidence checker to reject changed code and proof objects."""

import argparse
import hashlib
import json
from pathlib import Path
import struct
from tempfile import TemporaryDirectory

from verify import native_evidence
from macho import Image, require


def check(imagefile, core, ofuda, evidence):
    original = json.loads(evidence.read_bytes())
    image = Image(imagefile)
    entry, words = image.symbol("_norito_generated_main")
    offset = image.text.offset + entry - image.text.addr
    require(words == struct.pack("<II", 0x52800000, 0xD65F03C0), "unexpected Unit adapter")
    with TemporaryDirectory(prefix="norito-a2-controls-") as scratch:
        work = Path(scratch)
        candidate, bundle = work / "candidate.dylib", work / "input.json"

        def refuse(label, changed_image, obj, expected):
            candidate.write_bytes(changed_image)
            if obj is not None:
                bundle.write_text(json.dumps(obj))
            try:
                native_evidence(candidate, core, ofuda, work / label, bundle if obj is not None else None)
            except ValueError as e:
                require(expected in str(e), f"{label}: unexpected rejection: {e}")
                print("Rejected", label, flush=True)
            else:
                raise ValueError("accepted " + label)

        forged = bytearray(image.data)
        struct.pack_into("<I", forged, offset, 0x52800020)
        # Even an envelope relabeled with the mutant's digest cannot rebind the evidence.
        refuse(
            "changed-immediate",
            forged,
            dict(original, image_sha256=hashlib.sha256(forged).hexdigest()),
            "W0103",
        )

        wrong = dict(original["evidence"])
        wrong["payload::fits"] = wrong["text::length"]
        refuse("swapped-evidence", image.data, dict(original, evidence=wrong), "W0103")

        missing = dict(original["evidence"])
        del missing["payload::fits"]
        refuse("omitted-function", image.data, dict(original, evidence=missing), "does not match the inputs")

        forged = bytearray(image.data)
        struct.pack_into("<I", forged, offset + 4, 0xD65F0020)
        refuse("changed-return-register", forged, None, "W0006")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for k in ("image", "core", "ofuda", "evidence"):
        p.add_argument("--" + k, type=Path, required=True)
    args = p.parse_args()
    check(args.image, args.core, args.ofuda, args.evidence)
