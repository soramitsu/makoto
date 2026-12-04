"""Require the portable native evidence checker to reject changed code and proof objects."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryDirectory

from verify import native_evidence
from macho import Image, require
from core_verify import FORMAL, equivalence


def rotate_counterexamples(image, corefile, work):
    """Prove a defined input distinguishes each release RORV from one using the wrong register."""
    core = json.loads(corefile.read_bytes())
    cases = []
    for fid, (pc, body) in image.core_entries(core).items():
        name = core["fns"][fid]["name"]
        if name["module"] not in {"sha2", "sha512"} or name["name"] != "rotate_right" or len(body) != 8:
            continue
        word, ret = struct.unpack("<II", body)
        require(word in (0x1ac12c00, 0x9ac12c00) and ret == 0xd65f03c0, "unexpected rotate lowering")
        offset = image.text.offset + pc - image.text.addr
        mutated = bytearray(image.data)
        struct.pack_into("<I", mutated, offset, word ^ (1 << 16))
        path = work / (name["module"] + ".dylib")
        path.write_bytes(mutated)
        changed = Image(path)
        start, raw = changed.core_entries(core)[fid]
        terms, claim, _ = equivalence(core, fid, raw, start, changed)
        cases.append(f"example : ¬ (∀ {terms.binders()},\n  {terms.proposition(claim)}) := by\n"
                     "  intro allInputs\n  have impossible := allInputs 1 2 0 0 0 0\n"
                     "  exact Bool.noConfusion impossible\n")
    require(len(cases) in (0, 2), "incomplete release rotation control")
    return cases


def digit_counterexample(image, corefile, work):
    """Changing ADD #55 to ADD #54 encodes the high nibble of 0xA000 as '@'."""
    core = json.loads(corefile.read_bytes())
    fid, = (i for i, fn in enumerate(core["fns"]) if fn["name"] == {"module": "literal", "name": "digit"})
    start, raw = image.core_entries(core)[fid]
    words = struct.unpack(f"<{len(raw)//4}I", raw)
    index, = (i for i, word in enumerate(words) if word == 0x1100dd0a)
    offset = image.text.offset + start - image.text.addr + 4 * index
    modified = bytearray(image.data)
    struct.pack_into("<I", modified, offset, words[index] - (1 << 10))
    path = work / "digit.dylib"
    path.write_bytes(modified)
    changed = Image(path)
    start, raw = changed.core_entries(core)[fid]
    terms, claim, _ = equivalence(core, fid, raw, start, changed)
    return (f"example : ¬ (∀ {terms.binders()},\n  {terms.proposition(claim)}) := by\n"
            "  intro allInputs\n  exact Bool.noConfusion (allInputs 0xA000 0 0 0 0 0)\n")


def scalar_counterexamples(image, corefile, work):
    cases = rotate_counterexamples(image, corefile, work)
    cases.append(digit_counterexample(image, corefile, work))
    src = work / "ScalarCounterexamples.lean"
    src.write_text("import Std\nset_option linter.unusedVariables false\n" + "\n".join(cases))
    env = dict(os.environ, LEAN_PATH=str(work))
    subprocess.run(["lean", "-DwarningAsError=true", "-R", work, "-o", src.with_suffix(".olean"), src],
                   cwd=FORMAL, env=env, check=True)
    subprocess.run(["leanchecker", src.stem], cwd=FORMAL, env=env, check=True)
    print(f"Rejected {len(cases)} native scalar code mutations", flush=True)


def check(imagefile, core, ofuda, evidence):
    original = json.loads(evidence.read_bytes())
    image = Image(imagefile)
    entry, words = image.symbol("_norito_generated_main")
    offset = image.text.offset + entry - image.text.addr
    require(words == struct.pack("<II", 0x52800000, 0xD65F03C0), "unexpected Unit adapter")
    with TemporaryDirectory(prefix="norito-a2-controls-") as scratch:
        work = Path(scratch)
        candidate, bundle = work / "candidate.dylib", work / "input.json"
        scalar_counterexamples(image, core, work)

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
