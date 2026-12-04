"""Rebind the pinned scalar proofs only when their machine bytes and complete regenerated obligations match."""

import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from macho import Image, require
from norito import sha, write_json
from release.scalar_progress import NAMES, lift_entry, selected_entries

# Independently replayed on the signed cf2f34d6 release library.
REFERENCE_REPORT = "e02d2fd789ec56e6538955dc25f0ed1bb62e4826169bed9e58e4ae209a1bb2ad"
REFERENCE_OBJECTS = "d26f8441a42e981357e9fbd4d60db0685fc76dc294008b06b55cdfcfde8bf29d"


def run(imagefile, corefile, reference, out):
    saved = (reference/"scalar-progress.json").read_bytes()
    require(sha(saved) == REFERENCE_REPORT, "unrecognized scalar reference proof")
    report = json.loads(saved)
    require(report["entries"].keys() == NAMES, "scalar proof inventory changed")
    image = Image(imagefile)
    core_bytes = corefile.read_bytes()
    core = json.loads(core_bytes)
    proof_objects = {}
    for entry in selected_entries(image, core):
        name, _, pc, data = entry
        proved = report["entries"][name]
        require(pc == proved["pc"] and sha(data) == proved["machine_sha256"], f"changed linked scalar body: {name}")
        source, row = lift_entry(image, core, entry)
        folder = reference/name.replace("::", "-")
        require(row == proved and (folder/"ScalarProgress.lean").read_bytes() == source.encode(),
                f"different scalar preconditions, path coverage or execution bound: {name}")
        proof_objects[name] = {f:sha((folder/f).read_bytes()) for f in
                               ("ScalarProgress.olean","problem.cnf","refutation.lrat")}
    object_digest = sha(json.dumps(proof_objects, sort_keys=True, separators=(",", ":")).encode())
    require(object_digest == REFERENCE_OBJECTS, "scalar kernel proof or SAT witness changed")
    require(corefile.read_bytes() == core_bytes and imagefile.read_bytes() == image.data, "scalar inputs changed")
    out.mkdir(parents=True, exist_ok=True)
    result = {**report,"image_sha256":sha(image.data),"core_sha256":sha(core_bytes),
              "reference_image_sha256":report["image_sha256"],"reference_report_sha256":REFERENCE_REPORT,
              "reference_proofs":str(reference.resolve()), "retained_evidence":proof_objects,
              "reference_objects_sha256":object_digest,
              "method":"equality of each complete reconstructed symbolic obligation, return-path accounting, entry address and instruction sequence with the kernel-checked reference"}
    write_json(out/"scalar-progress.json",result)
    return result


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for key in ("image", "core", "reference", "out"):
        parser.add_argument(key,type=Path)
    a=parser.parse_args()
    print("Identical scalar execution proofs:", len(run(a.image,a.core,a.reference,a.out)["entries"]))
