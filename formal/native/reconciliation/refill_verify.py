#!/usr/bin/env python3
"""Build the bounded producer proofs from a fresh Apple ARM64 relink.

--archive is the extracted boundary tree. --image is a project file
from boundary_probe.py. Rebuild all modules locally with Lean 4.30.0.
The image supplies data only. No archived object is imported.
"""
import argparse
from pathlib import Path

if __package__:
    from . import refill_image, boundary_verify as previous
else:
    import refill_image
    import boundary_verify as previous

HERE = Path(__file__).resolve().parent
require, verify, encoded = previous.require, previous.verify, previous.encoded
base = previous.base
NS = previous.previous.NS + ".Refill"
PRINTS = {
    "RefillMachine": (NS, ""),
    "RefillImage": (NS + ".Code", "matched positions caller accepted exactness edits"),
    "RefillReady": (NS, "prepared scheduled kept"),
    "RefillDraws": (NS, "kind number amount tariffIndex tableRead partialFee nextSeed"),
    "RefillSlot": (NS, "payLayout billLayout paymentTail maintenanceTail paymentBytes billBytes projected"),
    "RefillWrite": (NS, "paid charged discounted"),
    "RefillDispatch": (NS, "source paths iteration"),
    "RefillStream": (NS, "sequence splitAt generated"),
    "RefillResult": (NS, "through joined retail"),
}


def generate(image):
    machine = refill_image.check(image)
    source = base.caller.project((HERE / "RefillImage.lean.in").read_text(), {
        key.upper(): "[" + ", ".join(hex(word) for word in machine[key]) + "]"
        for key in ("setup", "body", "table")
    })
    modules = base.caller.sources(PRINTS, {"RefillImage": source})
    return modules, machine


def report(boundary, out, modules, machine):
    before = verify.inventory(boundary / "proof")
    files = verify.inventory(out)
    local = {name + "." + ext for name in modules for ext in ("lean", "log", "olean")}
    require(not local.intersection(before), "refill shadows previous proof")
    require(files.keys() - {"refill-report.json"} == local | before.keys(), "refill proof inventory")
    for path, sha in before.items():
        require(files[path] == sha, "changed inherited file " + path)
    results = {}
    for name, src in modules.items():
        require((out / (name + ".lean")).read_bytes() == src, "different proof source " + name)
        results[name] = {
            "sha256": {ext: files[name + "." + ext] for ext in ("lean", "olean", "log")},
            "theorems": base.caller.base.count_verify.checked(name, out, prints=PRINTS),
        }
    return {"boundary_report_sha256": files["boundary-report.json"],
            "modules": results, "machine": machine}


def extend(boundary, image, out, lean_bin, jobs):
    require(verify.inventory(out) == verify.inventory(boundary / "proof"), "different boundary rebuild")
    modules, machine = generate(image)
    base.compile_graph(modules, out, lean_bin, jobs, extra_prints=PRINTS)
    result = report(boundary, out, modules, machine)
    (out / "refill-report.json").write_bytes(encoded(result))
    return result


def build(boundary, image, out, lean_bin, jobs, objdump=None):
    require(not out.exists(), "choose a new proof directory")
    previous.build(boundary / "projection", image, out, lean_bin, jobs, objdump)
    return extend(boundary, image, out, lean_bin, jobs)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for key in ("archive", "image", "output", "lean-bin"):
        p.add_argument("--" + key, type=Path, required=True)
    p.add_argument("--jobs", type=int, default=2, choices=range(1, 17))
    p.add_argument("--objdump", type=Path, help="trusted llvm-objdump")
    args = p.parse_args()
    r = build(args.archive, args.image, args.output, args.lean_bin, args.jobs, args.objdump)
    print("Additional modules", len(r["modules"]))
    print("Additional dependency reports", sum(len(m["theorems"]) for m in r["modules"].values()))
