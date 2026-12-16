#!/usr/bin/env python3
"""Build the bounded caller control proofs from a fresh Apple ARM64 relink.

--archive is the extracted projection tree. --image is a project file
from boundary_probe.py. Rebuild all modules locally with Lean 4.30.0.
The image supplies data only. No archived object is imported.
"""
import argparse
from pathlib import Path

if __package__:
    from . import boundary_image, projection_verify as previous
else:
    import boundary_image
    import projection_verify as previous

HERE = Path(__file__).resolve().parent
require, verify, encoded = previous.require, previous.verify, previous.encoded
base = previous.base
NS = previous.NS + ".Boundary"
PRINTS = {
    "BoundaryControl": (NS, "span countdown guards returned"),
    "BoundaryImage": (NS + ".Image", "matched exactness controls callee binding"),
    "BoundaryAdapter": (NS, "header guard forwarded restored"),
    "BoundaryLoop": (NS, "lowByte lockstep simulated"),
    "BoundaryReserve": (NS, "layout cleanup full peak invalid emptyInput failed ready success"),
    "BoundaryResult": (NS, "rejects joined allocated retail"),
}


def run_path(projection):
    return previous.previous.run_path(projection / "seeded/capture")


def generate(projection, image):
    words, report = boundary_image.read(image, run_path(projection))
    source = base.caller.project((HERE / "BoundaryImage.lean.in").read_text(), {
        key.upper(): "[" + ", ".join(hex(word) for word in values) + "]"
        for key, values in words.items()
    })
    modules = base.caller.sources(PRINTS, {"BoundaryImage": source})
    return modules, report


def report(projection, out, modules, machine):
    before = verify.inventory(projection / "proof")
    files = verify.inventory(out)
    local = {name + "." + ext for name in modules for ext in ("lean", "log", "olean")}
    require(not local.intersection(before), "boundary shadows previous proof")
    require(files.keys() - {"boundary-report.json"} == local | before.keys(), "boundary proof inventory")
    for path, sha in before.items():
        require(files[path] == sha, "changed inherited file " + path)
    results = {}
    for name, src in modules.items():
        require((out / (name + ".lean")).read_bytes() == src, "different proof source " + name)
        results[name] = {
            "sha256": {ext: files[name + "." + ext] for ext in ("lean", "olean", "log")},
            "theorems": base.caller.base.count_verify.checked(name, out, prints=PRINTS),
        }
    return {"projection_report_sha256": files["projection-report.json"],
            "modules": results, "machine": machine}


def extend(projection, image, out, lean_bin, jobs):
    require(verify.inventory(out) == verify.inventory(projection / "proof"), "different projection rebuild")
    modules, machine = generate(projection, image)
    base.compile_graph(modules, out, lean_bin, jobs, extra_prints=PRINTS)
    result = report(projection, out, modules, machine)
    (out / "boundary-report.json").write_bytes(encoded(result))
    return result


def build(projection, image, out, lean_bin, jobs, objdump=None):
    require(not out.exists(), "choose a new proof directory")
    previous.build(projection / "seeded", out, lean_bin, jobs, objdump)
    return extend(projection, image, out, lean_bin, jobs)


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
