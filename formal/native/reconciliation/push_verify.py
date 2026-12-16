#!/usr/bin/env python3
"""Build the bounded column store proofs from a fresh Apple ARM64 relink.

--archive is the extracted refill tree. --image is a project file
from boundary_probe.py. Rebuild all modules locally with Lean 4.30.0.
The image supplies data only. No archived object is imported.
"""
import argparse
from pathlib import Path

if __package__:
    from . import push_image, refill_verify as previous
else:
    import push_image
    import refill_verify as previous

HERE = Path(__file__).resolve().parent
require, verify, encoded = previous.require, previous.verify, previous.encoded
base = previous.base
NS = previous.previous.previous.NS + ".Pusher"
PRINTS = {
    "PushAddress": (NS, "allocated safe"),
    "PushHeaders": (NS, "copied before headers resets outside adapter"),
    "PushFields": (NS, "offsets payload absence fieldsEq fromSlot"),
    "PushFrame": (NS, "bank stack survives"),
    "PushPayload": (NS, "painted untouched exposed"),
    "PushSteps": (NS, "complete growth live"),
    "PushImage": (NS + ".Code", "matched caller positions exactness edits"),
    "PushCopy": (NS + ".Copy", "matched separate outside bytes ready"),
    "PushSnapshot": (NS, "snapshot forwarded"),
    "PushBatch": (NS, "cleared filled block"),
    "PushLoop": (NS, "agrees"),
    "PushResult": (NS, "recorded joined retail"),
}


def generate(image):
    machine = push_image.check(image)
    source = base.caller.project((HERE / "PushImage.lean.in").read_text(), {
        "WORDS": "[" + ", ".join(hex(word) for word in machine["words"]) + "]",
    })
    modules = base.caller.sources(PRINTS, {"PushImage": source})
    return modules, machine


def report(refill, out, modules, machine):
    before = verify.inventory(refill / "proof")
    files = verify.inventory(out)
    local = {name + "." + ext for name in modules for ext in ("lean", "log", "olean")}
    require(not local.intersection(before), "push shadows previous proof")
    require(files.keys() - {"push-report.json"} == local | before.keys(), "push proof inventory")
    for path, sha in before.items():
        require(files[path] == sha, "changed inherited file " + path)
    results = {}
    for name, src in modules.items():
        require((out / (name + ".lean")).read_bytes() == src, "different proof source " + name)
        results[name] = {
            "sha256": {ext: files[name + "." + ext] for ext in ("lean", "olean", "log")},
            "theorems": base.caller.base.count_verify.checked(name, out, prints=PRINTS),
        }
    return {"refill_report_sha256": files["refill-report.json"],
            "modules": results, "machine": machine}


def extend(refill, image, out, lean_bin, jobs):
    require(verify.inventory(out) == verify.inventory(refill / "proof"), "different refill rebuild")
    modules, machine = generate(image)
    base.compile_graph(modules, out, lean_bin, jobs, extra_prints=PRINTS)
    result = report(refill, out, modules, machine)
    (out / "push-report.json").write_bytes(encoded(result))
    return result


def build(refill, image, out, lean_bin, jobs, objdump=None):
    require(not out.exists(), "choose a new proof directory")
    previous.build(refill / "boundary", image, out, lean_bin, jobs, objdump)
    return extend(refill, image, out, lean_bin, jobs)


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
