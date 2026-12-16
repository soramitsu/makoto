#!/usr/bin/env python3
"""Rebuild the bounded shared-memory proofs from a trusted checkout.

The --archive argument is the extracted push qualification. Only data
is read from the archive. Supply a fresh boundary_probe.py project
image, a trusted Lean 4.30.0 bin directory and a new output directory.
"""
import argparse
from pathlib import Path

if __package__:
    from . import bridge_image, push_verify as previous
else:
    import bridge_image
    import push_verify as previous

HERE = Path(__file__).resolve().parent
require, verify, encoded = previous.require, previous.verify, previous.encoded
base = previous.base
NS = previous.NS.removesuffix(".Pusher") + ".Bridge"
PRINTS = {
    "BridgeStore": (NS, "kept sequential outside stored"),
    "BridgeLayout": (NS, "Layout.transfer Layout.position Layout.frame Layout.sep Layout.header "
                     "Layout.mirrors Layout.headers"),
    "BridgeView": (NS, "slots isolated view"),
    "BridgeCall": (NS, "destinations retains saved footprint invoke"),
    "BridgeMemory": (NS, "separate Keep.trans framed copyFrame resetFrame copied cleared added"),
    "BridgeFill": (NS, "stepSeed produced filled"),
    "BridgeBank": (NS, "linked addresses restored"),
    "BridgeReturn": (NS, "preserved bytes returned issued"),
    "BridgeLoop": (NS, "unfoldBatch completed follows"),
    "BridgeResult": (NS, "lift replay joined retail"),
    "BridgeRetry": (NS, "suffix again refused"),
    "BridgeInit": (NS + ".Init", "matched registers stack layout saved ledger kept"),
    "BridgeEdges": (NS + ".Edges", "matched branches calls flag valid timed"),
    "BridgeTuple": (NS + ".Exit", "marshaling pack written"),
    "BridgeExit": (NS + ".Exit", "matched saves restore result"),
    "BridgeNormal": (NS, "opened check returnOK observed"),
    "BridgeProgram": (NS, "path success reject million"),
}


def generate(image):
    return base.caller.sources(PRINTS, {}), bridge_image.check(image)


def report(push, out, modules, machine):
    before = verify.inventory(push / "proof")
    files = verify.inventory(out)
    local = {name + "." + ext for name in modules for ext in ("lean", "log", "olean")}
    require(not local.intersection(before), "bridge shadows previous proof")
    require(files.keys() - {"bridge-report.json"} == local | before.keys(), "bridge proof inventory")
    for path, sha in before.items():
        require(files[path] == sha, "changed inherited file " + path)
    results = {}
    for name, src in modules.items():
        require((out / (name + ".lean")).read_bytes() == src, "different proof source " + name)
        results[name] = {
            "sha256": {ext: files[name + "." + ext] for ext in ("lean", "olean", "log")},
            "theorems": base.caller.base.count_verify.checked(name, out, prints=PRINTS),
        }
    return {"push_report_sha256": files["push-report.json"],
            "modules": results, "machine": machine}


def extend(push, image, out, lean_bin, jobs):
    require(verify.inventory(out) == verify.inventory(push / "proof"), "different push rebuild")
    modules, machine = generate(image)
    base.compile_graph(modules, out, lean_bin, jobs, extra_prints=PRINTS)
    result = report(push, out, modules, machine)
    (out / "bridge-report.json").write_bytes(encoded(result))
    return result


def build(push, image, out, lean_bin, jobs, objdump=None):
    require(not out.exists(), "choose a new proof directory")
    previous.build(push / "refill", image, out, lean_bin, jobs, objdump)
    return extend(push, image, out, lean_bin, jobs)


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
