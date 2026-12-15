#!/usr/bin/env python3
"""Rebuild the receipt generator proof from the frozen Apple ARM64 image.

--archive names the earlier delta-capture qualification. Use a trusted
local checkout and Lean 4.30.0. No retained object is imported.
"""
import argparse
from pathlib import Path

if __package__:
    from . import capture_verify as prior, seed_image
else:
    import capture_verify as prior
    import seed_image

HERE = Path(__file__).resolve().parent
require, expect, verify = prior.require, prior.expect, prior.verify
encoded, digest, base = prior.encoded, prior.digest, prior.base
NS = prior.NS + ".Generator"
PRINTS = {
    "SeedArithmetic": (NS, "div3 div5 div10"),
    "SeedRemainder": (NS, "remVar rem3 rem5"),
    "SeedMachine": (NS, ""),
    "SeedAssembler": (NS, "samples"),
    "SeedProgram": (NS, "transfers"),
    "SeedImage": (NS + ".Image", "positions transfers assembledEq matched exactness edits"),
    "SeedMemory": (NS, "commitCons commitNil"),
    "SeedStores": (NS, "stored padding"),
    "SeedInvariant": (NS, "prepared kept advanced"),
    "SeedDraws": (NS, "selectKind quantityEq amountEq indexEq priceEq priceLive waiver netEq"),
    "SeedPaths": (NS, "branch nextState noShortRow"),
    "SeedFields": (NS, "feeFields fullFields waiverFields reused"),
    "SeedPass": (NS, "specification iteration"),
    "SeedLoop": (NS, "one law generated"),
    "SeedDriver": (NS, "rejects finished linked"),
    "SeedIsolation": (NS, "uniqueTotals independent retained"),
}


def run_path(previous):
    return prior.run_path(previous / "stack")


def generate(previous):
    machine = seed_image.check(run_path(previous))
    image = base.caller.project((HERE / "SeedImage.lean.in").read_text(), {
        name.upper(): "[" + ", ".join(hex(w) for w in machine[name]) + "]"
        for name in ("words", "table")
    })
    return base.caller.sources(PRINTS, {"SeedImage": image}), machine


def report(previous, out, modules, machine):
    for path, sha in verify.inventory(previous / "proof").items():
        require(digest(out / path) == sha, "changed capture rebuild " + path)
    checked = {}
    for name, source in modules.items():
        require((out / (name + ".lean")).read_bytes() == source, "changed generator source " + name)
        checked[name] = {
            "sha256": {ext: digest(out / (name + "." + ext)) for ext in ("lean", "olean", "log")},
            "theorems": base.caller.base.count_verify.checked(name, out, prints=PRINTS),
        }
    return {"capture_sha256": digest(out / "capture-report.json"), "machine": machine, "modules": checked}


def build(previous, out, lean_bin, jobs, objdump=None):
    require(not out.exists(), "use a new proof output path")
    modules, machine = generate(previous)
    prior.build(previous / "stack", out, lean_bin, jobs, objdump)
    base.compile_graph(modules, out, lean_bin, jobs, extra_prints=PRINTS)
    result = report(previous, out, modules, machine)
    (out / "seed-report.json").write_bytes(encoded(result))
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("archive", "output", "lean-bin"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=2, choices=range(1, 17))
    parser.add_argument("--objdump", type=Path, help="trusted llvm-objdump")
    args = parser.parse_args()
    record = build(args.archive, args.output, args.lean_bin, args.jobs, args.objdump)
    print("Additional modules", len(record["modules"]))
    print("Additional dependency reports", sum(len(m["theorems"]) for m in record["modules"].values()))
