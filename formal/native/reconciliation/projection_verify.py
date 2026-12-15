#!/usr/bin/env python3
"""Rebuild the bounded receipt projection proofs with Lean 4.30.0.

--archive is the extracted delta-seeded qualification. Use trusted local
sources and tools. No archived object is added to the module search path.
"""
import argparse
from pathlib import Path

if __package__:
    from . import seed_verify as previous
else:
    import seed_verify as previous

require, verify, digest = previous.require, previous.verify, previous.digest
base, encoded = previous.base, previous.encoded
NS = previous.prior.NS + ".Projection"
PRINTS = {
    "ProjectionLive": (NS, "directRows directPacked driveFold constructed encoded equivalent window sliceByte"),
    "ProjectionBuffer": (NS, "spareEq noGrowth extend refilled oversized refillWindow retainedTail"),
    "ProjectionBacking": (NS, "reusable backed sameByte readable"),
    "ProjectionChunks": (NS, "passBound covered streamEq streamed oneCall limits"),
    "ProjectionPrefix": (NS, "exactPrefix summary retry"),
    "ProjectionRead": (NS, "nextCall readTrace readBound"),
    "ProjectionExecute": (NS, "snapshot processEq invalid implemented"),
    "ProjectionResult": (NS, "result sameInput linked bounds"),
}


def sources():
    return base.caller.sources(PRINTS, {})


def report(seeded, out):
    inherited = verify.inventory(seeded / "proof")
    files = verify.inventory(out)
    modules = sources()
    local = {name + "." + ext for name in modules for ext in ("lean", "log", "olean")}
    require(not local.intersection(inherited), "projection shadows an inherited proof")
    require(files.keys() - {"projection-report.json"} == local | inherited.keys(), "projection inventory")
    for path, sha in inherited.items():
        require(files[path] == sha, "different inherited file " + path)
    results = {}
    for name, src in modules.items():
        require((out / (name + ".lean")).read_bytes() == src, "different proof source " + name)
        results[name] = {
            "sha256": {ext: files[name + "." + ext] for ext in ("lean", "olean", "log")},
            "theorems": base.caller.base.count_verify.checked(name, out, prints=PRINTS),
        }
    return {"seed_report_sha256": files["seed-report.json"], "modules": results}


def extend(seeded, out, lean_bin, jobs):
    require(verify.inventory(out) == verify.inventory(seeded / "proof"), "different seeded rebuild")
    base.compile_graph(sources(), out, lean_bin, jobs, extra_prints=PRINTS)
    checked = report(seeded, out)
    (out / "projection-report.json").write_bytes(encoded(checked))
    return checked


def build(seeded, out, lean_bin, jobs, objdump=None):
    require(not out.exists(), "choose a fresh proof directory")
    previous.build(seeded / "capture", out, lean_bin, jobs, objdump)
    return extend(seeded, out, lean_bin, jobs)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for key in ("archive", "output", "lean-bin"):
        p.add_argument("--" + key, type=Path, required=True)
    p.add_argument("--jobs", type=int, default=2, choices=range(1, 17))
    p.add_argument("--objdump", type=Path, help="trusted llvm-objdump")
    args = p.parse_args()
    r = build(args.archive, args.output, args.lean_bin, args.jobs, args.objdump)
    print("Additional modules", len(r["modules"]))
    print("Additional dependency reports", sum(len(m["theorems"]) for m in r["modules"].values()))
