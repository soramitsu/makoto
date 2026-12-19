#!/usr/bin/env python3
"""Replay two fixed 120-pair studies on the same two grouped links.

Each clock tuple includes both elapsed and CPU time. Require 72 distinct
rotations and bind the diagnostics to the exact measured executables.
No part of a benchmark is run during replay.
"""
import argparse
import json
from pathlib import Path
from statistics import median

if __package__:
    from . import consistency
else:
    import consistency

import blocked

q, require = consistency.q, consistency.require
IMAGES = [
    dict(slices="9b808576fdf646407b44747875b3a770f9e833104028affa96c188eeabb7e909",
         chain="a53af1f7dcca9294ccf170d4cde4f04846d297b90104b02cc95ebbcde16d3a4f"),
    dict(slices="20d2a17753f4820c326f1b18a1c51026e9a7964ad5d0af2e489030e31fba0864",
         chain="217c1092f895f54c8d8ff79fd05fb857100483fa3fef1d2b1d623051bcd3a0e7"),
]
CLOCKS = {
    "vector": "1241075fd361d5024390e13af5c7de6e667648c062daaeb2f3cedcce14feebcd",
    "vector-repeat": "a01d28ad2cf14686ef8030d82001652c844514fc43d3f937fc86a9fc3d3d13da",
}


def summarize(blocks):
    result = consistency.summarize(blocks)
    rows = list(blocks.values())
    wins = [v["wins"] for v in rows]
    cpu = [v["diagnostic"]["cpu"] for v in rows]
    first = {}
    for clock in ("wall", "cpu"):
        first[clock] = {}
        for position in ("makoto_first", "rust_first"):
            ratios = [v["diagnostic"][clock][position] for v in rows]
            first[clock][position] = dict(passed=sum(x > 1 for x in ratios), minimum=min(ratios))
    return dict(result, pairs=len(rows)*120, min_wins=min(wins), max_wins=max(wins),
                execution_order=first, cpu_median_speedup=median(r["balanced"] for r in cpu),
                cpu_interval_above_one=sum(r["interval95"][0] > 1 for r in cpu))


def validate(report, *, images=IMAGES):
    expected = {f"{build}/{run}/{key}" for build in (1, 2) for run in ("first", "repeat")
                for key in consistency.gate.WORKLOADS}
    blocks = report["blocks"]
    require(report["samples"] == 120 and report["pairs"] == 4320 and set(blocks) == expected,
            "different comparison protocol")
    require([r["images"] for r in report["builds"]] == images, "different measured images")
    result = summarize(blocks)
    require(result["joint"] == report["joint"] and result["blocks"] == 36,
            "inconsistent comparison count")
    return dict(result, identity=q.clock_identity(blocks))


def replay(evidence, output=None):
    reports, all_blocks, prior = {}, {}, set()
    first = None
    passed = []
    for name, pin in CLOCKS.items():
        study = blocked.compare(evidence, evidence/("niuepay-"+name), prior_windows=prior)
        summary = validate(study)
        require(summary["identity"] == pin, "different clocks for "+name)
        if first is None:
            first = study["builds"]
        require(study["builds"] == first, "changed builds between studies")
        reports[name] = summary
        passed.append(blocked.consistent(study))
        all_blocks.update({name+"/"+k: v for k, v in study["blocks"].items()})
        if output:
            q.write(output/(name+".json"), study)
    require(len(prior) == len(all_blocks) == 72, "incomplete or duplicated comparison")
    totals = summarize(all_blocks)
    workloads = {k: summarize({n: v for n, v in all_blocks.items() if n.endswith("/"+k)})
                 for k in consistency.gate.WORKLOADS}
    result = dict(images=IMAGES, studies=reports, workloads=workloads, overall=totals,
                  consistent=totals["joint"] == 72 and all(passed))
    if output:
        q.write(output/"summary.json", result)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidence", type=Path, required=True)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.output:
        args.output.mkdir()
    report = replay(args.evidence, args.output)
    print(json.dumps(report, allow_nan=False, indent=2))
    if not report["consistent"]:
        raise SystemExit(2)
