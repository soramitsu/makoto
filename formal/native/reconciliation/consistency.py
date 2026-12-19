#!/usr/bin/env python3
"""Replay every retained 120-pair comparison and require every block to pass.

Keep the 600-pair experiment separate. Check all of its disjoint 120-pair
windows for accidental reuse across the shorter runs. No timed code runs.
"""
import argparse
import json
from pathlib import Path
from statistics import median

if __package__:
    from . import qualify_collected as q
else:
    import qualify_collected as q

gate = q.order_gate
require = gate.require
RETEST = "collected-retest"
RETEST_CLOCKS = "cbb9a1136834c1f1a0fe3eb4de3906f19586c3e174e26b6ba23599e1e2f88971"


def summarize(blocks):
    require(bool(blocks), "empty comparison")
    misses = {}
    for name, row in blocks.items():
        failed = [key for key in ("pooled", "balanced") if not row[key]]
        if failed:
            misses[name] = failed
    wall = [r["diagnostic"]["wall"] for r in blocks.values()]
    cpu = [r["diagnostic"]["cpu"] for r in blocks.values()]
    return dict(blocks=len(blocks), joint=len(blocks)-len(misses), misses=misses,
                pooled=sum(row["pooled"] for row in blocks.values()),
                balanced=sum(row["balanced"] for row in blocks.values()),
                cpu_balanced=sum(row["cpu_balanced"] for row in blocks.values()),
                elapsed_wins=sum(row["wins"] for row in blocks.values()),
                median_speedup=median(d["balanced"] for d in wall),
                lowest_speedup=min(d["balanced"] for d in wall),
                lowest_cpu_speedup=min(d["balanced"] for d in cpu),
                over_twice_cpu=sum(row["diagnostic"]["over_twice_cpu"] for row in blocks.values()),
                interval_above_one=sum(d["interval95"][0] > 1 for d in wall))


def analyze(trials):
    short = {}
    by_study = {}
    expected = {f"{i}/{run}/{k}" for i in (1, 2) for run in ("first", "repeat")
                for k in gate.WORKLOADS}
    studies = {k: n for k, (n, _) in q.STUDIES.items()}
    studies[RETEST] = gate.STANDARD
    require(set(trials) == set(studies), "incomplete study inventory")
    for name, n in studies.items():
        data = trials[name]
        blocks = data["blocks"]
        require(data["samples"] == n and set(blocks) == expected, "wrong comparison shape")
        by_study[name] = dict(samples=n, identity=q.clock_identity(blocks), **summarize(blocks))
        if n == gate.STANDARD:
            short.update({f"{name}/{k}": v for k, v in blocks.items()})
    workloads = {k: summarize({name: row for name, row in short.items() if name.endswith("/"+k)})
                 for k in gate.WORKLOADS}
    overall = summarize(short)
    return dict(studies=by_study, workloads=workloads, standard=overall,
                consistent=not overall["misses"],
                always_passed=[k for k, v in workloads.items() if not v["misses"]])


def replay(evidence, *, save=None):
    trials = {}
    prior = set()
    pins = q.image_integrity
    chain = (pins.PRIMARY, pins.REPEAT, *pins.REPLICAS)
    directories = q.roots(evidence)
    for i, (name, (n, identity)) in enumerate(q.STUDIES.items()):
        data = gate.replay(*directories[2*i:2*i+2], samples=n, prior_windows=prior)
        require(q.clock_identity(data["blocks"]) == identity, "changed historical clocks")
        for index, build in enumerate(data["builds"], start=2*i):
            require(build["images"] == dict(chain=chain[index], slices=pins.SLICES[index]),
                    "different measured executable")
        trials[name] = data
        if save:
            q.write(save / (name+".json"), data)
    roots = [evidence / ("niuepay-"+RETEST+s) for s in ("", "-rebuild")]
    repeat = gate.replay(*roots, samples=gate.STANDARD, prior_windows=prior)
    require(repeat["builds"] == trials["collected-arch"]["builds"],
            "retest must use the same two measured builds")
    require(q.clock_identity(repeat["blocks"]) == RETEST_CLOCKS, "changed retest clocks")
    trials[RETEST] = repeat
    summary = analyze(trials)
    if save:
        q.write(save / (RETEST+".json"), repeat)
        q.write(save / "consistency.json", summary)
    return summary


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidence", type=Path, required=True)
    parser.add_argument("--output", type=Path, help="write each study in a new directory")
    args = parser.parse_args()
    if args.output:
        args.output.mkdir()
    report = replay(args.evidence, save=args.output)
    print(json.dumps(report, indent=2, allow_nan=False))
    if not report["consistent"]:
        raise SystemExit(2)

