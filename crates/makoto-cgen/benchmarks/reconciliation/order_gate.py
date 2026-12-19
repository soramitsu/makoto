#!/usr/bin/env python3
"""Joint two-build gate for collected-first loads and the matched Rust loop.

Revalidate every archived comparison and compute position-balanced speedups
on the same 36 distinct blocks. A long study is a separate experiment.
Never combine it with the original 120-pair blocks or mix sample counts.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from statistics import median

import collected
import paired_stats

matched = collected.matched
require = matched.require
STANDARD = 120
LONG = 600
WORKLOADS = (*paired_stats.MIXES, "chain_first", "chain_repeat")


def score(block, kind):
    """Paired median uses Makoto/Rust. The order diagnostic uses Rust/Makoto."""
    diag = paired_stats._stats(block, kind)
    elapsed = [m / r for m, r, _, _ in block]
    wins = sum(m < r for m, r, _, _ in block)
    ratio = median(elapsed)
    return dict(wins=wins, ratio=ratio, pooled=ratio < 1 and 2 * wins > len(block),
                balanced=diag["wall"]["balanced"] > 1,
                cpu_balanced=diag["cpu"]["balanced"] > 1, diagnostic=diag)


def replay(first, repeat, samples=STANDARD, *, prior_windows=None, build=collected.BUILD):
    require(type(samples) is int and samples in (STANDARD, LONG), "unsupported study size")
    seen = set()
    blocks, builds = {}, []
    current_windows = set()
    windows = [dict(pooled=0, balanced=0, joint=0) for _ in range(samples // STANDARD)]
    for index, root in enumerate((first, repeat)):
        clocks = {}
        archive = matched.replay(root, build, samples=samples, seen=seen, blocks=clocks)
        builds.append({k: archive[k] for k in ("batch", "images", "rust_source", "rust_loops")})
        for run in ("first", "repeat"):
            report = archive["runs"][run]
            require(tuple(report["tests"]) == WORKLOADS, "incomplete workload list")
            for key in WORKLOADS:
                # Score the same immutable block used by this report. A second
                # CSV read could reassign clocks with equal pooled summaries.
                block = clocks[run, key]
                kind = key if key in paired_stats.MIXES else "chain"
                entry = score(block, kind)
                # Disjoint complete rotations show short-run variability.
                # No window selection or weight affects the full-block gate.
                for j, counts in enumerate(windows):
                    rotation = block[j*STANDARD:(j+1)*STANDARD]
                    if prior_windows is not None:
                        require(rotation not in prior_windows and rotation not in current_windows,
                                "reused 120-pair window")
                        current_windows.add(rotation)
                    part = score(rotation, kind)
                    counts["pooled"] += part["pooled"]
                    counts["balanced"] += part["balanced"]
                    counts["joint"] += part["pooled"] and part["balanced"]
                ref = report["tests"][key]["wall"]
                require(block in seen and entry["wins"] == ref["wins"]
                        and entry["ratio"] == ref["paired_median"]
                        and entry["pooled"] == (key not in report["missed"]),
                        "unbound order diagnostic")
                entry["sha256"] = sha256(json.dumps(block, separators=(",", ":")).encode()).hexdigest()
                blocks[f"{index+1}/{run}/{key}"] = entry
    require(len(blocks) == len(seen) == 36, "incomplete study")
    if prior_windows is not None:
        prior_windows.update(current_windows)
    counts = {k: sum(row[k] for row in blocks.values()) for k in ("pooled", "balanced", "cpu_balanced")}
    wall = [row["diagnostic"]["wall"] for row in blocks.values()]
    return dict(samples=samples, pairs=samples * 36, builds=builds, passed=counts,
                joint=sum(row["pooled"] and row["balanced"] for row in blocks.values()),
                elapsed_wins=sum(row["wins"] for row in blocks.values()),
                over_twice_cpu=sum(row["diagnostic"]["over_twice_cpu"] for row in blocks.values()),
                median_ratio=median(row["ratio"] for row in blocks.values()),
                median_balanced=median(x["balanced"] for x in wall),
                slowest_balanced=min(x["balanced"] for x in wall),
                interval_above_one=sum(x["interval95"][0] > 1 for x in wall),
                windows_120=windows, blocks=blocks)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("first", type=Path)
    parser.add_argument("repeat", type=Path)
    parser.add_argument("--samples", type=int, choices=(STANDARD, LONG), default=STANDARD)
    parser.add_argument("--measure", action="store_true", help="build in two new directories")
    parser.add_argument("--base", type=Path)
    parser.add_argument("--kernel", type=Path)
    parser.add_argument("--require-faster", action="store_true")
    args = parser.parse_args()
    if args.measure:
        if not args.base or not args.kernel:
            parser.error("measurement needs --base and --kernel")
        if args.first.resolve() == args.repeat.resolve() or args.first.exists() or args.repeat.exists():
            parser.error("use distinct new directories")
        for root in (args.first, args.repeat):
            matched.measure(root, args.base, collected.BUILD, args.kernel, samples=args.samples)
    elif args.base or args.kernel:
        parser.error("replay reads only the two study directories")
    result = replay(args.first, args.repeat, args.samples)
    print(json.dumps(result, allow_nan=False, indent=2))
    if (args.measure or args.require_faster) and result["joint"] != 36:
        raise SystemExit(2)


if __name__ == "__main__":
    main()
