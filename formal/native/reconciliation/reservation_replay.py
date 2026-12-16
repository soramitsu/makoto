#!/usr/bin/env python3
"""Replay the bounded reservation prefix of a checked Apple ARM64 relink.

--observed is the boundary_probe.py output directory. Optionally compare a
second relink with --fresh. Both are read as data. Never run a retained image.
"""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

if __package__:
    from . import reservation_image as source, reservation_run as machine
else:
    import reservation_image as source
    import reservation_run as machine

require = machine.require
ALLOCATIONS = "2ad486d252d596b0e70ac9b3403a087c83a40387364e440e321fc19ecda7bd00"
RANGES = ((0, 0), (1, 65534), (65535, (1 << 64) - 1))
# Instruction counts by failed allocation, with success last.
STEPS = (134, 187, 240, 292, 375, 438, 503, 567, 545)


def encode(data):
    return (json.dumps(data, indent=2, sort_keys=True, allow_nan=False) + "\n").encode("ascii")


def projection(image, raw):
    """Compare the observer at the same *capacity*, irrespective of producer length.

    The instrumented Rust caller accepts variable widths and drops the buffers
    on exit. At word 25 the bounded caller still owns successful reservations.
    Invalid widths cannot be supplied to this fixed-width specialization.
    """
    require(sha256(raw).hexdigest() == ALLOCATIONS, "different allocation report")
    counts = Counter()
    for row in json.loads(raw)["cases"]:
        width = row["width"]
        if not 1 <= width <= 65535:
            counts["invalid_width_excluded"] += 1
            continue
        cap = min(width, row["len"])
        fail = row["fail_on_request"] - 1 if cap and row["fail_on_request"] else None
        case = machine.simulate(image, cap, cap, fail)
        require(case["requests"] == row["requests"] and
                case["bytes"] == [row["peak_requested_bytes"]]*2, "observer requests")
        if fail is None:
            require(case["edge"] == 25 and case["releases"] == 0 and
                    case["requests"] == row["released"], "observer success")
            counts["successful_reservations"] += 1
        else:
            require(case["edge"] == 270 and case["releases"] == row["released"] and
                    row["reads"] == 0 and row["code"] is None, "observer failure")
            counts["failed_reservations"] += 1
    require(counts == {"invalid_width_excluded": 3, "successful_reservations": 17,
                       "failed_reservations": 32}, "observer cases")
    return dict(counts)


def paths(image):
    covered = Counter()
    cases = []
    next_length = 0
    for lo, hi in RANGES:
        require(lo == next_length and lo <= hi, "gap or overlap in length partition")
        next_length = hi + 1
        for k in ([*range(8), None] if lo else [None]):
            run = machine.simulate(image, lo, hi, k)
            steps = STEPS[8 if k is None else k] if lo else 90
            peak = 1056 if not lo else (1136 if k is not None and k < 4 else 1200)
            require(run["instructions"] == steps and run["peak"] == peak, "instruction or stack count")
            live = (8 if k is None else k) if lo else 0
            stride = (0, 1, 9, 17, 25, 33, 41, 49, 50)[live]
            require(run["bytes"] == [min(n, 65535)*stride for n in (lo, hi)], "allocated bytes")
            trace = run.pop("trace")
            covered.update(trace)
            cases.append({"length": [lo, hi], "failure_index": k,
                          "trace_sha256": sha256(encode(trace)).hexdigest(), **run})
    require(next_length == 1 << 64, "incomplete length domain")
    coverage = {}
    for name in ("bounded", "scratch", "try_reserve_exact", "finish_grow", "drop"):
        words = 25 if name == "bounded" else len(image[name][1])
        hits = [covered[name, i] for i in range(words)]
        coverage[name] = {"words": words, "visited": words-hits.count(0),
                          "unreached": [i for i, n in enumerate(hits) if not n], "counts": hits}
    require(sum(sum(r["counts"]) for r in coverage.values()) ==
            sum(r["instructions"] for r in cases), "coverage accounting")
    require([row["visited"] for row in coverage.values()] == [25, 193, 31, 41, 37],
            "unexpected reservation coverage")
    return {"cases": cases, "coverage": coverage}


def replay(directory, fresh=None, controls=False):
    image = source.load(directory / "project")
    raw = (directory / "allocation.json").read_bytes()
    result = paths(image)
    result["sources"] = [sha256((directory / "project").read_bytes()).hexdigest()]
    result["allocation_sha256"] = ALLOCATIONS
    result["observer"] = projection(image, raw)
    if fresh is not None:
        require(not (directory / "project").samefile(fresh / "project"), "expected a separate relink")
        require(source.load(fresh / "project") == image, "different reservation code")
        require((fresh / "allocation.json").read_bytes() == raw, "different fresh observation")
        result["sources"].append(sha256((fresh / "project").read_bytes()).hexdigest())
    if controls:
        if __package__:
            from . import reservation_controls
        else:
            import reservation_controls
        result["controls"] = reservation_controls.check(image)
        require(len(result["controls"]) == 41, "reservation mutations")
    return result


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--observed", type=Path, required=True)
    p.add_argument("--fresh", type=Path)
    p.add_argument("--controls", action="store_true")
    p.add_argument("--output", type=Path, required=True)
    args = p.parse_args()
    report = replay(args.observed, args.fresh, args.controls)
    with args.output.open("xb") as out:
        out.write(encode(report))
    print("Interval paths", len(report["cases"]))
    for name, row in report["coverage"].items():
        print(name, row["visited"], "of", row["words"])
    print("Rejected edits", len(report.get("controls", [])))
    print("Report SHA-256", sha256(encode(report)).hexdigest())
