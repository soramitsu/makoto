#!/usr/bin/env python3
"""Read two-arm slice and three-arm chain trials without executing the bundle.

Use alongside grouped_runs.py for the full provenance and accuracy checks.
Each estimate weights every position in the scheduled rotation equally.
The limits assume independent, stationary observations within each position.
They describe a single clock in one run, without correcting for searching
across different inputs, runs or implementations. Serial load can violate
the assumptions. No comparison gate uses these diagnostics.
"""
import argparse
import csv
from hashlib import file_digest
from itertools import groupby
import json
from math import exp, log
from pathlib import Path
from statistics import geometric_mean, median


MIXES = "retail balanced payment95 maintenance95 carry mismatch overflow".split()
SLICE = "MR RM RM MR".split()
CHAIN = "MCR CRM RMC MRC RCM CMR".split()
MIX_HEADER = "mix,trial,order,makoto_ns,rust_ns,makoto_cpu_ns,rust_cpu_ns"
CHAIN_HEADER = ("trial,order,receipts,makoto_ns,rust_columns_ns,rust_receipts_ns,"
                "makoto_cpu_ns,rust_columns_cpu_ns,rust_receipts_cpu_ns")


def central_rank(n, positions):
    """Zero-based lower endpoint for a simultaneous two-sided sign interval.

    For each slot, P(X <= rank) <= .05 / (2 * positions) for X ~ Bin(n, .5).
    A union bound covers all medians in this row even if different positions
    in one cycle are dependent. Very short traces have no finite interval.
    """
    term, total = 1, 0
    scale = 1 << n
    for i in range(n):
        total += term
        if 40 * positions * total > scale:
            return i - 1 if i else None
        term = term * (n - i) // (i + 1)


def estimate(ratios, orders):
    """Geometric mean of within-slot medians on a log speedup scale."""
    width = len(orders)
    slots = [sorted(ratios[i::width]) for i in range(width)]
    rank = central_rank(len(slots[0]), width)
    values = [exp(median(map(log, col))) for col in slots]
    rust = "C" if orders == CHAIN else "R"
    before = [o.index("M") < o.index(rust) for o in orders]
    return {
        "pooled": median(ratios),
        "balanced": geometric_mean(values),
        "interval95": None if rank is None else
            [geometric_mean(col[i] for col in slots) for i in (rank, -rank - 1)],
        "makoto_first": geometric_mean(v for v, b in zip(values, before) if b),
        "rust_first": geometric_mean(v for v, b in zip(values, before) if not b),
        "positions": values,
    }


def summarize(rows, mix, samples):
    orders = CHAIN if mix == "chain" else SLICE
    wall, cpu = [], []
    delayed = 0
    for i, row in enumerate(rows):
        order, trial = orders[i % len(orders)], str(i + 1)
        prefix = [trial, order, "1000000"] if mix == "chain" else [mix, trial, order]
        if row[:3] != prefix or len(row) != 3 + 2 * len(order):
            raise ValueError(f"unexpected {mix} trial {trial}")
        if any(not s.isdecimal() or len(s) > 20 or int(s) <= 0 for s in row[3:]):
            raise ValueError(f"invalid {mix} clock at trial {trial}")
        # The third arm is the separate Rust receipts port. Compare columns.
        clocks = list(map(int, row[3:]))
        mw, rw = clocks[:2]
        mc, rc = clocks[len(order):len(order) + 2]
        delayed += mw > 2 * mc or rw > 2 * rc
        wall.append(rw / mw)
        cpu.append(rc / mc)
    if not wall or len(wall) % len(orders) or (samples is not None and len(wall) != samples):
        raise ValueError(f"incomplete {mix} trial set")
    return {"pairs": len(wall), "over_twice_cpu": delayed, "orders": orders,
            "wall": estimate(wall, orders), "cpu": estimate(cpu, orders)}


def analyze(path, samples=None):
    result = {}
    with path.open(encoding="ascii", newline="") as f:
        reader = csv.reader(f, strict=True)
        header = next(reader, [])
        if header == CHAIN_HEADER.split(","):
            return {"chain": summarize(reader, "chain", samples)}
        if header != MIX_HEADER.split(","):
            raise ValueError("unknown trial header")
        groups = groupby(reader, key=lambda row: row[0] if row else None)
        for mix in MIXES:
            label, rows = next(groups, (None, ()))
            if label != mix:
                raise ValueError(f"expected {mix} trials")
            result[mix] = summarize(rows, mix, samples)
            samples = result[mix]["pairs"]
        if next(groups, None) is not None:
            raise ValueError("extra trials")
    return result


def archive(root, primary="grouped-run"):
    result, seen = {}, set()
    paths = {"original/primary": root / primary}
    for control in ("headroom", "local", "difference"):
        base = root / "comparisons" / control
        for run in ("first", "repeat"):
            paths[f"{control}/{run}/chain"] = base / "chain" / run
            paths[f"{control}/{run}/slices"] = base / run
    samples = None
    for key, folder in paths.items():
        manifest = json.loads((folder / "manifest.json").read_text())
        path = folder / "trials.csv"
        with path.open("rb") as f:
            digest = file_digest(f, "sha256").hexdigest()
        if digest != manifest["files"]["trials.csv"] or digest in seen:
            raise ValueError(f"changed or repeated trials in {key}")
        seen.add(digest)
        n = manifest["samples"]
        if type(n) is not int or n <= 0 or (samples is not None and n != samples):
            raise ValueError(f"unexpected sample count in {key}")
        samples = n
        data = analyze(path, n)
        expected = MIXES if key.endswith("/slices") else ["chain"]
        if list(data) != expected:
            raise ValueError(f"wrong trial format in {key}")
        result[key] = data
    return result


def markdown(results):
    lines = [
        "# Paired timing diagnostics",
        "",
        "Speedups are Rust columns time divided by Makoto time. Above one favors Makoto.",
        "Each scheduled position contributes its median log speedup with equal weight.",
        "M and R first indicate which column implementation ran earlier in the pair.",
        "The last column counts pairs where either elapsed time exceeded twice its",
        "thread CPU time. All pairs are included.",
        "",
        "The 95% intervals use sign limits adjusted across positions for each clock",
        "and row. They assume independent, stable samples within each position.",
        "Serial load can violate this assumption. A dash indicates too few cycles.",
        "",
        "| Trial | Input | Elapsed [95%] | M first | R first | CPU [95%] | >2× CPU |",
        "| --- | --- | ---: | ---: | ---: | ---: | ---: |",
    ]

    def limits(stats):
        interval = stats["interval95"]
        bounds = "[{:.4f}, {:.4f}]".format(*interval) if interval else "—"
        return f"{stats['balanced']:.4f} {bounds}"

    for trial, data in results.items():
        for name, record in data.items():
            wall = record["wall"]
            lines.append(f"| {trial} | {name} | {limits(wall)} | {wall['makoto_first']:.4f} "
                         f"| {wall['rust_first']:.4f} | {limits(record['cpu'])} "
                         f"| {record['over_twice_cpu']}/{record['pairs']} |")
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--archive", type=Path, help="root containing the primary and comparisons")
    mode.add_argument("--csv", type=Path, help="one trial file without manifest checks")
    parser.add_argument("--primary", default="grouped-run", help="primary directory under archive")
    parser.add_argument("--markdown", action="store_true")
    args = parser.parse_args()
    report = archive(args.archive, args.primary) if args.archive else {"csv": analyze(args.csv)}
    if args.markdown:
        print(markdown(report), end="")
    else:
        print(json.dumps(report, indent=2, allow_nan=False))
