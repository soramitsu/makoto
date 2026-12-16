#!/usr/bin/env python3
"""Replay only the workloads shared by all three deferred studies.

This reader uses raw integer clocks and exact rational medians. It does
not import the benchmark, its statistics helpers, or any archived code.
The primary timing and the extra seed trials are outside this comparison.
"""
import argparse
import csv
from fractions import Fraction
import json
from pathlib import Path
from statistics import median

MIXES = ("retail", "balanced", "payment95", "maintenance95", "carry", "mismatch", "overflow")
SLICES = ("MR", "RM", "RM", "MR")
CHAIN = ("MCR", "CRM", "RMC", "MRC", "RCM", "CMR")
SAMPLES = 120
STUDIES = ("arm/validation", "arm/retest", "chains")


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def clocks(path, chain):
    order = CHAIN if chain else SLICES
    rust = "rust_columns" if chain else "rust"
    names = ("chain",) if chain else MIXES
    with path.open(encoding="ascii", newline="") as handle:
        data = list(csv.DictReader(handle))
    require(len(data) == SAMPLES * len(names), "wrong trial count")
    blocks = {}
    for i, name in enumerate(names):
        block = []
        for j, row in enumerate(data[i * SAMPLES:(i + 1) * SAMPLES]):
            require(None not in row and row["trial"] == str(j + 1) and row["order"] == order[j % len(order)],
                    "wrong trial order")
            if chain:
                require(row["receipts"] == "1000000", "wrong chained length")
            else:
                require(row["mix"] == name, "wrong distribution")
            fields = [row[key + suffix] for suffix in ("_ns", "_cpu_ns") for key in ("makoto", rust)]
            require(all(n and n.isdecimal() and int(n) > 0 for n in fields), "bad duration")
            block.append(tuple(map(int, fields)))
        blocks[name] = tuple(block)
    return blocks


def summary(block):
    result = {"over_twice_cpu": sum(m > 2 * mc or r > 2 * rc for m, r, mc, rc in block)}
    for offset, clock in ((0, "wall"), (2, "cpu")):
        ratios = [Fraction(r[offset + 1], r[offset]) for r in block]
        wins = sum(r > 1 for r in ratios)
        value = median(ratios)
        result[clock] = {"wins": wins, "rust_over_makoto": float(value),
                         "passed": value > 1 and wins * 2 > len(block)}
    return result


def check(root):
    seen = set()
    controls = {}
    for key in ("delta", "difference"):
        cases = {}
        for study in STUDIES:
            folder = root / study / "study/comparisons" / key
            for trial in ("first", "repeat"):
                for chain in (False, True):
                    files = folder / "chain" if chain else folder
                    for mix, block in clocks(files / trial / "trials.csv", chain).items():
                        require(block not in seen, "repeated timing block")
                        seen.add(block)
                        cases.setdefault(trial + "/" + mix, {})[study] = summary(block)
        require(len(cases) == 16 and all(tuple(c) == STUDIES for c in cases.values()), "missing workload")
        report = {"cases": cases}
        for clock in ("wall", "cpu"):
            misses = {study: sorted(name for name, case in cases.items() if not case[study][clock]["passed"])
                      for study in STUDIES}
            report[clock] = {"missed": misses,
                             "passed_every_time": len(cases) - len(set().union(*misses.values()))}
        controls[key] = report
    return {"pairs": len(seen) * SAMPLES, "controls": controls}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, required=True)
    print(json.dumps(check(parser.parse_args().archive), sort_keys=True, indent=2, allow_nan=False))
