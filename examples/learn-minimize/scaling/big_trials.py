#!/usr/bin/env python3
"""Summarize the arbitrary-precision benchmark as Markdown tables.

    python3 -S big_trials.py            # the archived held-out runs
    python3 -S big_trials.py FILE.csv   # rows from `minimize_big -- --csv`

Every family, width and dimension in the input is included. A run that misses
a level counts as slower than any hit, so `>` marks a median or 90th
percentile beyond the budget.
"""
import csv
import gzip
import statistics
import sys
from collections import defaultdict
from pathlib import Path

ARCHIVE = Path(__file__).with_name("big")
NAMES = {"random": "Random", "lines": "Previous", "model": "Current", "guided": "Displaced guide",
         "unrelated": "Unrelated guide", "opposite": "Negated guide"}
MISS = float("inf")


def read(path):
    opener = gzip.open if path.suffix == ".gz" else open
    with opener(path, "rt") as f:
        rows = list(csv.DictReader(f))
    seen = set()
    for r in rows:
        key = r["family"], int(r["bits"]), int(r["dimensions"]), int(r["case"]), r["method"]
        if key in seen:
            raise ValueError(f"repeated trial {key}")
        seen.add(key)
        r["bits"], r["dimensions"] = key[1:3]
        for level in ("hit_1pct", "hit_1e6", "hit_exact"):
            r[level] = int(r[level]) if r[level] else MISS
        r["ms"] = int(r["search_us"]) / 1000
    # Every method must have run on the same instances.
    trials = defaultdict(set)
    for *instance, method in seen:
        trials[method].add(tuple(instance))
    if len({frozenset(v) for v in trials.values()}) > 1:
        raise ValueError("the methods ran on different instances")
    return rows


def rank(values, share):
    # The smallest value that at least this share of the runs reached.
    values = sorted(values)
    return values[-(-len(values) * share // 100) - 1]


def cell(rows, level):
    calls = [r[level] for r in rows]
    hits = 100 * sum(c < MISS for c in calls) / len(calls)
    if not hits:
        return "0%"
    show = lambda c: ">" if c == MISS else str(c)
    return f"{hits:.0f}%, {show(rank(calls, 50))}, {show(rank(calls, 90))}"


def table(rows, by, title, methods):
    print(f"\n{title}\n")
    print("| " + " | ".join([*(b.capitalize() for b in by), "Search", "99% of the gap", "All but 10⁻⁶", "Exact minimum",
                             "Median gap left", "Median ms"]) + " |")
    print("| --- " * (len(by) + 1) + "| ---: " * 5 + "|")
    groups = defaultdict(list)
    order = []
    for r in rows:
        key = tuple(r[b] for b in by)
        if key not in order:
            order.append(key)
        groups[key, r["method"]].append(r)
    for key in order:
        for m in methods:
            g = groups[key, m]
            gap = statistics.median(float(r["log2_gap"]) for r in g)
            left = "0" if gap == -MISS else f"2^{round(gap)}"
            print("| " + " | ".join([*map(str, key), NAMES[m], *(cell(g, level) for level in ("hit_1pct", "hit_1e6", "hit_exact")),
                                     left, f"{statistics.median(r['ms'] for r in g):.2f}"]) + " |")


def wide(rows, by, title, columns, timed=()):
    """One row per group and one column for each (level, method) pair."""
    print(f"\n{title}\n")
    labels = {"hit_1pct": "99%", "hit_exact": "exact"}
    heads = [{"bits": "Bits", "dimensions": "Inputs", "family": "Family"}[b] for b in by]
    heads += [f"{NAMES[m]}, {labels[level]}" for level, m in columns] + [f"{NAMES[m]}, ms" for m in timed]
    print("| " + " | ".join(heads) + " |")
    print("| " + " | ".join("---" if h == "Family" else "---:" for h in heads) + " |")
    groups = defaultdict(list)
    for r in rows:
        groups[tuple(r[b] for b in by), r["method"]].append(r)
    for key in dict.fromkeys(k for k, _ in groups):
        cells = [cell(groups[key, m], level) for level, m in columns]
        cells += [f"{statistics.median(r['ms'] for r in groups[key, m]):.2f}" for m in timed]
        print("| " + " | ".join([*map(str, key), *cells]) + " |")


def guides(rows, methods):
    print("\nGuides by family\n")
    print("| Family | Threshold | No guide | Displaced | Unrelated | Negated |")
    print("| --- | --- | ---: | ---: | ---: | ---: |")
    groups = defaultdict(list)
    for r in rows:
        groups[r["family"], r["method"]].append(r)
    for family in dict.fromkeys(f for f, _ in groups):
        for label, level in (("99%", "hit_1pct"), ("exact", "hit_exact")):
            print(f"| {family} | {label} | " + " | ".join(cell(groups[family, m], level) for m in methods) + " |")


def main():
    paths = [Path(p) for p in sys.argv[1:]] or [ARCHIVE / f"{n}.csv.gz" for n in ("trials", "guides", "pools")]
    for path in paths:
        rows = read(path)
        methods = [m for m in NAMES if any(r["method"] == m for r in rows)]
        bounded = [r for r in rows if r["family"] != "unbounded"]
        budget = max(int(r["calls"]) for r in rows)
        each = len(rows) // len(methods)
        print(f"\n# {path.name}: {each} instances, {budget} calls each")
        table(bounded, ["family"], "By family", methods)
        pairs = [(level, m) for level in ("hit_1pct", "hit_exact") for m in methods]
        both = [(level, m) for level, m in pairs if m != "random"]
        if "guided" in methods:
            guides(bounded, methods)
        elif "random" in methods:
            wide(bounded, ["family"], "Every search by family", pairs)
            wide(bounded, ["family", "dimensions"], "Previous and current search by family and inputs", both)
            scaling = [("hit_1pct", "random"), *both]
            wide(bounded, ["bits"], "Scaling with magnitude", scaling, ("lines", "model"))
            wide(bounded, ["dimensions"], "Scaling with dimension", scaling, ("lines", "model"))
        elif "lines" in methods:
            wide(bounded, ["family", "dimensions"], "Previous and current search by family and inputs", both)
        table(bounded, ["family", "dimensions"], "By family and dimension", methods)
        table(bounded, ["bits"], "By magnitude", methods)
        table(bounded, ["dimensions"], "By dimension", methods)
        endless = [r for r in rows if r["family"] == "unbounded"]
        if endless:
            print("\nUnbounded below\n\n| Bits | Dimensions | Search | Median bits of the best cost | Flagged | Median ms |")
            print("| ---: | ---: | --- | ---: | ---: | ---: |")
            for key in sorted({(r["bits"], r["dimensions"]) for r in endless}):
                for m in methods:
                    g = [r for r in endless if (r["bits"], r["dimensions"], r["method"]) == (*key, m)]
                    print(f"| {key[0]} | {key[1]} | {NAMES[m]} | {statistics.median(int(r['depth']) for r in g):.0f} | "
                          f"{sum(r['escaped'] == 'true' for r in g)}/{len(g)} | {statistics.median(r['ms'] for r in g):.1f} |")


main()
