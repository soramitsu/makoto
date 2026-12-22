"""Validate and compare the landscape trials using only the standard library.

The archives omit the last column, the improvement curves. They keep each
case's count of evaluation prefixes with a lower or higher best cost instead.
"""

import argparse
import csv
import gzip
from collections import defaultdict
from math import ceil
from pathlib import Path

HERE = Path(__file__).with_name("regions")
TARGETS = 50, 90, 99
BUDGETS = 16, 32, 64, 128, 256, 512, 1024
CAP = BUDGETS[-1]
CONTROLS = "needle", "hash"
WIDTH = "odd", "pin", "u32"
SETS = {
    "tuning": (("sphere", "valley", "ridge", "wells", "ripple", "rripple", "bend", "decoy",
                "steps", "cliff", "sparse", "pairs", "abs", "needle"),
               WIDTH, (2, 4, 6, 8, 12, 24, 48, 96), 3),
    "fresh": (("balance", "moguls", "shelf", "craters", "cusp", "fence", "weave", "braid"),
              ("u8", "u32", "u128", "odd", "pin", "signed"), (2, 3, 4, 6, 9, 13, 20, 40, 100), 3),
    "unseen": (("chebyshev", "ladder", "lunar", "groove", "checker", "product", "saddle",
                "lock", "ring", "hash"),
               (*WIDTH, "u8", "u16", "u64", "u128"), (2, 3, 5, 8, 10, 16, 32, 64, 128), 3),
}
SETS["signed"] = SETS["tuning"][0] + SETS["unseen"][0], ("signed",), (3, 7, 14, 28, 56), 4
# These midpoints already lie on the lowest terrace.
SOLVED = {("tuning", "steps", "odd", 2, i) for i in (1, 3)}


def expected():
    return {(name, family, space, d, i)
            for name, (families, spaces, axes, count) in SETS.items()
            for family in families for space in spaces for d in axes
            for i in range(1, count + 1)} - SOLVED


def read_trials(data):
    """Return first hits and any improvement curves by case and solver."""
    trials = {}
    starts = {}
    for row in csv.DictReader(data):
        case = row["set"], row["family"], row["space"], int(row["axes"]), int(row["instance"])
        key = *case, row["solver"]
        initial, best, calls = (int(row[k]) for k in ("initial", "best", "calls"))
        if key in trials or starts.setdefault(case, initial) != initial:
            raise ValueError(f"duplicate or mismatched trial {key}")
        if not (0 < initial < 2**128 and 0 <= best <= initial and 1 <= calls <= CAP):
            raise ValueError(f"invalid cost or calls for {key}")
        hits = tuple(int(row[f"n{t}"]) if row[f"n{t}"] else None for t in TARGETS)
        for target, hit in zip(TARGETS, hits):
            # The exact integers decide a hit.
            if (hit is not None) != (best <= initial // (100 // (100 - target))):
                raise ValueError(f"inconsistent hit at {target}% for {key}")
            if hit is not None and not 1 < hit <= calls:
                raise ValueError(f"invalid first hit for {key}")
        if any(b and (not a or a > b) for a, b in zip(hits, hits[1:])):
            raise ValueError(f"unordered hits for {key}")
        curve = [(int(n), float(gap)) for n, gap in
                 (p.split(":") for p in (row.get("curve") or "").split())]
        if curve:
            numbers, gaps = zip(*curve)
            if (curve[0] != (1, 1.) or numbers[-1] > calls
                    or any(a >= b for a, b in zip(numbers, numbers[1:]))
                    or any(a < b for a, b in zip(gaps, gaps[1:]))
                    or any(h and h not in numbers for h in hits)):
                raise ValueError(f"inconsistent improvements for {key}")
        trials[key] = hits, curve
    if starts.keys() != expected() or len(trials) != 2 * len(starts):
        raise ValueError("incomplete or unexpected landscape matrix")
    return trials


def load(path, read=read_trials):
    with (gzip.open if path.suffix == ".gz" else open)(path, "rt", newline="") as data:
        return read(data)


def quantile(values, q):
    """The smallest value with at least a share q at or below it."""
    return sorted(values)[ceil(q * len(values)) - 1]


def cost(hit):
    return CAP if hit is None else hit


def groups(name, by):
    """Group the cases of a set, leaving out the two hopeless controls."""
    field = {"family": 1, "space": 2, "axes": 3}[by]
    result = defaultdict(list)
    for case in sorted(expected()):
        if case[0] == name:
            if case[1] not in CONTROLS:
                result["all"].append(case)
                result[case[field]].append(case)
            elif by == "family":
                result[case[1]].append(case)
    return result


def summarize(runs, name, by):
    """Yield hits by budget, mean calls and quantiles of the calls on hits."""
    for group, cases in groups(name, by).items():
        for t, target in enumerate(TARGETS):
            for solver, run in runs.items():
                hits = [run[c][0][t] for c in cases]
                found = [h for h in hits if h is not None]
                yield (name, group, target, solver, len(cases),
                       *(sum(h <= n for h in found) for n in BUDGETS),
                       len(cases) - len(found), f"{sum(map(cost, hits)) / len(hits):.2f}",
                       *(quantile(found, q) if found else "" for q in (.5, .9)))


def prefixes(before, after):
    """Count the evaluation prefixes on which each best cost is lower."""
    better = worse = 0
    steps = sorted({n for n, _ in before} | {n for n, _ in after}) + [CAP + 1]
    a, b = dict(before), dict(after)
    x = y = 1.
    for n, end in zip(steps, steps[1:]):
        x, y = a.get(n, x), b.get(n, y)
        better += (end - n) * (y < x)
        worse += (end - n) * (y > x)
    return better, worse


PREFIXES = "set", "family", "space", "axes", "instance", "better", "worse"


def read_prefixes(data):
    counts = {}
    rows = csv.reader(data)
    if tuple(next(rows, ())) != PREFIXES:
        raise ValueError("unexpected prefix columns")
    for row in rows:
        case = *row[:3], int(row[3]), int(row[4])
        counts[case] = better, worse = int(row[5]), int(row[6])
        if min(better, worse) < 0 or better + worse > CAP:
            raise ValueError(f"invalid prefix counts for {case}")
    if counts.keys() != expected():
        raise ValueError("incomplete prefix counts")
    return counts


def compare(previous, current, by_case, name):
    """Pair the versions on every case and list each lost hit."""
    cases = [c for c in sorted(expected()) if c[0] == name and c[1] not in CONTROLS]
    counts = [by_case[c] for c in cases]
    print(f"{name}: {sum(b > w for b, w in counts)} cases ahead on more prefixes, "
          f"{sum(b < w for b, w in counts)} behind, "
          f"{sum(b == w for b, w in counts)} even")
    for t, target in enumerate(TARGETS):
        pairs = [(c, previous[c][0][t], current[c][0][t]) for c in cases]
        gained = sum(a is None and b is not None for _, a, b in pairs)
        lost = [(c, a) for c, a, b in pairs if a is not None and b is None]
        print(f"  {target}%: {gained} new hits, {len(lost)} lost, "
              f"{sum(cost(b) < cost(a) for _, a, b in pairs)} sooner, "
              f"{sum(cost(b) > cost(a) for _, a, b in pairs)} later")
        by_family = defaultdict(int)
        for case, _ in lost:
            by_family[case[1]] += 1
        if lost:
            print("    lost:", ", ".join(f"{f} {n}" for f, n in sorted(by_family.items())))
        yield from ((name, target, *case[1:], hit) for case, hit in lost)


def solvers(previous, current):
    pick = lambda run, solver: {k[:-1]: v for k, v in run.items() if k[-1] == solver}
    random = pick(current, "Random")
    if random != pick(previous, "Random"):
        raise ValueError("the two versions saw different problems")
    return {"random": random, "previous": pick(previous, "Makoto"),
            "current": pick(current, "Makoto")}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--previous", type=Path, default=HERE / "landscapes-previous.csv.gz")
    parser.add_argument("--current", type=Path, default=HERE / "landscapes.csv.gz")
    parser.add_argument("--prefixes", type=Path, default=HERE / "prefixes.csv.gz",
                        help="per-case counts to read, or to write if both runs have curves")
    parser.add_argument("--by", choices=("family", "space", "axes"), default="family")
    parser.add_argument("--summary", type=Path, help="write the full table as CSV")
    parser.add_argument("--losses", type=Path, help="write every lost hit as CSV")
    args = parser.parse_args()
    runs = solvers(load(args.previous), load(args.current))
    previous, current = runs["previous"], runs["current"]
    if all(run[c][1] for run in (previous, current) for c in run):
        counts = {c: prefixes(previous[c][1], current[c][1]) for c in sorted(current)}
        with args.prefixes.open("x", newline="") as data:
            writer = csv.writer(data, lineterminator="\n")
            writer.writerow(PREFIXES)
            writer.writerows((*c, *n) for c, n in counts.items())
    else:
        counts = load(args.prefixes, read_prefixes)
    lost = [row for name in SETS for row in compare(previous, current, counts, name)]
    if args.losses:
        with args.losses.open("w", newline="") as data:
            writer = csv.writer(data, lineterminator="\n")
            writer.writerow(("set", "target_pct", "family", "space", "axes", "instance",
                             "previous_first_hit"))
            writer.writerows(lost)
    header = ("set", "group", "target_pct", "solver", "cases", *(f"hits{n}" for n in BUDGETS),
              "misses", "mean_calls", "median_hit", "p90_hit")
    if args.summary:
        with args.summary.open("w", newline="") as data:
            writer = csv.writer(data, lineterminator="\n")
            writer.writerow(header)
            for by in ("family", "space", "axes"):
                writer.writerows(row for name in SETS for row in summarize(runs, name, by)
                                 if by == "family" or row[1] != "all")
    for name in SETS:
        print(f"\n{name}, hits by {'/'.join(map(str, BUDGETS))} calls | misses | mean calls"
              " | median and 90th percentile of hits")
        for row in summarize(runs, name, args.by):
            _, group, target, solver, cases, *hits, misses, mean, mid, tail = row
            print(f"{group!s:>10} {target}% {solver:<8} n={cases:<5}"
                  + " ".join(f"{h:5}" for h in hits)
                  + f" | {misses:5} | {mean:>7} | {mid:>4} {tail:>4}")


if __name__ == "__main__":
    main()
