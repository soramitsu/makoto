"""Report the region search study from its archives, using only the standard library.

landscapes.py reports the landscape trials. This file covers the integer
ranges, the live COCO comparison and both timing runs.
"""

import argparse
import csv
import gzip
from collections import defaultdict
from itertools import product
from math import exp, log
from pathlib import Path
from statistics import median

import ranges
from landscapes import CONTROLS

HERE = Path(__file__).with_name("regions")
TARGETS = "50", "90", "99"


def rows(path):
    with (gzip.open if path.suffix == ".gz" else open)(path, "rt", newline="") as data:
        yield from csv.DictReader(data)


def integer_ranges(path):
    """Pair both solvers with the archived searches at each target."""
    runs = []
    for file in (ranges.ARCHIVE, path):
        with (gzip.open if file.suffix == ".gz" else open)(file, "rt", newline="") as data:
            runs.append(ranges.read_trials(data))
    before, after = runs
    if any(before[k] != after[k] for k in before if k[3] == "Random"):
        raise ValueError("the two versions saw different problems")
    print("Integer ranges, 256 calls: hits and mean calls, previous / current")
    for family in (*ranges.LINES, *ranges.BLOCKS, "all"):
        for target in ranges.TARGETS:
            keys = [k for k in before if k[3] == "Makoto" and k[4] == target
                    and family in (k[0], "all")]
            pairs = [(before[k], after[k]) for k in keys]
            hits = [sum(p[i][1] is not None for p in pairs) for i in (0, 1)]
            mean = [sum(p[i][0] for p in pairs) / len(pairs) for i in (0, 1)]
            lost = sum(a[1] is not None and b[1] is None for a, b in pairs)
            sooner, later = (sum(s * (a[0] - b[0]) > 0 for a, b in pairs) for s in (1, -1))
            print(f"{family:>10} {target}% n={len(pairs):<5}{hits[0]:5} / {hits[1]:<5}"
                  f"{mean[0]:7.2f} / {mean[1]:<7.2f} {lost:3} lost {sooner:4} sooner {later:4} later")


def coco(path):
    """Compare fresh instances, then the archived ones with other optimizers."""
    runs = defaultdict(dict)
    for r in rows(path):
        key = int(r["d"]), int(r["f"]), int(r["instance"])
        if r["version"] in runs[key]:
            raise ValueError(f"duplicate trial {key}")
        runs[key][r["version"]] = r
    archive = defaultdict(dict)
    for r in rows(HERE.parent / "trials.csv.gz"):
        key = int(r["d"]), int(r["f"]), int(r["instance"])
        if key in runs:
            archive[r["solver"]][key] = r
            if r["f0"] != runs[key]["previous"]["f0"]:
                raise ValueError(f"unmatched problem {key}")
    for key, r in archive.pop("Makoto").items():
        # The previous solver still repeats its archived searches.
        if any(r[c] != runs[key]["previous"][c] for c in ("best", "n50", "n90", "n99")):
            raise ValueError(f"unreproduced trial {key}")
    hit = lambda r, t, n: r[f"n{t}"] != "" and int(r[f"n{t}"]) <= n
    for name, dimensions, instances, others in (
            ("fresh instances 111-115", (3, 5, 10), range(111, 116), {}),
            ("fresh instances 111-115", (20, 40, 80, 160), range(111, 116), {}),
            ("archived instances 11-15", (20, 40, 80, 160), range(11, 16), archive)):
        keys = list(product(dimensions, range(1, 25), instances))
        if any(set(runs[k]) != {"previous", "current"} for k in keys):
            raise ValueError("incomplete COCO trials")
        print(f"\nCOCO, {name}: hits by 64 / 256 / 1024 calls at 50%, 90% and 99%")
        table = {v: {k: runs[k][v] for k in keys} for v in ("previous", "current")} | others
        for solver, trials in table.items():
            counts = [" / ".join(f"{sum(hit(trials[k], t, n) for k in keys):3}"
                                 for n in (64, 256, 1024)) for t in TARGETS]
            print(f"{solver:>9}  " + "   ".join(counts))
        for d in dimensions:
            line = [f"{d:>8}D"]
            for n in (64, 256, 1024):
                gaps = [tuple(float(runs[k][v][f"gap{n}"]) for v in ("previous", "current"))
                        for k in keys if k[0] == d]
                ratio = exp(sum(log(max(b, 1e-9) / max(a, 1e-9)) for a, b in gaps) / len(gaps))
                line.append(f"{n} calls: {sum(b < a for a, b in gaps)} better, "
                            f"{sum(b > a for a, b in gaps)} worse, gap ratio {ratio:.2f}")
            print(" | ".join(line))


def searches(path):
    """Median wall time of each search to the 90% target over the rounds."""
    trials = defaultdict(lambda: defaultdict(list))
    calls = {}
    for r in rows(path):
        case = r["set"], r["family"], r["space"], int(r["axes"]), int(r["instance"])
        if calls.setdefault((case, r["version"]), int(r["calls"])) != int(r["calls"]):
            raise ValueError(f"inconsistent repeats for {case}")
        if r["family"] not in CONTROLS:
            trials[case][r["version"]].append(int(r["ns"]))
    groups = defaultdict(list)
    for case, times in trials.items():
        pair = [(median(times[v]), calls[case, v]) for v in ("previous", "current")]
        for group in (f"{case[3]} axes", "all"):
            groups[group].append(pair)
    print("\nTime to a tenth of the first cost, or the 1,024-call cap: previous / current")
    for group, pairs in sorted(groups.items(), key=lambda g: (g[0] == "all", len(g[0]), g[0])):
        (t0, n0), (t1, n1) = (tuple(sum(p[i][j] for p in pairs) for j in (0, 1)) for i in (0, 1))
        ratio = median(b[0] / a[0] for a, b in pairs)
        print(f"{group:>9} n={len(pairs):<5} total {t0 / 1e6:8.1f} / {t1 / 1e6:8.1f} ms, "
              f"calls {n0:7} / {n1:7}, median case ratio {ratio:.2f}")


def overhead(path):
    """Thread CPU time per call, less the objective replayed on its own."""
    trials = defaultdict(list)
    for r in rows(path):
        n = int(r["calls"])
        trials[int(r["axes"]), int(r["budget"]), r["version"], r["instance"]].append(
            ((int(r["cpu_ns"]) - int(r["objective_cpu_ns"])) / n, int(r["objective_cpu_ns"]) / n))
    print("\nOptimizer CPU per call in ns, median of three problems: previous / current (objective)")
    budgets = sorted({k[1] for k in trials})
    for d in sorted({k[0] for k in trials}):
        cells = []
        for budget in budgets:
            own, both = {}, []
            for version in ("previous", "current"):
                runs = [v for k, v in trials.items() if k[:3] == (d, budget, version)]
                own[version] = median(median(x for x, _ in run) for run in runs)
                both.extend(y for run in runs for _, y in run)
            cells.append(f"{budget} calls {own['previous']:6.0f} / {own['current']:<5.0f}"
                         f"({median(both):.0f})")
        print(f"{d:>5} axes: " + "  ".join(cells))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("ranges", "coco", "searches", "overhead"):
        parser.add_argument(f"--{name}", type=Path, default=HERE / f"{name}.csv.gz")
    args = parser.parse_args()
    integer_ranges(args.ranges)
    coco(args.coco)
    searches(args.searches)
    overhead(args.overhead)


if __name__ == "__main__":
    main()
