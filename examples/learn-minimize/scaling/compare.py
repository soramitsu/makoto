"""Audit previous losses, evaluation costs and paired wall times with the standard library."""

import argparse
import csv
import gzip
import itertools
from collections import defaultdict
from math import comb
from pathlib import Path
from statistics import mean, median

from summarize import ARCHIVE, CHECKPOINTS, TARGETS, check_trial, read_trials, remaining


def versions(scaled):
    file = "scaled.csv.gz" if scaled else "trials.csv.gz"
    runs = []
    for folder in ("baseline", "blocks", "adaptive", "walsh", "ray", "projected", "recovery", "blended", "retraced", "."):
        rows = read_trials(ARCHIVE.parent / folder / file, full=True, scaled=scaled)
        runs.append({k[:3]: r for k, r in rows.items() if k[3] == "Makoto"})
    for key in runs[0]:
        if any(len({run[key][field] for run in runs}) != 1
               for field in ("seed", "budget", "f0", "fopt")):
            raise ValueError(f"unmatched problem {key}")
    return runs


def hits(run, target=50):
    return {k for k, r in run.items() if r[f"n{target}"]}


FOCUS = (16, 19, 24)


def subsets(run):
    multi = {k for k in run if k[1] >= 15}
    high = {k for k in multi if k[0] >= 320}
    yield "all", set(run)
    yield "f15-24", multi
    for d in (320, 640):
        yield f"multi{d}", {k for k in high if k[0] == d}
    yield "multi320+", high
    yield "focus320+", {k for k in high if k[1] in FOCUS}
    for f in FOCUS:
        yield f"f{f}_320+", {k for k in high if k[1] == f}


def compare(lines, blocks, adaptive, walsh, ray, projected, recovery, blended, previous, current):
    initial = hits(lines) - hits(blocks)
    losses = hits(adaptive) - hits(walsh)
    print("Original block losses solved", len(initial & hits(current)), "of", len(initial))
    print("Walsh losses recovered", len(losses & hits(current)), "of", len(losses))
    print("First projection gains retained", len((hits(projected) - hits(ray)) & hits(current)),
          "of", len(hits(projected) - hits(ray)))
    print("Center exchange gains retained", len((hits(blended) - hits(recovery)) & hits(current)),
          "of", len(hits(blended) - hits(recovery)))
    print("Recovery gains retained", len((hits(recovery) - hits(projected)) & hits(current)),
          "of", len(hits(recovery) - hits(projected)))
    print(" d   f  i  adaptive_n50     walsh_%closed  current_%closed  current_n50")
    for d, f, i in sorted(losses):
        key = d, f, i
        a, b, c = (run[key] for run in (adaptive, walsh, current))
        print(f"{d:3} {f:2} {i:2} {a['n50']:>13} {100*(1-remaining(b)):17.2f}"
              f" {100*(1-remaining(c)):16.2f} {c['n50'] or '-':>12}")
    print("group cases target previous current gained lost earlier later previous_mean_calls current_mean_calls")
    for label, keys in subsets(current):
        for t in TARGETS:
            a, b = (hits(run, t) & keys for run in (previous, current))
            costs = [mean(int(run[k][f"n{t}"] or run[k]["budget"]) for k in keys)
                     for run in (previous, current)]
            changes = {k: int(current[k][f"n{t}"]) - int(previous[k][f"n{t}"]) for k in a & b}
            later = {k for k, diff in changes.items() if diff > 0}
            print(label, len(keys), t, len(a), len(b), len(b - a), len(a - b),
                  sum(diff < 0 for diff in changes.values()), len(later),
                  *(round(c, 2) for c in costs))
            if label == "all" and (a - b or later):
                print("New misses", sorted(a - b), "later hits", sorted(later))
    print("d f hits previous_mean_%closed current_mean_%closed hit_calls")
    for d in (320, 640):
        for f in FOCUS:
            keys = {k for k in current if k[:2] == (d, f)}
            calls = sorted(int(current[k]["n50"]) for k in hits(current) & keys)
            closed = [100 * mean(1 - remaining(run[k]) for k in keys)
                      for run in (previous, current)]
            print(d, f, len(calls), *(round(c, 2) for c in closed), calls)
    checkpoints(previous, current)


def checkpoints(before, after):
    """Compare each available checkpoint, including misses and the scaled cap."""
    print("Weierstrass D cap cases mean_closed_before mean_closed_after better equal worse")
    for d in (320, 640):
        keys = sorted(k for k in before if k[:2] == (d, 16))
        if not keys:
            continue
        budget = int(before[keys[0]]["budget"])
        for n in sorted({v for v in CHECKPOINTS if v <= budget} | {budget}):
            def closed(run):
                return [1 - (remaining(run[k]) if n == budget else float(run[k][f"gap{n}"]))
                        for k in keys]
            a, b = closed(before), closed(after)
            better = sum(y > x for x, y in zip(a, b))
            worse = sum(y < x for x, y in zip(a, b))
            print(d, n, len(keys), round(100 * mean(a), 3), round(100 * mean(b), 3),
                  better, len(keys) - better - worse, worse)
            if worse:
                print("Lower closure", [k for k, x, y in zip(keys, a, b) if y < x])


def elapsed(row, field):
    if field == "stop50":
        return int(row["us50"] or row["duration_us"])
    return int(row[field])


def paired_times(path, previous, current, repeats=2):
    """Require exactly one replay per version, case and repeat, matching all costs."""
    runs = {"previous": previous, "current": current}
    groups = defaultdict(dict)
    prefixes = {}
    with (gzip.open if path.suffix == ".gz" else open)(path, "rt", newline="") as source:
        for row in csv.DictReader(source):
            check_trial(row)
            key = tuple(int(row[k]) for k in ("d", "f", "instance"))
            version = row["version"]
            repeat = int(row["repeat"])
            expected = runs[version][key]
            changes = int(row["better_prefixes"]), int(row["worse_prefixes"])
            if (min(changes) < 0 or sum(changes) > int(row["calls"])
                    or changes != prefixes.setdefault(key, changes)):
                raise ValueError(f"inconsistent prefix counts for {key}")
            if changes[1]:
                raise ValueError(f"worse incumbent on {changes[1]} prefixes of {key}")
            for field, value in expected.items():
                if field != "duration_us" and not field.startswith("us") and row[field] != value:
                    raise ValueError(f"mismatched {version} {key} {field}")
            group = groups[key, version]
            if repeat in group or not 1 <= repeat <= repeats:
                raise ValueError(f"invalid repeat {repeat} for {version} {key}")
            group[repeat] = row
    if any(len(groups[k, v]) != repeats for k in previous for v in runs):
        raise ValueError("missing paired trials")
    # A caller that stops at the target spends the full run on misses.
    # Also compare shared hits alone, since the successful sets can differ.
    groups_to_time = list(subsets(previous))
    for field in ("duration_us", "stop50", *(f"us{t}" for t in TARGETS)):
        for label, keys in groups_to_time:
            ratios, before, after = [], [], []
            for key in keys:
                if field.startswith("us") and not all(run[key][field] for run in runs.values()):
                    continue
                a, b = (median(elapsed(r, field) for r in groups[key, v].values()) for v in runs)
                ratios.append(b / a)
                before.append(a)
                after.append(b)
            if ratios:
                yield (field, label, len(ratios), median(ratios), sum(r < 1 for r in ratios),
                       mean(before) / 1000, mean(after) / 1000)


def serial_weierstrass_times(path, previous, current):
    """Match the single-worker repeat to the same ten fixed main-suite cases."""
    keys = list(itertools.product((320, 640), (16,), range(11, 16)))
    return paired_times(path, {k: previous[k] for k in keys}, {k: current[k] for k in keys},
                        repeats=16)


def validation_runs(path, dimensions=(320, 640), functions=FOCUS, instances=range(66, 86),
                    scaled=True, budget=1024):
    """Read one matched pair per case. paired_times verifies all repeats."""
    runs = {"previous": {}, "current": {}}
    with (gzip.open if path.suffix == ".gz" else open)(path, "rt", newline="") as source:
        for row in csv.DictReader(source):
            if row.pop("repeat") != "1":
                continue
            key = tuple(int(row[k]) for k in ("d", "f", "instance"))
            if row["solver"] != "Makoto" or int(row["budget"]) != (16 * key[0] // 5 if scaled else budget):
                raise ValueError(f"wrong solver or budget for {key}")
            version = row.pop("version")
            runs[version][key] = row
    expected = set(itertools.product(dimensions, functions, instances))
    if any(run.keys() != expected for run in runs.values()):
        raise ValueError("missing validation case")
    for k in expected:
        for field in ("seed", "f0", "fopt"):
            if runs["previous"][k][field] != runs["current"][k][field]:
                raise ValueError(f"mismatched validation problem {k}, {field}")
    return runs["previous"], runs["current"]


def weierstrass_runs(path):
    return validation_runs(path, functions=(16,), instances=range(1, 66))


def check_weierstrass(path):
    before, after = weierstrass_runs(path)
    times = list(paired_times(path, before, after))
    print("Weierstrass development cases, instances 1-65")
    print("version hits mean_charged_calls mean_%closed")
    for version, run in (("previous", before), ("current", after)):
        calls = mean(int(r["n50"] or r["budget"]) for r in run.values())
        closed = mean(1 - remaining(r) for r in run.values())
        print(version, len(hits(run)), round(calls, 2), round(100 * closed, 2))
    print("changed (D, instance, previous, current)", sorted(
        (k[0], k[2], before[k]["n50"], after[k]["n50"]) for k in before
        if before[k]["n50"] != after[k]["n50"]))
    for field, group, n, ratio, wins, old_ms, new_ms in times:
        if field == "stop50" and group == "all":
            print(field, group, n, round(ratio, 4), wins, round(old_ms, 3), round(new_ms, 3))
    checkpoints(before, after)


def holdout_runs(path, scaled=True, fresh=False, budget=1024):
    instances = range(1001, 1051) if fresh else range(86, 136)
    return validation_runs(path, functions=(16,), instances=instances, scaled=scaled, budget=budget)


def short_runs(path, function=16):
    return validation_runs(path, functions=(function,), instances=range(1001, 1051),
                           scaled=False, budget=128)


def development(paths):
    """Count each Weierstrass case once, including those also in the main suite."""
    parts = (weierstrass_runs(paths.weierstrass), validation_runs(paths.validation),
             holdout_runs(paths.holdout),
             validation_runs(paths.audit, functions=(16,), instances=range(136, 486)))
    print("Weierstrass development sets combined, instances 1-485")
    totals(parts)
    print("Development and fresh cases combined, instances 1-485 and 1001-1050")
    totals((*parts, holdout_runs(paths.fresh, fresh=True)))


def totals(parts):
    cases = [r for pair in parts for k, r in pair[0].items() if k[1] == 16]
    print("prefixes measured better worse", sum(int(r["calls"]) for r in cases),
          sum(int(r["better_prefixes"]) for r in cases), sum(int(r["worse_prefixes"]) for r in cases))
    print("version plan cases hits mean_charged_calls")
    for index, version in enumerate(("previous", "current")):
        rows = [r for pair in parts for k, r in pair[index].items() if k[1] == 16]
        for scaled in (False, True):
            cap = [int(r["budget"]) if scaled else 1024 for r in rows]
            calls = [int(r["n50"]) if r["n50"] else n+1 for n, r in zip(cap, rows)]
            print(version, "scaled" if scaled else "fixed", len(rows),
                  sum(c <= n for c, n in zip(calls, cap)),
                  round(mean(min(c, n) for c, n in zip(calls, cap)), 2))
    checkpoints(*({k: r for pair in parts for k, r in pair[i].items() if k[1] == 16}
                  for i in (0, 1)))


def replay_times(path):
    """Verify the 24 fixed-budget repeats on the two development misses."""
    pairs = validation_runs(path, dimensions=(640,), functions=(16,),
                            instances=(400, 416), scaled=False)
    misses = sorted(set(pairs[0]) - hits(pairs[0]))
    list(paired_times(path, *pairs, repeats=24))
    groups = defaultdict(list)
    with (gzip.open if path.suffix == ".gz" else open)(path, "rt", newline="") as source:
        for row in csv.DictReader(source):
            k = tuple(int(row[f]) for f in ("d", "f", "instance"))
            groups[k, row["version"]].append(elapsed(row, "stop50"))
    for key in misses:
        yield (*key, *(median(groups[key, v]) / 1000 for v in ("previous", "current")))


def overhead(*paths, batch_size=50):
    """Paired elapsed time for native cost replays and live quadratics, in microseconds."""
    groups = defaultdict(dict)
    expected = set(itertools.product(("replay", "quadratic"), (320, 640), (64, 128, 256)))
    for index, path in enumerate(paths):
        with (gzip.open if path.suffix == ".gz" else open)(path, "rt") as source:
            for row in csv.DictReader(source):
                key = row["workload"], int(row["d"]), int(row["budget"])
                batch = groups[key]
                repeat, runs = int(row["repeat"]), int(row["runs"])
                times = tuple(int(row[v + "_ns"]) / (runs * 1000) for v in ("previous", "current"))
                if (index, repeat) in batch or runs != batch_size or min(times) <= 0:
                    raise ValueError(f"invalid native repeat {repeat} on {key}")
                batch[index, repeat] = times
    if set(groups) != expected:
        raise ValueError("missing native workload")
    for key, batch in sorted(groups.items()):
        if set(batch) != set(itertools.product(range(len(paths)), range(1, 2400 // batch_size + 1))):
            raise ValueError(f"missing native repeats on {key}")
        a, b = zip(*batch.values())
        yield (*key, median(a), median(b), median(y / x for x, y in batch.values()))


def short_budget(path, function=16):
    before, after = short_runs(path, function)
    print("128-call comparison on instances 1001-1050, function", function, path.name)
    times = list(paired_times(path, before, after, repeats=24))
    if function == 16:
        checkpoints(before, after)
    for field, group, n, ratio, wins, old_ms, new_ms in times:
        if field == "duration_us" and group in ("all", "multi320", "multi640"):
            print(field, group, n, round(ratio, 4), wins, round(old_ms, 3), round(new_ms, 3))


def median_interval(values):
    """Central sign-test interval with at least 95% coverage for independent cases."""
    ordered = sorted(values)
    n = len(ordered)
    # Exclude no more than 2.5% in either tail of Binomial(n, 1/2).
    tail = 0
    for k in range(n):
        tail += comb(n, k)
        if 40 * tail > 2**n:
            if not k:
                raise ValueError("too few cases for a finite 95% median interval")
            return ordered[k - 1], ordered[-k]


def short_timing(paths, intervals=False, field="duration_us"):
    """Keep matched pairs together when estimating the effect of scheduling noise."""
    times = defaultdict(dict)
    for path in paths:
        with (gzip.open if path.suffix == ".gz" else open)(path, "rt", newline="") as source:
            for row in csv.DictReader(source):
                key = tuple(int(row[k]) for k in ("d", "f", "instance"))
                times[key, path, int(row["repeat"])][row["version"]] = elapsed(row, field)
    cases = defaultdict(lambda: ([], []))
    for (key, _, _), pair in times.items():
        for group, version in zip(cases[key], ("previous", "current")):
            group.append(pair[version])
    print("Pooled timings", *(path.name for path in paths))
    print("dimension cases median_ratio faster pairs median_adjacent_ratio")
    for dimension in ("all", *sorted({key[0] for key in cases})):
        selection = [pair for key, pair in cases.items() if dimension in ("all", key[0])]
        ratios = [median(b) / median(a) for a, b in selection]
        adjacent = [y / x for a, b in selection for x, y in zip(a, b, strict=True)]
        print(dimension, len(selection), round(median(ratios), 4), sum(r < 1 for r in ratios),
              len(adjacent), round(median(adjacent), 4))
        # A two-sided 95% sign interval needs at least six cases.
        if intervals and len(ratios) >= 6:
            print("95% median ratio interval", *(round(v, 4) for v in median_interval(ratios)))


def validation(path, holdout=False, scaled=True, fresh=False, audit=False):
    if audit:
        previous, current = validation_runs(path, functions=(16,), instances=range(136, 486))
        print("Weierstrass pilot 136-485")
    elif holdout:
        previous, current = holdout_runs(path, scaled, fresh)
        print("Weierstrass holdout 1001-1050" if fresh else "Weierstrass regression 86-135",
              "scaled" if scaled else "fixed")
    else:
        previous, current = validation_runs(path)
        print("Three-family regression set 66-85")
    times = list(paired_times(path, previous, current, repeats=2 if scaled else 4))
    checkpoints(previous, current)
    print("Changed 50% hits", [(k, previous[k]["n50"], current[k]["n50"])
                               for k in sorted(previous) if previous[k]["n50"] != current[k]["n50"]])
    groups = {"multi320", "multi640", "all"}
    if not holdout and not audit:
        groups.update(f"f{f}_320+" for f in FOCUS)
    print("group cap previous current gained lost later previous_calls current_calls previous_%closed current_%closed")
    for label, keys in subsets(current):
        if label not in groups:
            continue
        for fixed in ((True, False) if scaled else (True,)):
            successes, costs, closed = [], [], []
            for run in (previous, current):
                budget = {k: 1024 if fixed else int(run[k]["budget"]) for k in keys}
                successes.append({k for k in keys if run[k]["n50"] and int(run[k]["n50"]) <= budget[k]})
                costs.append(mean(int(run[k]["n50"]) if k in successes[-1] else budget[k] for k in keys))
                closed.append(100 * mean(1 - (float(run[k]["gap1024"]) if fixed else remaining(run[k]))
                                         for k in keys))
            a, b = successes
            later = sum(int(current[k]["n50"]) > int(previous[k]["n50"]) for k in a & b)
            print(label, "fixed" if fixed else "scaled", len(a), len(b), len(b-a), len(a-b),
                  later, *(round(x, 2) for x in costs + closed))
            if label == "all" and holdout:
                print("Remaining misses", sorted(keys - b))
    print("Paired times at the run budget, same columns as above")
    for field, group, n, ratio, wins, old_ms, new_ms in times:
        if field in ("stop50", "duration_us") and group in groups:
            print(field, group, n, round(ratio, 4), wins, round(old_ms, 3), round(new_ms, 3))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--paired", type=Path, default=ARCHIVE.with_name("paired.csv.gz"),
                        help="Six paired repeats of the fixed plan from paired.py")
    parser.add_argument("--weierstrass-serial", type=Path,
                        default=ARCHIVE.with_name("weierstrass-serial.csv.gz"),
                        help="16 single-worker pairs on the ten high-dimensional Weierstrass cases")
    parser.add_argument("--validation", type=Path, default=ARCHIVE.with_name("validation.csv.gz"),
                        help="Two paired scaled repeats on high-dimensional instances 66–85")
    parser.add_argument("--weierstrass", type=Path, default=ARCHIVE.with_name("weierstrass.csv.gz"),
                        help="Two paired repeats on Weierstrass, instances 1–65")
    parser.add_argument("--holdout", type=Path, default=ARCHIVE.with_name("holdout.csv.gz"),
                        help="Two scaled repeats on Weierstrass instances 86–135")
    parser.add_argument("--sphere", type=Path, default=ARCHIVE.with_name("sphere.csv.gz"),
                        help="128-call sphere comparison on the same adapter")
    parser.add_argument("--overhead", type=Path, default=ARCHIVE.with_name("overhead.csv"),
                        help="Paired short-budget native replays from overhead.py")
    parser.add_argument("--overhead-repeat", type=Path, default=ARCHIVE.with_name("overhead-repeat.csv"),
                        help="Independent repeat of native replays and quadratics")
    parser.add_argument("--replay-times", type=Path, default=ARCHIVE.with_name("replay-times.csv.gz"),
                        help="24 paired repeats on 640D instances 400 and 416")
    parser.add_argument("--audit", type=Path, default=ARCHIVE.with_name("audit.csv.gz"),
                        help="Two scaled repeats on pilot instances 136–485")
    parser.add_argument("--fresh", type=Path, default=ARCHIVE.with_name("fresh.csv.gz"),
                        help="Two scaled repeats on instances 1001–1050")
    parser.add_argument("--fresh-fixed", type=Path, default=ARCHIVE.with_name("fresh-fixed.csv.gz"),
                        help="Four fixed repeats on instances 1001–1050")
    parser.add_argument("--short", type=Path, default=ARCHIVE.with_name("short.csv.gz"),
                        help="24 paired 128-call repeats on instances 1001–1050")
    parser.add_argument("--short-repeat", type=Path, default=ARCHIVE.with_name("short-repeat.csv.gz"),
                        help="Second 128-call Weierstrass study")
    parser.add_argument("--sphere-repeat", type=Path, default=ARCHIVE.with_name("sphere-repeat.csv.gz"),
                        help="Second 128-call sphere study")
    parser.add_argument("--overhead-short", type=Path, default=ARCHIVE.with_name("overhead-short.csv"),
                        help="Native runs alternating every five searches")
    for name in ("runtime-short", "runtime-sphere"):
        for suffix in ("", "-repeat"):
            parser.add_argument(f"--{name}{suffix}", type=Path,
                                default=ARCHIVE.with_name(f"{name}{suffix}.csv.gz"),
                                help="End-to-end 128-call comparison including recorder changes")
    args = parser.parse_args()
    fixed = versions(False)
    print("Fixed")
    compare(*fixed)
    print("Scaled")
    compare(*versions(True))
    print("Paired fixed times, stop50 charges misses in full, us fields use shared hits")
    print("field group cases median_current/previous faster previous_mean_ms current_mean_ms")
    for field, group, n, ratio, wins, old_ms, new_ms in paired_times(args.paired, *fixed[-2:], repeats=6):
        print(field, group, n, round(ratio, 4), wins, round(old_ms, 3), round(new_ms, 3))
    print("Single-worker repeat, 320D and 640D Weierstrass instances 11–15")
    for field, group, n, ratio, wins, old_ms, new_ms in serial_weierstrass_times(
            args.weierstrass_serial, *fixed[-2:]):
        if field in ("stop50", "duration_us") and group in ("all", "multi320", "multi640"):
            print(field, group, n, round(ratio, 4), wins, round(old_ms, 3), round(new_ms, 3))
    check_weierstrass(args.weierstrass)
    validation(args.validation)
    validation(args.holdout, holdout=True)
    print("Previous fixed misses, 24 repeats, D f instance previous_ms current_ms")
    for row in replay_times(args.replay_times):
        print(*row)
    validation(args.audit, audit=True)
    development(args)
    validation(args.fresh, holdout=True, fresh=True)
    validation(args.fresh_fixed, holdout=True, scaled=False, fresh=True)
    print("Matched adapters")
    for paths, function in [((args.short, args.short_repeat), 16), ((args.sphere, args.sphere_repeat), 1)]:
        for path in paths:
            short_budget(path, function)
        short_timing(paths)
    print("Previous and current Python recorders")
    for paths, function in [((args.runtime_short, args.runtime_short_repeat), 16),
                            ((args.runtime_sphere, args.runtime_sphere_repeat), 1)]:
        for path in paths:
            short_budget(path, function)
        short_timing(paths)
    print("Native workload D calls previous_us current_us median_ratio")
    for paths in ((args.overhead,), (args.overhead_repeat,), (args.overhead, args.overhead_repeat)):
        print("Timing", *(path.name for path in paths))
        for workload, d, budget, a, b, ratio in overhead(*paths):
            print(workload, d, budget, round(a, 3), round(b, 3), round(ratio, 4))
    print("Timing", args.overhead_short.name, "five searches per sample")
    for workload, d, budget, a, b, ratio in overhead(args.overhead_short, batch_size=5):
        print(workload, d, budget, round(a, 3), round(b, 3), round(ratio, 4))
