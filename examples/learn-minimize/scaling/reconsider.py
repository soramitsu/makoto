"""Audit the joint-probe reviews and the measured input-path comparisons."""

import argparse
import csv
import gzip
import re
from pathlib import Path
from statistics import median

import continuation
import plateau
from compare import median_interval, overhead, short_timing, validation_runs
from summarize import read_trials
from wide import HERE, check_prefix, describe, paired, path, results

ROOT = HERE / "reconsider"
PRIOR = HERE / "crossing"
CHANGES = {(320, 16, 20107): 129, (320, 16, 20187): 129,
           (640, 16, 20112): 257, (640, 16, 20132): 385,
           (640, 16, 2622): 385, (640, 16, 2631): 385}


def cases():
    for name, ids in (("weier-a", range(1, 1301)), ("weier-b", range(1301, 2601)),
                      ("fresh", range(2601, 2651)), ("extra", range(2651, 2701)),
                      ("independent", range(20001, 20101)), ("unseen", range(20101, 20201))):
        old = validation_runs(path(PRIOR, name), functions=(16,), instances=ids)[1]
        yield from sorted(old.items())


def study(root):
    """Use an old result only if every proposed point matched on its cost history."""
    old = {}
    file = path(root, "paths")
    with (gzip.open if file.suffix == ".gz" else open)(file, "rt") as data:
        for row, (key, reference) in zip(csv.DictReader(data), cases(), strict=True):
            if ((int(row["d"]), 16, int(row["instance"])) != key or key in old
                    or row["budget"] != reference["calls"]
                    or not re.fullmatch("[a-f0-9]{64}", row["trace_sha256"])
                    or int(row["first_change"]) != CHANGES.get(key, 0)):
                raise ValueError(f"unexpected path on {key}")
            old[key] = dict(reference, better_prefixes="0", worse_prefixes="0")
    new = old.copy()
    for d in (320, 640):
        ids = [k[2] for k in CHANGES if k[0] == d]
        replay = paired(path(root, f"replay{d}"), 1, dimensions=(d,), functions=(16,),
                        instances=ids, scaled=False)
        full = replay if d == 320 else paired(path(root, "scaled640"), 1, dimensions=(d,),
                                              functions=(16,), instances=ids)
        for key in full[0]:
            if results(old[key]) != results(full[0][key]):
                raise ValueError(f"changed baseline on {key}")
            for short, long in zip(replay, full):
                check_prefix(short[key], long[key])
            old[key], new[key] = full[0][key], full[1][key]
            print("Recovery", key, old[key]["n50"] or "-", new[key]["n50"],
                  "closure", *(round(100 * (1 - float(v[key]["gap1024"])), 3)
                               for v in (old, new)))
    for name, match in (("Original", lambda i: i <= 2700), ("Earlier independent", lambda i: 20001 <= i <= 20100),
                        ("Previous extra", lambda i: i > 20100), ("All earlier", lambda i: True)):
        describe(name, tuple({k: v for k, v in r.items() if match(k[2])} for r in (old, new)))
    return old, new


def extensions(root):
    blocks = []
    for d, ids in ((320, (1916, 2000, 2068, 20107, 20187)),
                   (640, (2126, 2347, 2409, 2454, 2457, 2459, 2506, 2527, 2550, 2554,
                          2622, 2631, 20088, 20112, 20132, 20144, 20147, 20167, 20177, 20187))):
        blocks.append(paired(path(root, f"extension{d}"), 1, dimensions=(d,), functions=(16,),
                             instances=ids, scaled=False, budget=4096))
    return continuation.combine(blocks)


def inspect(key, values, points, winner):
    """Derive the sign balance, center and probe radius from the unchanged prefix."""
    y = [round(v * 2**48) for v in values]
    initial = min(y[:3])
    peak = max(abs(v - initial) for v in y[3:11])
    joint = initial - min(y[11:13])
    low = y[0]
    gains, wins = [], []
    for i in range(0, len(y), 64):
        start = low
        count = 0
        for cost in y[i:i+64]:
            if cost < low:
                count += 1
                low = cost
        gains.append(start - low)
        wins.append(count)
    if len(y) + 1 != CHANGES[key]:
        raise ValueError(f"unexpected change on {key}")
    if len(y) == 128:
        valid = (2 * peak < joint <= 8 * peak and max(y[64:]) - initial > peak
                 and sum(x < min(y[:64]) for x in y[64:]) <= 1
                 and max(y[13:]) - min(y[13:]) > 4 * peak >= max(y[13:64]) - min(y[13:64]))
        center, radius = winner, 0.035
    elif len(y) == 256:
        valid = (initial == y[0] and joint <= peak // 2 and max(y[13:]) - initial > 4 * peak
                 and initial - min(y[13:]) > 2 * peak and not wins[-1])
        center, radius = (points[0] + winner) // 2, 0.04
    else:
        steady = min(wins[1:]) >= 4
        valid = steady or (wins[2] == 0 and sum(gains[2:4]) <= peak // 2
                           and sum(gains[4:]) < 2 * peak and sum(wins[4:]) >= 4)
        center, radius = points[0], 0.05 if steady else 0.04
    if not valid:
        raise ValueError(f"unexpected measurements on {key}")
    print("Review", key, wins, [round(g / peak, 2) for g in gains])
    return center, radius


def timing(root, runs):
    blocks = [plateau.stopping(root, runs, CHANGES, name=n, repeats=12)
              for n in ("target", "target-repeat")]
    def report(label, trials):
        ratios = [b / a for _, a, b in trials]
        print("Return", label, len(trials), "faster", sum(v < 1 for v in ratios),
              "ms", *(round(median(t[k] for t in trials) / 1000, 2) for k in (1, 2)),
              "ratio", round(median(ratios), 4), *(round(v, 4) for v in median_interval(ratios)))
    all_pairs, focus = [], []
    for key in sorted(CHANGES):
        trials = [pair for block in blocks for pair in block[key].values()]
        all_pairs.extend(trials)
        report(key, trials)
        if key[2] in (2622, 2631):
            extra = plateau.stopping(root, runs, [key], name=f"focus{key[2]}", repeats=24)
            together = trials + list(extra[key].values())
            report(("expanded", key[2]), together)
            focus.extend(together)
    report("six", all_pairs)
    report("two", focus)
    for first in ("previous", "current"):
        report(first, [t for t in all_pairs if t[0] == first])


def native(root):
    cells = []
    for kind, size in (("overhead", 5), ("vary", 5), ("cold", 5), ("pressure", 10), ("overflow", 20)):
        files = [path(root, f"{kind}-{layout}-{i}") for layout in ("normal", "swap")
                 for i in (1, 2)]
        block = list(overhead(*files, batch_size=size))
        cells.extend(block)
        print(kind, [round(c[-1], 4) for c in block])
    for name in ("flat", "serial"):
        files = [path(root, f"{name}-{layout}") for layout in ("normal", "swap")]
        print("Twenty sizes", name, [round(c[-1], 4) for c in overhead(*files, batch_size=20)])
    serial = [path(root, f"fixed-{layout}") for layout in ("normal", "swap")]
    print("Fixed repeat", [round(c[-1], 4) for c in overhead(*serial, batch_size=5)])
    for kind in ("replay", "quadratic", "both"):
        group = [c for c in cells if kind in (c[0], "both")]
        for b in (64, 128, 256, None):
            ratios = [c[-1] for c in group if b in (None, c[2])]
            print("Native", kind, b, len(ratios), sum(x < 1 for x in ratios),
                  round(median(ratios), 5), round(max(ratios), 5))



def controls(root):
    for name in ("fixed", "scaled"):
        scaled = name == "scaled"
        prior = read_trials(path(PRIOR, name), full=True, scaled=scaled)
        pair = paired(path(root, name), 1, dimensions=(20, 40, 80, 160, 320, 640),
                      functions=range(1, 25), instances=range(11, 16), scaled=scaled)
        for run in pair:
            for key, row in run.items():
                if results(row) != results(prior[(*key, "Makoto")]) or int(row["better_prefixes"]):
                    raise ValueError(f"unexpected {name} result on {key}")
        print(name, "matched", len(pair[1]), "cases", sum(int(r["calls"]) for r in pair[1].values()),
              "calls", sum(bool(r["n50"]) for r in pair[1].values()), "hits")
        short_timing([path(root, name)], intervals=True, field="stop50")
    for name, f in (("short", 16), ("sphere", 1)):
        paired(path(root, name), 12, functions=(f,), instances=range(2701, 2751),
               scaled=False, budget=128)
        short_timing([path(root, name)], intervals=True)
    paired(path(root, "live256"), 12, functions=(16,), dimensions=(640,),
           instances=range(2701, 2751), scaled=False, budget=256)
    short_timing([path(root, "live256")], intervals=True)
    family = paired(path(root, "family"), 1, functions=(19, 24))
    others = paired(path(root, "other"), 1, dimensions=(640,),
                    functions=[f for f in range(1, 25) if f != 16], instances=range(2701, 2711))
    for label, runs in (("Family", family), ("Other", others)):
        if any(int(row["better_prefixes"]) for row in runs[1].values()):
            raise ValueError(f"unexpected change in {label}")
        print(label, len(runs[1]), sum(int(row["calls"]) for row in runs[1].values()),
              "fixed / scaled", sum(0 < int(r["n50"] or 0) <= 1024 for r in runs[1].values()),
              sum(bool(r["n50"]) for r in runs[1].values()))


def audit(root=ROOT, replay=None):
    earlier = study(root)
    extended = extensions(root)
    for short, long in zip(earlier, extended):
        for k, row in long.items():
            check_prefix(short[k], row)
    describe("Extended", extended)
    old, trial = validation_runs(path(root, "broad"), dimensions=(640,), functions=(16,),
                                 instances=(20088,), scaled=False, budget=4096)
    key = (640, 16, 20088)
    if (results(old[key]) != results(extended[0][key]) or trial[key]["n50"] != "996"
            or int(trial[key]["worse_prefixes"]) != 1335):
        raise ValueError("missing negative control")
    print("Rejected 20088", old[key]["n50"], trial[key]["n50"], trial[key]["worse_prefixes"])
    blocks = [earlier]
    for name, ids in (("fresh", range(2701, 2801)), ("independent", range(20201, 20301))):
        block = paired(path(root, name), 1, functions=(16,), instances=ids)
        describe(name, block)
        blocks.append(block)
    all_runs = continuation.combine(blocks)
    describe("Combined", all_runs)
    for d in (320, 640):
        for n in (256, 512, 640, 768, 896, 960, 1024, 2048):
            if n > d * 16 // 5:
                break
            print("Budget", d, n, *(sum(k[0] == d and 0 < int(v["n50"] or 0) <= n
                                        for k, v in run.items()) for run in all_runs))
    timing(root, earlier)
    controls(root)
    native(root)
    if replay:
        continuation.diagnose(replay, extended, CHANGES, inspect=inspect)
    return all_runs


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path, nargs="?", default=ROOT)
    parser.add_argument("--replay", type=Path, help="Previous optimizer source directory")
    args = parser.parse_args()
    audit(args.root, args.replay)
