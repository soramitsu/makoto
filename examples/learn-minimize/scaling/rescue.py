"""Audit six fixed misses, a development batch and an independent holdout."""

import argparse
from itertools import accumulate
from pathlib import Path

import continuation
import rebound
import turns
from compare import short_timing, validation_runs
from summarize import check_trial, remaining
from wide import HERE, check_prefix, controls, missed, paired, path, results

ROOT = HERE / "rescue"
REVIEW = range(1901, 2101)
FRESH = range(2101, 2151)
EXTRA = range(2151, 2201)
SMALL = (1822, 1845)
LARGE = (1830, 1849, 1850, 1858)
MISSES = {(320, 16, i) for i in SMALL} | {(640, 16, i) for i in LARGE}


def study(root):
    prior = [("weier-a", range(1, 901)), ("weier-b", range(901, 1801)),
             ("fresh", rebound.FRESH), ("extra", rebound.EXTRA)]
    runs, losses = continuation.compare_study(root, rebound.ROOT, prior, FRESH, EXTRA,
                                              review_ids=REVIEW)
    if losses != MISSES:
        raise ValueError(f"unexpected original misses {losses}")
    before, after = runs
    for key in sorted(missed(before, False) - losses):
        print("Development" if key[2] in REVIEW else "Held out", "fixed miss", key,
              "old and new first hit", before[key]["n50"] or "-", after[key]["n50"] or "-",
              "gap closed at cap", round(100 * (1 - float(after[key]["gap1024"])), 3))
    # Compare with the original 4096-call follow-up, including missing hits.
    def extended(file):
        return paired(file, 1, dimensions=(320,), functions=(16,), instances=SMALL,
                      scaled=False, budget=4096)

    historical = extended(path(rebound.ROOT, "extended"))[1]
    longer = extended(path(root, "extension"))
    for key in sorted(historical):
        if results(historical[key]) != results(longer[0][key]):
            raise ValueError(f"different extended baseline on {key}")
        for short, long in zip(runs, longer):
            check_prefix(short[key], long[key])
        print("Extended to 4096", key, "previous and current first hit",
              *(run[key]["n50"] or "miss" for run in longer),
              "better", longer[1][key]["better_prefixes"])
    # A long follow-up explains a miss but never counts as a fixed or scaled hit.
    pending = missed(after, True)
    for d in sorted({key[0] for key in pending}):
        ids = sorted(key[2] for key in pending if key[0] == d)
        extended_runs = paired(path(root, f"pending{d}"), 1, dimensions=(d,), functions=(16,),
                               instances=ids, scaled=False, budget=4096)
        for key in sorted(extended_runs[0]):
            for short, long in zip(runs, extended_runs):
                check_prefix(short[key], long[key])
            print("Remaining scaled miss", key, "first hit through 4096",
                  *(run[key]["n50"] or "-" for run in extended_runs),
                  "gap closed", *(round(100 * (1 - remaining(run[key])), 3)
                                  for run in extended_runs))
    return runs, losses


def pilots(root, runs):
    """Keep rejected runs separate. They can have worse incumbent values."""
    for name, d, ids in [
        ("pilot320", 320, (910, 1277, 1297, 1333, 1768, 1822, 1845, 1880)),
        ("pilot640", 640, (230, 242, *LARGE)),
        ("stride", 640, (230, 1858, 1906)),
        ("cluster", 320, (1822, 1845, 2013)),
    ]:
        before, trial = validation_runs(path(root, name), dimensions=(d,), functions=(16,),
                                        instances=ids)
        for key, row in sorted(trial.items()):
            check_trial(row)
            if results(before[key]) != results(runs[0][key]):
                raise ValueError(f"different pilot baseline on {key}")
            print(name, key[2], "previous / pilot / final first hits",
                  before[key]["n50"], row["n50"], runs[1][key]["n50"],
                  "worse", row["worse_prefixes"])


def inspect(key, values, points, winner):
    """Reconstruct the trigger, center and radius from pre-switch observations."""
    d, _, i = key
    costs = [round(v * 2**48) for v in values]
    initial = min(costs[:3])
    peak = max(abs(x - initial) for x in costs[3:11])
    best = [costs[0], *accumulate(costs, min)]
    drops = [a - b for a, b in zip(best, best[1:])]
    if d == 320 and len(values) == 128:
        windows = [(13, 64), (64, 128)]
        records = [[n for n in range(a, b) if drops[n]] for a, b in windows]
        wins = list(map(len, records))
        setbacks = [max(costs[a:b]) - initial for a, b in windows]
        if (any(not r or r[-1] - r[0] < 8 for r in records) or sum(wins) > 5
                or min(setbacks) <= peak
                or initial - best[-1] <= peak or initial - min(costs[11:13]) > 8 * peak):
            raise ValueError(f"unexpected early switch on {key}")
        print(i, "records", wins, "setbacks / peak", [round(x / peak, 3) for x in setbacks])
        return winner, 0.05
    if d == 640 and len(values) == 384:
        gains = [sum(drops[k:k+64]) for k in range(0, 384, 64)]
        wins = [sum(x > 0 for x in drops[k:k+64]) for k in range(0, 384, 64)]
        if (min(wins[1], wins[3]) < 4 or gains[3] <= peak
                or max(sum(gains[2:4]), sum(gains[4:])) > 2 * peak):
            raise ValueError(f"unexpected delayed switch on {key}")
        print(i, "records", wins, "gains / peak", [round(g / peak, 3) for g in gains])
        return ((points[0] + winner) // 2 + winner) // 2, 0.04
    raise ValueError(f"unexpected first change on {key}")


def audit(root):
    controls(root, rebound.ROOT)
    runs, losses = study(root)
    pilots(root, runs)
    turns.stopping(root, runs, losses)
    print("All Weierstrass cases, time to first hit or scaled cap")
    short_timing([path(root, name) for name in ("weier-a", "weier-b", "review", "fresh", "extra")],
                 intervals=True, field="stop50")
    continuation.timing(root, runs, losses, repeats=24, fresh=FRESH, extra=EXTRA)
    serial = path(root, "short-serial")
    both = paired(serial, 12, functions=(16,), instances=range(FRESH.start, EXTRA.stop),
                  scaled=False, budget=128)
    for short, long in zip(both, runs):
        for key, row in short.items():
            check_prefix(row, long[key])
    short_timing([serial], intervals=True)
    rebound.orders(root, serial=True)
    return runs, losses


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", nargs="?", type=Path, default=ROOT)
    parser.add_argument("--replay", type=Path, help="Previous optimizer source directory")
    args = parser.parse_args()
    runs, losses = audit(args.root)
    if args.replay:
        changed = {k for k, row in runs[1].items() if int(row["better_prefixes"])}
        continuation.diagnose(args.replay, runs, changed, inspect=inspect)
