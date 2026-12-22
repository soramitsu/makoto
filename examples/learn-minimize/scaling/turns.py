"""Audit five 640D Weierstrass misses, 3,200 development cases and 200 unseen cases."""

import argparse
from pathlib import Path
from statistics import median

import continuation
import plateau
from compare import median_interval, short_timing, validation_runs
from summarize import check_trial
from wide import HERE, controls, missed, path, results

PRIOR = plateau.ROOT
ROOT = HERE / "turns"
REVIEW = range(1401, 1601)
FRESH = range(1601, 1651)
EXTRA = range(1651, 1701)
MISSES = {(640, 16, i) for i in (1312, 1370, 1372, 1379, 1398)}


def study(root):
    prior_blocks = [("weier-a", range(1, 651)), ("weier-b", range(651, 1301)),
                    ("fresh", plateau.FRESH), ("extra", plateau.EXTRA)]
    runs, losses = continuation.compare_study(root, PRIOR, prior_blocks, FRESH, EXTRA,
                                              review_ids=REVIEW)
    if losses != MISSES:
        raise ValueError(f"unexpected original misses {losses}")
    before, after = runs
    for key in sorted(missed(before, False) - losses):
        print("Development" if key[2] in REVIEW else "Held out", "fixed miss", key, "old and new first hit",
              before[key]["n50"] or "-", after[key]["n50"] or "-")
    return runs, losses


def pilot(root, runs):
    """Check the effect of relaxing the evidence required after two batches."""
    ids = list(map(int, (ROOT / "pilot.txt").read_text().split()))
    if len(set(ids)) != len(ids) or len(ids) != 16 or not {1370, 1372, 1398} <= set(ids):
        raise ValueError("invalid two-batch pilot selection")
    old, broad = validation_runs(path(root, "pilot"), dimensions=(640,), functions=(16,),
                                 instances=ids)
    for key, row in broad.items():
        check_trial(row)
        if results(old[key]) != results(runs[0][key]):
            raise ValueError(f"changed pilot baseline on {key}")
    worse = [int(r["worse_prefixes"]) for r in broad.values()]
    delayed = sum(int(row["n50"] or 2049) > int(old[key]["n50"] or 2049)
                  for key, row in broad.items())
    print("Broader two-batch pilot", len(ids), "cases, worse cases / prefixes / delayed hits",
          sum(n > 0 for n in worse), sum(worse), delayed)
    for name, ids in (("first", (1446, 1493)), ("delayed", (1535,))):
        old, candidate = validation_runs(path(root, name), dimensions=(640,), functions=(16,),
                                         instances=ids)
        for key, row in sorted(candidate.items()):
            check_trial(row)
            if results(old[key]) != results(runs[0][key]) or not int(row["worse_prefixes"]):
                raise ValueError(f"unexpected development replay on {key}")
            print(key, name, "worse prefixes", row["worse_prefixes"],
                  "calls before / candidate / final", old[key]["n50"], row["n50"], runs[1][key]["n50"])


def inspect(key, values, points, winner):
    """Infer the next probe box from just the shared observation history."""
    d, _, i = key
    n = len(values)
    midpoint = values[0]
    last = min(values[-17:-1])
    fit = values[-1]
    if n in (97, 98):
        first = values[64:80]
        preview = min(values[:64]) < min(first) < midpoint
        wins = sum(y < midpoint for batch in (first, values[-17:-1]) for y in batch)
        if n != 98 - int(preview) or wins > 2 or fit <= last:
            raise ValueError(f"unexpected two-batch history on {key}")
        if min(values[64:]) > midpoint:
            center = winner
        elif wins == 2 and last < min(values[:-17]) and fit < midpoint:
            center = points[-1] if preview else (points[-1] + winner) // 2
        else:
            raise ValueError(f"unconfirmed second batch on {key}")
        scale, batches = 0.035, 2
    elif n == 452:
        wins = sum(y < midpoint for y in values[384:400])
        first, second, third = (min(values[start:start + 16]) for start in (384, 401, 418))
        if not (0 < wins < 4 and min(values[:384]) < min(values[384:])
                and first > second > third < last and fit < values[-18]):
            raise ValueError(f"unexpected delayed reversal on {key}")
        center = points[-1] if fit < last else winner
        scale, batches = 0.05, 4
    else:
        raise ValueError(f"unexpected first change on {key}")
    print(i, "probe wins", wins, "radius scale", scale)
    return center, scale / (1 + 4 * (17 * batches / d))


def stopping(root, runs, losses):
    """Keep the two blocks visible before pooling their adjacent time ratios."""
    blocks = [plateau.stopping(root, runs, losses, name=name)
              for name in ("target", "target-repeat")]
    all_ratios = []
    print("Actual return, instance / faster pairs / median paired ratio / 95% interval")
    for key in sorted(losses):
        ratios = [b / a for pairs in blocks for _, a, b in pairs[key].values()]
        all_ratios.extend(ratios)
        print(key[2], sum(r < 1 for r in ratios), round(median(ratios), 4),
              *(round(v, 4) for v in median_interval(ratios)))
    print("All actual returns", sum(r < 1 for r in all_ratios), "of", len(all_ratios),
          "faster, median paired ratio", round(median(all_ratios), 4))


def audit(root):
    controls(root, PRIOR)
    runs, losses = study(root)
    pilot(root, runs)
    stopping(root, runs, losses)
    print("All Weierstrass cases, time to first hit or scaled cap")
    short_timing([path(root, name) for name in ("weier-a", "weier-b", "review", "fresh", "extra")],
                 intervals=True, field="stop50")
    continuation.timing(root, runs, losses, repeats=24, fresh=FRESH, extra=EXTRA)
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
