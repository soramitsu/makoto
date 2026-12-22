"""Audit the resumed corner search and short-budget timings."""

import argparse
from pathlib import Path
from statistics import median

import continuation
import plateau
import rebound
import screen_corner
import sweep
import twins
from compare import median_interval, overhead, short_timing, validation_runs
from summarize import check_trial, remaining
from wide import HERE, check_prefix, controls, describe, missed, paired, path, results

ROOT = HERE / "ninth"
FRESH = range(2401, 2451)
EXTRA = range(2451, 2501)
MISSES = {(640, 16, 2347)}
INDEPENDENT = range(20001, 20101)


def study(root):
    blocks = [("weier-a", range(1, 1151)), ("weier-b", range(1151, 2301)),
              ("fresh", twins.FRESH), ("extra", twins.EXTRA)]
    runs, losses = continuation.compare_study(root, twins.ROOT, blocks, FRESH, EXTRA)
    if losses != MISSES:
        raise ValueError(f"unexpected previous misses {losses}")
    before, after = runs
    for key in sorted(missed(before, False) | {k for k, r in after.items()
                                               if int(r["better_prefixes"])}):
        print("Known" if key[2] < FRESH.start else "Held out", key,
              "old and new first hit", before[key]["n50"] or "-", after[key]["n50"] or "-",
              "gap closed at fixed cap", *(round(100 * (1 - float(r[key]["gap1024"])), 3)
                                            for r in runs))
    return runs, losses


def extensions(root, runs):
    """Keep follow-up calls separate from the scaled and fixed totals."""
    combined = []
    for name, d, ids in [("extension320", 320, sweep.SMALL), ("extension640", 640, (2126,)),
                         ("extension", 640, (2347,))]:
        def load(folder, label):
            return paired(path(folder, label), 1, dimensions=(d,), functions=(16,),
                          instances=ids, scaled=False, budget=4096)

        extended = load(root, name)
        combined.append(extended)
        prior = load(twins.ROOT, "pending640" if name == "extension" else name)[1]
        for key in sorted(extended[0]):
            for short, long in zip(runs, extended):
                check_prefix(short[key], long[key])
            if results(prior[key]) != results(extended[0][key]):
                raise ValueError(f"changed previous 4096-call result on {key}")
            print("Extended to 4096", key, "first hit",
                  *(r[key]["n50"] or "-" for r in extended),
                  "gap closed", *(round(100 * (1 - remaining(r[key])), 3) for r in extended),
                  "better", extended[1][key]["better_prefixes"])
    return continuation.combine(combined)


def pilots(root, extended):
    """Keep the rejected alternatives separate from the accepted comparison."""
    for name in ("early", "threshold"):
        old, trial = validation_runs(path(root, name), dimensions=(640,), functions=(16,),
                                     instances=(2347,), scaled=False, budget=4096)
        for key, row in trial.items():
            check_trial(row)
            if results(old[key]) != results(extended[0][key]):
                raise ValueError(f"changed pilot baseline on {key}")
            print(name, key[2], "pilot and final first hits",
                  row["n50"] or "-", extended[1][key]["n50"], "worse", row["worse_prefixes"])


def inspect(key, values, points, winner):
    """Reconstruct the first changed batch using only the prior observations."""
    costs = [round(v * 2**48) for v in values]
    stats = screen_corner.summary(values)
    _, initial, _, probe, peak, *_ = stats
    if not (screen_corner.signal(key[0], *stats) and initial - probe == peak):
        raise ValueError(f"unexpected progress before switch on {key}")
    print(key[2], "best corner, probe, new winner",
          *(costs.index(x) + 1 for x in (initial, probe, min(costs[64:]))),
          "range / peak through 64, 96 and 128",
          *(round((max(costs[13:n]) - min(costs[13:n])) / peak, 3) for n in (64, 96, 128)))
    return (points[0] + winner) // 2, 0.035


def stopping(root, runs, losses):
    blocks = [plateau.stopping(root, runs, losses, name=name, repeats=32)
              for name in ("target", "target-repeat")]
    for key in sorted(losses):
        _, before, after = zip(*(pair for block in blocks for pair in block[key].values()))
        ratios = [b / a for a, b in zip(before, after)]
        print(key[2], "median ms", median(before) / 1000, median(after) / 1000,
              "faster", sum(r < 1 for r in ratios), "of", len(ratios),
              "paired median and 95% interval",
              *(round(v, 4) for v in (median(ratios), *median_interval(ratios))))


def followup(root):
    """Check every broad candidate, including cases the final rule skips."""
    ids = screen_corner.selected(path(root, "screen"))
    print("Candidates among", len(screen_corner.INSTANCES), "screened", len(ids))
    args = dict(dimensions=(640,), functions=(16,), instances=ids)
    baseline, trial = validation_runs(path(root, "broad"), **args)
    follow = paired(path(root, "follow"), 1, **args)
    for key, row in sorted(trial.items()):
        check_trial(row)
        if results(baseline[key]) != results(follow[0][key]):
            raise ValueError(f"changed screen baseline on {key}")
        if int(row["better_prefixes"]) or int(row["worse_prefixes"]):
            print(key[2], "previous, broad, final hits",
                  *(r[key]["n50"] or "-" for r in (baseline, trial, follow[1])),
                  "worse", row["worse_prefixes"], follow[1][key]["worse_prefixes"])
    describe("Screen follow-up", follow)
    independent = paired(path(root, "independent"), 1, functions=(16,), instances=INDEPENDENT)
    describe("Independent after refinement", independent)
    return continuation.combine([follow, independent])


def audit(root, replay=None):
    controls(root, twins.ROOT)
    for name, start in [("other", 2301), ("other-new", FRESH.start)]:
        args = dict(dimensions=(640,), functions=tuple(f for f in range(1, 25) if f != 16),
                    instances=range(start, start + 10))
        other = paired(path(root, name), 1, **args)
        if name == "other":
            prior = validation_runs(path(twins.ROOT, name), **args)[1]
            if any(results(prior[k]) != results(r) for k, r in other[0].items()):
                raise ValueError("changed prior 640D controls")
        describe(name, other)
    runs, losses = study(root)
    extended = extensions(root, runs)
    pilots(root, extended)
    additional = followup(root)
    stopping(root, runs, losses)
    focus = path(root, "focus")
    repeated = paired(focus, 16, functions=(16,), instances=range(11, 16), scaled=False)
    for short, long in zip(repeated, runs):
        for key, row in short.items():
            check_prefix(row, long[key])
    print("Single-worker repeat of the ten high-dimensional Weierstrass controls")
    for field in ("duration_us", "stop50"):
        print(field)
        short_timing([focus], intervals=True, field=field)
    print("Main Weierstrass sample, time to first hit or scaled cap")
    short_timing([path(root, name) for name in ("weier-a", "weier-b", "fresh", "extra")],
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
    for label in ("vary", "cold", "pressure"):
        files = [path(root, label + suffix) for suffix in ("", "-repeat", "-3")]
        for row in overhead(*files, batch_size=10 if label == "pressure" else 5):
            print(label, *row[:3], *(round(v, 4) for v in row[3:]))
    if replay:
        full = tuple(short | long | extra for short, long, extra
                     in zip(runs, extended, additional, strict=True))
        changed = {k for k, row in full[1].items() if int(row["better_prefixes"])}
        continuation.diagnose(replay, full, changed, inspect=inspect)
        twins.replay_pending(twins.ROOT, replay)
    return runs, losses


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", nargs="?", type=Path, default=ROOT)
    parser.add_argument("--replay", type=Path, help="Previous optimizer source directory")
    args = parser.parse_args()
    audit(args.root, args.replay)
