"""Audit the 640D sweep and joint-probe changes against the fourlate archive."""

import argparse
from pathlib import Path

import continuation
import fourlate
import ninth
import rebound
import screen_corner
import sweep
from compare import overhead, short_timing, validation_runs
from summarize import check_trial
from wide import HERE, check_prefix, controls, describe, missed, paired, path, results

ROOT = HERE / "crossing"
MISSES = {(640, 16, i) for i in (2506, 2527, 2550, 2554)}
FRESH = range(2601, 2651)
EXTRA = range(2651, 2701)


def study(root):
    prior = [("weier-a", range(1, 1251)), ("weier-b", range(1251, 2501)),
             ("fresh", fourlate.FRESH), ("extra", fourlate.EXTRA)]
    runs, losses = continuation.compare_study(root, fourlate.ROOT, prior, FRESH, EXTRA)
    if losses != MISSES:
        raise ValueError(f"unexpected previous misses {losses}")
    for key in sorted(missed(runs[0], False) | {k for k, r in runs[1].items()
                                               if int(r["better_prefixes"])}):
        print(key, "hits", *(r[key]["n50"] or "-" for r in runs),
              "fixed gap closed", *(round(100 * (1 - float(r[key]["gap1024"])), 3)
                                    for r in runs))
    return runs, losses


def historical(root):
    """Repeat the earlier screen matches, independent sample and other functions."""
    functions = tuple(f for f in range(1, 25) if f != 16)
    ids = screen_corner.selected(path(ninth.ROOT, "screen"))
    for name, prior, dims, fs, instances in [
        ("follow", "follow", (640,), (16,), ids),
        ("independent", "independent", (320, 640), (16,), ninth.INDEPENDENT),
        ("other", "other-new", (640,), functions, range(2501, 2511)),
        ("other-new", None, (640,), functions, range(2601, 2611)),
    ]:
        args = dict(dimensions=dims, functions=fs, instances=instances)
        pair = paired(path(root, name), 1, **args)
        if prior:
            archived = validation_runs(path(fourlate.ROOT, prior), **args)[1]
            if any(results(archived[k]) != results(r) for k, r in pair[0].items()):
                raise ValueError(f"changed baseline in {name}")
        describe(name, pair)
    unseen = paired(path(root, "unseen"), 1, functions=(16,), instances=range(20101, 20201))
    describe("unseen", unseen)
    return unseen


def remaining(root, runs, unseen):
    """Check shared misses beyond the original caps without changing the scores."""
    for name, baseline, d, ids in [("held", runs, 640, (2622, 2631)),
                                   ("unseen320", unseen, 320, (20107, 20187)),
                                   ("unseen640", unseen, 640, (20112,))]:
        pair = paired(path(root, name), 1, dimensions=(d,), functions=(16,), instances=ids,
                      scaled=False, budget=4096)
        for short, long in zip(baseline, pair, strict=True):
            for key, row in long.items():
                check_prefix(short[key], row)
        for key in sorted(pair[0]):
            print("Remaining", key, "hits", *(version[key]["n50"] or "-" for version in pair),
                  "better", pair[1][key]["better_prefixes"])


def extensions(root, runs):
    extended = []
    for name, prior, d, instances in [
        ("extension", None, 640, sorted(k[2] for k in MISSES)),
        ("previous", "extension", 640, sorted(k[2] for k in fourlate.MISSES)),
        ("prior", "previous", 640, (2347,)),
        ("extension640", "extension640", 640, (2126,)),
        ("extension320", "extension320", 320, sweep.SMALL),
    ]:
        args = dict(dimensions=(d,), functions=(16,), instances=instances, scaled=False, budget=4096)
        pair = paired(path(root, name), 1, **args)
        extended.append(pair)
        for short, long in zip(runs, pair, strict=True):
            for key, row in long.items():
                check_prefix(short[key], row)
        if prior:
            archived = validation_runs(path(fourlate.ROOT, prior), **args)[1]
            if any(results(archived[k]) != results(r) for k, r in pair[0].items()):
                raise ValueError(f"changed extended baseline in {name}")
        for key, row in sorted(pair[1].items()):
            print("Extended", key, "better", row["better_prefixes"], "worse", row["worse_prefixes"])
    return continuation.combine(extended)


def inspect(key, values, points, winner):
    """Verify the evidence for the first proposal change from the measured prefix."""
    y = [round(v * 2**48) for v in values]
    initial = min(y[:3])
    peak = max(abs(v - initial) for v in y[3:11])
    low = y[0]
    gains, wins = [], []
    for j in range(0, len(y), 64):
        before = low
        records = 0
        for value in y[j:j+64]:
            if value < low:
                low = value
                records += 1
        gains.append(before - low)
        wins.append(records)
    center = (points[0] + winner) // 2
    if len(y) == 256:
        valid = wins[1] >= 4 and wins[2] >= 2 and wins[3] == 0 and gains[2] < peak
        radius = 0.04
    elif len(y) == 384:
        if wins[1] < 4 and gains[4] >= 2 * peak:
            valid = wins[5] > wins[4] >= 8
            radius = 0.05
        else:
            valid = (gains[1] > 4 * peak and sum(gains[2:4]) < 2 * peak
                     and sum(gains[4:6]) < 2 * peak and min(wins[4:6]) >= 4)
            radius = 0.04
            center = (center + winner) // 2
    elif len(y) == 64 + 17 * ((key[0] + 63) // 64):
        first = y[64:80]
        valid = (sum(v < y[0] for v in first) == 1 and min(first) < min(y[:64])
                 and min(first) < min(y[81:97]) and y[-18] < min(y[:-18])
                 and y[-1] < min(y[:-1]))
        center = points[-1]
        radius = 0.04 / (1 + 4 * (len(y) - 64) / key[0])
    else:
        raise ValueError(f"unexpected change on {key} after {len(y)} calls")
    if not valid:
        raise ValueError(f"unconfirmed review on {key}")
    print("Review", key, "through", len(y), "best call", y.index(low) + 1,
          "records", wins, "gains / peak", [round(v / peak, 3) for v in gains])
    return center, radius


def pilots(root, runs, extended):
    """Keep rejected alternatives outside the main success and timing counts."""
    for name, ids, reference, budget in [("long", (2527,), extended, 4096),
                                          ("loose", (472, 572, 2554), runs, 2048)]:
        before, trial = validation_runs(path(root, name), dimensions=(640,), functions=(16,),
                                        instances=ids, scaled=False, budget=budget)
        for key, row in sorted(trial.items()):
            check_trial(row)
            if results(before[key]) != results(reference[0][key]):
                raise ValueError(f"changed pilot baseline on {key}")
            print(name, key[2], "previous, pilot and final hits", before[key]["n50"],
                  row["n50"] or "-", reference[1][key]["n50"], "worse", row["worse_prefixes"])


def native(root):
    fourlate.layouts(root)
    # The ten-size workload exceeds only the original cache. Also test
    # twenty sizes and keep the initial speed experiment separate.
    for label, count in (("overflow", 20), ("initial-pressure", 10)):
        files = []
        for swap in ("", "-swap"):
            for suffix in ("", "-repeat", "-3"):
                file = path(root, label + swap + suffix)
                first = "current_ns" if swap else "previous_ns"
                if list(next(rebound.timings(file)))[-2] != first:
                    raise ValueError(f"wrong source order in {file}")
                files.append(file)
        for row in overhead(*files, batch_size=count):
            print("Balanced", label, *row[:3], *(round(v, 4) for v in row[3:]))


def audit(root, replay=None):
    controls(root, fourlate.ROOT)
    fourlate.multimodal(root)
    unseen = historical(root)
    runs, losses = study(root)
    remaining(root, runs, unseen)
    extended = extensions(root, runs)
    pilots(root, runs, extended)
    fourlate.stopping(root, runs, losses)
    short_timing([path(root, name) for name in ("weier-a", "weier-b", "fresh", "extra")],
                 intervals=True, field="stop50")
    continuation.timing(root, runs, losses, repeats=16, fresh=FRESH, extra=EXTRA)
    rebound.orders(root)
    native(root)
    if replay:
        full = tuple(short | long for short, long in zip(runs, extended, strict=True))
        changed = {k for k, row in full[1].items() if int(row["better_prefixes"])}
        continuation.diagnose(replay, full, changed, inspect=inspect)
    return runs, losses


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", nargs="?", type=Path, default=ROOT)
    parser.add_argument("--replay", type=Path, help="Previous optimizer source directory")
    args = parser.parse_args()
    audit(args.root, args.replay)
