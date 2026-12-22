"""Audit four fixed-budget 640D misses, their controls and wall times."""

import argparse
from pathlib import Path
from statistics import median

import continuation
import ninth
import plateau
import rebound
import screen_corner
import sweep
from compare import elapsed, median_interval, overhead, short_timing, validation_runs
from summarize import check_trial, read_trials
from wide import HERE, check_prefix, controls, describe, missed, paired, path, results

ROOT = HERE / "fourlate"
MISSES = {(640, 16, i) for i in (2409, 2454, 2457, 2459)}
FRESH = range(2501, 2551)
EXTRA = range(2551, 2601)


def study(root):
    prior = [("weier-a", range(1, 1201)), ("weier-b", range(1201, 2401)),
             ("fresh", ninth.FRESH), ("extra", ninth.EXTRA)]
    runs, losses = continuation.compare_study(root, ninth.ROOT, prior, FRESH, EXTRA)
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
        ("other", "other-new", (640,), functions, range(2401, 2411)),
        ("other-new", None, (640,), functions, range(2501, 2511)),
    ]:
        args = dict(dimensions=dims, functions=fs, instances=instances)
        pair = paired(path(root, name), 1, **args)
        if prior:
            archived = validation_runs(path(ninth.ROOT, prior), **args)[1]
            if any(results(archived[k]) != results(r) for k, r in pair[0].items()):
                raise ValueError(f"changed baseline in {name}")
        describe(name, pair)


def extensions(root, runs):
    extended = []
    for name, prior, d, instances in [
        ("extension", None, 640, sorted(k[2] for k in MISSES)),
        ("previous", "extension", 640, (2347,)),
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
            archived = validation_runs(path(ninth.ROOT, prior), **args)[1]
            if any(results(archived[k]) != results(r) for k, r in pair[0].items()):
                raise ValueError(f"changed extended baseline in {name}")
        for key, row in sorted(pair[1].items()):
            print("Extended", key, "better", row["better_prefixes"], "worse", row["worse_prefixes"])
    return continuation.combine(extended)


def pilots(root, runs):
    """Keep deliberately rejected versions outside the final comparison."""
    for name, ids in [("early", (2457,)),
                      ("broad", (23, 204, 468, 1312, 1379, 1696, 2383, 2454, 2459))]:
        old, trial = validation_runs(path(root, name), dimensions=(640,), functions=(16,),
                                     instances=ids)
        for key, row in sorted(trial.items()):
            check_trial(row)
            if results(old[key]) != results(runs[0][key]):
                raise ValueError(f"changed pilot baseline on {key}")
            print(name, key[2], "previous, pilot and final hits", old[key]["n50"],
                  row["n50"] or "-", runs[1][key]["n50"], "worse", row["worse_prefixes"])


def inspect(key, values, points, winner):
    """Reconstruct the changed batch from the prefix before the first new proposal."""
    y = [round(v * 2**48) for v in values]
    mid = y[0]
    if len(y) == 520:
        groups = [y[i:i+17] for i in range(384, len(y), 17)]
        probes = [min(g[:16]) for g in groups]
        fits = [g[16] for g in groups]
        prior = min(y[:384])
        halfway = (prior + mid) // 2
        valid = (prior < min(y[384:]) and probes[0] > probes[1] > halfway > probes[2]
                 and all(fits[i] > probes[i] for i in range(3))
                 and all(fits[i] < probes[i] for i in (6, 7)))
        center, batch, radius = points[-1], 8, 0.04
    elif len(y) in (131, 200):
        prior = min(y[:64])
        a, b = min(y[64:80]), min(y[80:96])
        wins = lambda rows: sum(v < mid for v in rows)
        count = wins(y[64:80])
        valid = prior < a < mid and 0 < count < 4
        if len(y) == 131:
            valid &= (wins(y[80:96]) < count and prior < min(y[64:]) and a > b > y[112]
                      and min(y[96:112]) < y[112] < y[-1])
            center, batch = (points[-1] + winner) // 2, 4
        else:
            third = y[97:113]
            valid &= (wins(third) < wins(y[80:96]) and min(a, min(third)) > b > y[96]
                      and y[96] > prior > y[113] and y[-1] < min(y[:-1]))
            center, batch = points[-1], 8
        radius = 0.035
    else:
        raise ValueError(f"unexpected switch on {key} after {len(y)}")
    if not valid:
        raise ValueError(f"unexpected probe and fit ordering on {key}")
    print("Review", key[2], "batch", batch, "through", len(y), "best call", y.index(min(y)) + 1)
    return center, radius / (1 + 4 * (17 * batch / key[0]))


def stopping(root, runs, losses):
    blocks = [plateau.stopping(root, runs, losses, name=name)
              for name in ("target", "target-repeat")]
    pooled = []
    for k in sorted(losses):
        _, a, b = zip(*(row for block in blocks for row in block[k].values()))
        ratios = [y / x for x, y in zip(a, b, strict=True)]
        pooled.extend(ratios)
        print(k[2], "ms", median(a) / 1000, median(b) / 1000,
              "faster", sum(r < 1 for r in ratios), "paired ratio and sign interval",
              *(round(x, 4) for x in (median(ratios), *median_interval(ratios))))
    print("Pooled return", len(pooled), sum(r < 1 for r in pooled), round(median(pooled), 4))


def layouts(root):
    """Check source order from CSV headers before pooling the two builds."""
    for label in ("overhead", "vary", "cold", "pressure"):
        suffixes = ["", "-repeat", "-3"]
        if label == "overhead":
            suffixes.extend(["-4", "-5", "-6"])
        batch = 10 if label == "pressure" else 5
        files = []
        for swap in ("", "-swap"):
            paths = [path(root, label + swap + s) for s in suffixes]
            first = "current_ns" if swap else "previous_ns"
            for file in paths:
                if list(next(rebound.timings(file)))[-2] != first:
                    raise ValueError(f"wrong timing layout in {file}")
            for row in overhead(*paths, batch_size=batch):
                print(label + swap, *row[:3], round(row[-1], 4))
            files.extend(paths)
        for row in overhead(*files, batch_size=batch):
            print("Balanced", label, *row[:3], *(round(v, 4) for v in row[3:]))


def sensitivity(root):
    """Report the follow-up separately from the original two-layout comparison."""
    for variant in ("current", "search", "table", "cache"):
        files = [path(root, f"stress-{variant}-{i}") for i in (1, 2, 3)]
        for row in overhead(*files, batch_size=10):
            print("Ten sizes", variant, *row[:3], round(row[-1], 4))


def multimodal(root):
    """Check an independent timing repeat against the fixed-budget control."""
    file = path(root, "multimodal")
    repeat = paired(file, 4, dimensions=(320, 640), functions=range(15, 25),
                    instances=range(11, 16), scaled=False)
    reference = read_trials(path(root, "fixed"), full=True)
    for version in repeat:
        for key, row in version.items():
            if results(row) != results(reference[(*key, "Makoto")]):
                raise ValueError(f"changed multimodal repeat on {key}")
    for field in ("stop50", "duration_us"):
        times = {key: {"previous": [], "current": []} for key in repeat[0]}
        for source in (path(root, "main"), file):
            for row in rebound.timings(source):
                key = tuple(int(row[k]) for k in ("d", "f", "instance"))
                if key in times:
                    times[key][row["version"]].append(elapsed(row, field))
            ratios = [median(t["current"]) / median(t["previous"]) for t in times.values()]
            print("Multimodal cumulative", field, source.name, len(ratios),
                  *(round(x, 4) for x in (median(ratios), *median_interval(ratios))))
        short_timing([file], intervals=True, field=field)


def audit(root, replay=None):
    controls(root, ninth.ROOT)
    multimodal(root)
    historical(root)
    runs, losses = study(root)
    extended = extensions(root, runs)
    pilots(root, runs)
    stopping(root, runs, losses)
    short_timing([path(root, name) for name in ("weier-a", "weier-b", "fresh", "extra")],
                 intervals=True, field="stop50")
    continuation.timing(root, runs, losses, repeats=16, fresh=FRESH, extra=EXTRA)
    for name, repeats, ids, budget in [("focus", 16, range(11, 16), 1024),
                                       ("short-serial", 12, range(FRESH.start, EXTRA.stop), 128)]:
        file = path(root, name)
        pair = paired(file, repeats, functions=(16,), instances=ids, scaled=False, budget=budget)
        for short, long in zip(pair, runs, strict=True):
            for key, row in short.items():
                check_prefix(row, long[key])
        short_timing([file], intervals=True)
        if name == "focus":
            short_timing([file], intervals=True, field="stop50")
    rebound.orders(root, serial=True)
    layouts(root)
    sensitivity(root)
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
