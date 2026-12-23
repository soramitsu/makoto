"""Generate live paired measurements for the 128-, 256- and 384-call reviews."""

import argparse
import csv
import itertools
import tempfile
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import benchmark
import paired


def studies():
    high = (320, 640)
    previous = [1916, 2000, 2068, 20107, 20187]
    wide = [2126, 2347, 2409, 2454, 2457, 2459, 2506, 2527, 2550, 2554,
            2622, 2631, 20088, 20112, 20132, 20144, 20147, 20167, 20177, 20187]
    # (dimensions, functions, instances, repeats, scaled, fixed cap)
    return {
        "replay320": ((320,), (16,), [20107, 20187], 1, False, 1024),
        "replay640": ((640,), (16,), [2622, 2631, 20112, 20132], 1, False, 1024),
        "scaled640": ((640,), (16,), [2622, 2631, 20112, 20132], 1, True, 1024),
        "extension320": ((320,), (16,), previous, 1, False, 4096),
        "extension640": ((640,), (16,), wide, 1, False, 4096),
        "fixed": (benchmark.DIMS, range(1, 25), range(11, 16), 1, False, 1024),
        "scaled": (benchmark.DIMS, range(1, 25), range(11, 16), 1, True, 1024),
        "family": (high, (19, 24), range(66, 86), 1, True, 1024),
        "short": (high, (16,), range(2701, 2751), 12, False, 128),
        "sphere": (high, (1,), range(2701, 2751), 12, False, 128),
        "fresh": (high, (16,), range(2701, 2801), 1, True, 1024),
        "independent": (high, (16,), range(20201, 20301), 1, True, 1024),
        "other": ((640,), [f for f in range(1, 25) if f != 16], range(2701, 2711), 1, True, 1024),
    }


def initialize(paths, trials):
    paired.initialize(paths, range(11, 16))
    # Suites are small when restricted to the required (dimension, function) pairs.
    # Reuse a suite for consecutive pairs from the same study in this worker.
    global active, suites
    active, suites = None, trials


def trial(job):
    global active
    name, args = job
    if active != name:
        ds, fs, ids = suites[name][:3]
        options = ("dimensions: " + ",".join(map(str, ds))
                   + " function_indices: " + ",".join(map(str, fs)))
        benchmark.suite = paired.InstanceSuites(ids, options)
        active = name
    return paired.run_pair(args)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--previous", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("names", nargs="*")
    parser.add_argument("--study", choices=("reconsider", "range14", "horizon5", "trough7", "bend8", "ridge6"), default="reconsider")
    args = parser.parse_args()
    if args.study == "range14":
        import range14
        trials = range14.studies()
    elif args.study == "horizon5":
        import horizon5
        trials = horizon5.studies()
    elif args.study == "ridge6":
        import ridge6
        trials = ridge6.studies()
    elif args.study == "bend8":
        import bend8
        trials = bend8.studies()
    elif args.study == "trough7":
        import trough7
        trials = trough7.studies()
    else:
        trials = studies()
    args.out.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory() as folder:
        paths = {v: paired.build(Path(folder), v, s) for v, s in
                 (("previous", args.previous), ("current", benchmark.SOURCE.parent))}
        with ProcessPoolExecutor(args.workers, initializer=initialize, initargs=(paths, trials)) as pool:
            for name in args.names or trials:
                ds, fs, ids, repeat, scaled, cap = trials[name]
                jobs = [(name, (*k, repeat, scaled, cap))
                        for k in sorted(itertools.product(ds, fs, ids), reverse=True)]
                with (args.out / (name + ".csv")).open("x", newline="") as file:
                    for n, rows in enumerate(pool.map(trial, jobs), 1):
                        if n == 1:
                            writer = csv.DictWriter(file, fieldnames=list(rows[0]), lineterminator="\n")
                            writer.writeheader()
                        writer.writerows(rows)
                        file.flush()
                        if n % 50 == 0 or n == len(jobs):
                            print(name, n, len(jobs), flush=True)


if __name__ == "__main__":
    main()
