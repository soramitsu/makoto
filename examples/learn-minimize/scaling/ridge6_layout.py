"""Time independently built libraries in fresh processes with every load order."""

import argparse
import csv
import ctypes
import gzip
from statistics import median
from itertools import permutations
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from bend8_isolate import NAMES, build, orders
from wide import path


def audit(root):
    pooled = []
    for i, order in enumerate(permutations(NAMES), 1):
        file = path(root, f"load-{i}")
        ratios = []
        with (gzip.open if file.suffix == ".gz" else open)(file, "rt") as data:
            for row, sequence in zip(csv.DictReader(data), orders(), strict=True):
                if row["order"] != " ".join(sequence) or min(int(row[k]) for k in NAMES) <= 0:
                    raise ValueError(f"invalid timings in {file.name}")
                ratios.append(int(row["current"]) / int(row["previous"]))
        print("Load order", i, *order, round(median(ratios), 4))
        pooled.extend(ratios)
    print("All six load orders", len(pooled), round(median(pooled), 4))


def measure(root, order, dest):
    # Load first. The existing harness times only the five Rust searches.
    functions = {}
    for name in order:
        measure_group = ctypes.CDLL(str(root / name / "isolate.so")).time_replay
        measure_group.argtypes = []
        measure_group.restype = ctypes.c_uint64
        functions[name] = measure_group
    for name in NAMES:
        functions[name]()
    with dest.open("x", newline="") as data:
        writer = csv.writer(data, lineterminator="\n")
        writer.writerow(("order", *NAMES))
        for sequence in orders():
            times = {v: functions[v]() for v in sequence}
            writer.writerow((" ".join(sequence), *(times[v] for v in NAMES)))


def run(root, prior, previous, out):
    import benchmark
    import overhead

    overhead.prepare(root, previous)
    for name in benchmark.sources(prior):
        dst = root / "prior" / name
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(prior / name, dst)
    for name in NAMES:
        build(root, name)
    for i, order in enumerate(permutations(NAMES), 1):
        dest = out / f"load-{i}.csv"
        print(dest.name, *order, flush=True)
        subprocess.run([sys.executable, __file__, "--measure", str(root),
                        *order, "--out", str(dest)], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prior", type=Path)
    parser.add_argument("--previous", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--measure", nargs=4, help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.measure:
        measure(Path(args.measure[0]), args.measure[1:], args.out)
    elif args.prior and args.previous:
        with tempfile.TemporaryDirectory() as folder:
            run(Path(folder), args.prior, args.previous, args.out)
    else:
        parser.error("provide both --prior and --previous")
