"""Compare 640D replay in three separate libraries, using all six execution orders."""

import argparse
import csv
import ctypes
import itertools
import random
import shutil
import subprocess
import tempfile
from pathlib import Path

NAMES = ("prior", "previous", "current")


def orders():
    rng = random.Random(0)
    group = list(itertools.permutations(NAMES))
    for _ in range(240):
        rng.shuffle(group)
        yield from group


def build(root, version):
    folder = root / version
    shutil.copyfile(Path(__file__).with_name("bend8") / "isolate.rs", folder / "isolate.rs")
    shutil.copyfile(root / "costs.bin", folder / "costs.bin")
    subprocess.run(["rustc", "-O", "--edition=2021", "--crate-type=cdylib",
                    "isolate.rs", "-o", "isolate.so"], cwd=folder, check=True)
    measure = ctypes.CDLL(str(folder / "isolate.so")).time_replay
    measure.argtypes = []
    measure.restype = ctypes.c_uint64
    return measure


def run(root, prior, previous, out):
    import benchmark
    import overhead

    overhead.prepare(root, previous)
    for name in benchmark.sources(prior):
        dst = root / "prior" / name
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(prior / name, dst)
    measures = {v: build(root, v) for v in NAMES}
    for measure in measures.values():
        measure()
    with out.open("x", newline="") as dest:
        writer = csv.writer(dest, lineterminator="\n")
        writer.writerow(("order", *NAMES))
        for order in orders():
            times = {v: measures[v]() for v in order}
            writer.writerow((" ".join(order), *(times[v] for v in NAMES)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prior", type=Path, required=True)
    parser.add_argument("--previous", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        run(Path(folder), args.prior, args.previous, args.out)
