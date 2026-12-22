"""Check every input on the earlier Weierstrass cases, with live reruns on divergence."""

import argparse
import csv
import hashlib
import shutil
import struct
import subprocess
import tempfile
from pathlib import Path

import benchmark
import numpy as np
import paired
from reconsider import HERE, cases


def verify(y, row):
    """Validate the captured old trace against all archived objective fields."""
    best = np.minimum.accumulate(y)
    opt = float(row["fopt"])
    gap = (best - opt) / (best[0] - opt)
    if (len(y) != int(row["calls"]) or not np.isfinite(y).all()
            or float(row["f0"]) != best[0] or float(row["best"]) != best[-1]
            or any(float(row[f"gap{n}"]) != gap[n-1] for n in benchmark.CHECKPOINTS)):
        raise ValueError(f"unexpected previous measurements on {row}")
    for t in benchmark.TARGETS:
        hits = np.flatnonzero(gap <= (100 - t) / 100)
        if (str(hits[0] + 1) if hits.size else "") != row[f"n{t}"]:
            raise ValueError(f"unexpected previous hit on {row}")


def replay(root, previous, dest, cache=None, reference=cases, ends=(2700, 20200)):
    for v, source in (("previous", previous), ("current", benchmark.SOURCE.parent)):
        for name in ("minimize.rs", "minimize/block.rs"):
            data = (source / name).read_bytes()
            print(v, name, hashlib.sha256(data).hexdigest(), flush=True)
            target = root / v / name
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
    shutil.copyfile(HERE / "reconsider/path.rs", root / "path.rs")
    subprocess.run(["rustc", "-O", "--edition=2021", "path.rs"], cwd=root, check=True)
    if cache is None:
        binary = paired.build(root, "capture", previous)
        paired.initialize({"previous": binary}, range(11, 16))
        # Split at the gap. A list of hundreds of individual instance IDs
        # exceeds COCO's selection buffer even when the count is valid.
        options = "dimensions: 320,640 function_indices: 16"
        suites = (paired.InstanceSuites(range(1, ends[0] + 1), options),
                  paired.InstanceSuites(range(20001, ends[1] + 1), options))
    with dest.open("x", newline="") as out, subprocess.Popen(
            [root / "path"], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("d", "instance", "budget", "trace_sha256", "first_change"))
        try:
            for n, ((d, f, i), row) in enumerate(reference(), 1):
                if cache is None:
                    benchmark.suite = suites[int(i > ends[0])]
                    values = []
                    benchmark.run_case(d, f, i, scaled=True, trace=values)
                else:
                    values = np.load(cache / f"{d}_{i}.npy", allow_pickle=False)
                y = np.asarray(values, dtype="<f8")
                verify(y, row)
                data = y.tobytes()
                proc.stdin.write(struct.pack("<Q", d) + data)
                proc.stdin.flush()
                changed = int(proc.stdout.readline())
                writer.writerow((d, i, len(y), hashlib.sha256(data).hexdigest(), changed))
                if changed or n % 100 == 0:
                    print(n, d, i, changed, flush=True)
                    out.flush()
        finally:
            proc.stdin.write(bytes(8))
            proc.stdin.close()
        if proc.wait():
            raise RuntimeError("path comparison failed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--previous", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--cache", type=Path, help="Previously measured old costs as D_I.npy files")
    parser.add_argument("--study", choices=("reconsider", "range14", "horizon5", "trough7", "bend8", "ridge6"), default="reconsider")
    args = parser.parse_args()
    options = {}
    if args.study == "range14":
        import range14
        options = dict(reference=range14.cases, ends=(2800, 20300))
    elif args.study == "horizon5":
        import horizon5
        options = dict(reference=horizon5.cases, ends=(2900, 20400))
    elif args.study == "ridge6":
        import ridge6
        options = dict(reference=ridge6.cases, ends=(3300, 20800))
    elif args.study == "bend8":
        import bend8
        options = dict(reference=bend8.cases, ends=(3200, 20700))
    elif args.study == "trough7":
        import trough7
        options = dict(reference=trough7.cases, ends=(3000, 20500))
    with tempfile.TemporaryDirectory() as tmp:
        replay(Path(tmp), args.previous, args.out, args.cache, **options)
