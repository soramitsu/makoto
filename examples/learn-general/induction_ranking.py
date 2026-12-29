"""Compare learned and size-ranked induction on held-out byte-pair expressions.

Rotate the induction runs, timing the full CLI through publication (or failure).
The other learners run once on each case, with their own budgets. Outside the
timer compile every distinct result and check the full input domain in Python.
"""

import argparse
import hashlib
import json
import os
import platform
import re
import shutil
import struct
import subprocess
from pathlib import Path
from statistics import median
from tempfile import TemporaryDirectory
from time import perf_counter_ns


# The cost table trains on individual operators. Use compositions and guards,
# including hard cases that exhausted the original induction budget.
CASES = {
    "mask": ("x & !y", lambda x, y: x & ~y),
    "mix": ("(x ^ y) +% x", lambda x, y: ((x ^ y) + x) & 255),
    "half": ("(x >> 1u32) +% (y >> 1u32)", lambda x, y: (x >> 1) + (y >> 1)),
    "swap": ("(x <<% 1u32) | (y >> 1u32)", lambda x, y: ((x << 1) | (y >> 1)) & 255),
    "square": ("(x *% x) +% (y *% y)", lambda x, y: (x * x + y * y) & 255),
    "product": ("(x +% y) *% (x -% y)", lambda x, y: ((x + y) * (x - y)) & 255),
    "distance": ("if x >= y { x - y } else { y - x }", lambda x, y: abs(x - y)),
    "ratio": ("if y == 0 { x } else { x / y }", lambda x, y: x // y if y else x),
    "remainder": ("if y == 0 { x } else { x % y }", lambda x, y: x % y if y else x),
    "wide": ("(x as u16) + (y as u16)", lambda x, y: x + y),
    "carry": ("if x > (x +% y) { 1u8 } else { 0u8 }", lambda x, y: (x + y) >> 8),
    "minimum": ("if x < y { x } else { y }", min),
    "mean": ("(((x as u16) + (y as u16)) >> 1u32) as u8", lambda x, y: (x + y) // 2),
    "weave": ("((x >> 1u32) ^ (y <<% 1u32)) +% x", lambda x, y: (((x >> 1) ^ (y << 1)) + x) & 255),
    "xor_product": ("((x ^ y) *% (x | y)) +% y", lambda x, y: ((x ^ y) * (x | y) + y) & 255),
    "xor_half": ("(x ^ (x >> 1u32)) +% (y ^ (y >> 1u32))",
                 lambda x, y: ((x ^ (x >> 1)) + (y ^ (y >> 1))) & 255),
}
PANELS = dict(training=128, random_holdout=4096, boundary_holdout=512)
FLAGS = {
    "baseline": ["--induce"],
    "size": ["--induce", "--ranking", "size"],
    "learned": ["--induce", "--ranking", "learned"],
    "discover": ["--discover"],
    "memory": ["--learn-memory"],
    "representation": ["--learn-representation"],
    "bit-tree": ["--architecture", "bit-tree"],
}
ENV = dict(os.environ, KAMOTSU_EVIDENCE_CACHE="off")


def fixture(package, case, width=8):
    src = package / "src"
    src.mkdir(parents=True)
    (package / "Kamotsu.toml").write_text(
        '[package]\nname = "ranks"\nversion = "0.1.0"\nedition = "2027"\n'
        '[toolchain]\nmakoto = "0.1.0"\nproof_profile = "makoto-linear/3"\n'
        '[library]\nmodules = ["pair"]\n'
    )
    word = f"u{width}"
    ty = "u16" if case == "wide" else word
    (src / "pair.mkt").write_text(
        f"pub fn read(x: {word}, y: {word}) -> {ty} {{ {CASES[case][0]} }}\n"
        f"pub fn preview(x: {word}, y: {word}) -> {ty} {{ read(x, y) }}\n"
    )
    (src / "pair.spec.mkt").write_text("".join(
        f"pub fn {fn}(x: {word}, y: {word}) -> {ty}\n    ensures x == 0 && y == 0 ==> result == 0;\n"
        f"example {fn}(0, 0) admits 0;\nexample {fn}(0, 0) forbids 1;\n"
        for fn in ("read", "preview")
    ))


def check_grid(args, output, expected):
    source = subprocess.check_output(
        [args.makotoc, "emit-c", "--release", "--library", output],
        env=ENV, stderr=subprocess.PIPE, timeout=args.timeout,
    )
    main = b"""
#include <stdio.h>
int main(void) {
    for (unsigned x = 0; x < 256; ++x) {
        for (unsigned y = 0; y < 256; ++y) {
            uint16_t t = makoto_5ranks_4pair_read(x, y);
            uint16_t p = makoto_5ranks_4pair_preview(x, y);
            putchar(t & 255); putchar(t >> 8);
            putchar(p & 255); putchar(p >> 8);
        }
    }
    return 0;
}
"""
    exe = output.parent / "verify"
    subprocess.run(["clang", "-std=c11", "-O3", "-x", "c", "-", "-o", exe],
                   check=True, timeout=args.timeout, input=source + main)
    raw = subprocess.check_output([exe], timeout=args.timeout)
    if len(raw) != 65536 * 4:
        raise ValueError("incomplete native panel")
    exact = 0
    for i, (teacher, preview) in enumerate(struct.iter_unpack("<HH", raw)):
        if teacher != expected(i // 256, i % 256):
            raise ValueError(f"teacher disagrees with Python at {divmod(i, 256)}")
        exact += preview == teacher
    return dict(inputs=65536, exact=exact)


def learn(args, package, output, name):
    tool = args.baseline if name == "baseline" else args.kamotsu
    command = [tool, "--package", package, "learn", "--item", "pair::read", "--as",
               "pair::preview", "--samples", "128", "--max-error", "0", *FLAGS[name],
               "--out", output]
    start = perf_counter_ns()
    try:
        run = subprocess.run(command, env=ENV, capture_output=True, text=True, timeout=args.timeout)
    except subprocess.TimeoutExpired:
        return dict(status="timeout"), perf_counter_ns() - start
    elapsed = perf_counter_ns() - start
    if run.returncode:
        if output.exists() or "proof replay accepted all" not in run.stderr:
            raise RuntimeError(run.stderr)
        if "error[K0208]" in run.stderr and "pair::preview#" in run.stderr:
            return dict(status="proof", diagnostic=run.stderr), elapsed
        if "error[K0603]" not in run.stderr:
            raise RuntimeError(run.stderr)
        reason = run.stderr.split("error[K0603]: ")[-1].strip()
        stats = {k: int(v) for k, v in re.findall(r"(\w+)=(\d+)", reason)}
        status = "rejected"
        if reason.startswith("wide record "):
            status = "validation"
        elif stats or reason.startswith("program induction "):
            status = "fit-failed"
        return dict(status=status, diagnostic=reason, **stats), elapsed

    fit = json.loads((output / "learn.json").read_text())
    proof, model = fit["proof"], fit["model"]
    if proof["assumptions"] or not proof["obligations"] or fit["selection"] != "static":
        raise ValueError("expected a statically selected program with checked obligations")
    if model["training_rows"] != PANELS["training"]:
        raise ValueError("unexpected number of training rows")
    for key, count in PANELS.items():
        panel = fit["validation"][key]
        if panel["inputs"] != count or panel["exact"] != count:
            raise ValueError(f"unexpected {key} panel")
    if name == "baseline":
        if "ranking" in model:
            raise ValueError("use a Kamotsu build from before learned ranking as --baseline")
        rounds = model["refinement"]
        stats = dict(candidates=sum(r["candidates"] for r in rounds),
                     peak_classes=max(r["classes"] for r in rounds), rounds=len(rounds))
    elif name in ("size", "learned"):
        if model["ranking"] != name or bool(model.get("cost_table_digest")) != (name == "learned"):
            raise ValueError("unexpected induction ranking")
        stats = model["search"]
    else:
        stats = {}
    record = dict(status="published", fit=fit, **stats)
    record["queries"] = model.get("additional_queries", 0)
    if "program" in model:
        record["instructions"] = len(model["program"])
    return record, elapsed


def measure(args, root, case, offset):
    package = root / "teacher"
    fixture(package, case)
    induced = (["baseline"] if args.baseline else []) + ["size", "learned"]
    order = []
    for trial in range(args.trials):
        shift = (trial + offset) % len(induced)
        order.extend(induced[shift:] + induced[:shift])
    order.extend(["discover", "memory", "representation", "bit-tree"])

    records, outputs, panels, times = {}, {}, set(), {}
    for index, name in enumerate(order):
        output = root / f"{name}-{index}"
        record, ns = learn(args, package, output, name)
        if records.setdefault(name, record) != record:
            raise ValueError(f"inconsistent repeated fit for {case} {name}")
        times.setdefault(name, []).append(ns)
        if "fit" in record:
            fit = record["fit"]
            panels.add((fit["input_sources"], *(fit["validation"][k]["rows_digest"] for k in PANELS)))
            if len(panels) != 1:
                raise ValueError("teacher or validation rows changed between runs")
            outputs.setdefault(fit["output_sources"], output)

    grids = {key: check_grid(args, path, CASES[case][1]) for key, path in outputs.items()}
    for name, row in records.items():
        row.update(learn_ns=times[name], median_ms=median(times[name]) / 1e6)
        if "fit" in row:
            row["grid"] = grids[row["fit"]["output_sources"]]
        print(f"{case:12} {name:15} {row['status']:10} {row['median_ms']:8.1f}"
              f" {row.get('work', '-'):>10} {row.get('candidates', '-'):>10}"
              f" {row.get('peak_classes', '-'):>8} {row.get('queries', '-'):>7}"
              f" {row.get('grid', {}).get('exact', '-')}", flush=True)
    return dict(case=case, teacher=CASES[case][0], order=order, fits=records)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", help="optional Kamotsu build before ranked induction")
    parser.add_argument("--kamotsu", default="kamotsu")
    parser.add_argument("--makotoc", default="makotoc", help="C backend for all variants")
    parser.add_argument("--trials", type=int, default=3, help="repetitions per induction mode")
    parser.add_argument("--timeout", type=int, default=30, help="seconds per external command")
    parser.add_argument("--report", type=Path, help="JSON with fits, failures and raw timings")
    args = parser.parse_args()
    if args.trials < 1 or args.timeout < 1:
        parser.error("trials and timeout must be positive")
    builds = {}
    for key in ("kamotsu", "baseline", "makotoc"):
        tool = getattr(args, key)
        if tool:
            path = shutil.which(tool)
            if path is None:
                parser.error(f"could not find {tool}")
            builds[key] = hashlib.sha256(Path(path).read_bytes()).hexdigest()
    runs = []
    report = dict(host=platform.platform(), builds=builds, timeout=args.timeout, runs=runs)
    print("case         mode            status           ms       work candidates     peak queries grid-exact")
    with TemporaryDirectory() as workspace:
        for i, case in enumerate(CASES):
            runs.append(measure(args, Path(workspace) / case, case, i))
            if args.report:
                args.report.write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
