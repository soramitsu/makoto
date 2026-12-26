"""Compare boosted integer trees with tree, ReLU and automatic selection.

Use identical checked teachers and labeled calls across builds. Verify all
native predictions on the four-level grids before timing shuffled batches.
"""

import argparse
import ctypes as c
import hashlib
import json
import os
import platform
import shutil
import subprocess
import sys
from itertools import product
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
from time import perf_counter_ns

from benchmark import U8, timed


CASES = {"three": 3, "six": 6, "even": 6, "pairs": 4, "distance": 2}
# Use the original tree and ReLU algorithms in the baseline compiler.
FITS = [
    ("tree", "baseline", "tree", "latency"),
    ("relu", "baseline", "relu", "latency"),
    ("boosted", "current", "boosted", "latency"),
    ("old_auto", "baseline", "auto", "latency"),
    ("new_auto", "current", "auto", "latency"),
    ("old_size", "baseline", "auto", "size"),
    ("new_size", "current", "auto", "size"),
]
ENV = dict(os.environ, KAMOTSU_EVIDENCE_CACHE="off")


def fixture(package, case):
    src = package / "src"
    src.mkdir(parents=True)
    (package / "Kamotsu.toml").write_text(
        '[package]\nname = "levels"\nversion = "0.1.0"\nedition = "2027"\n'
        '[toolchain]\nmakoto = "0.1.0"\n[library]\nmodules = ["sensor"]\n'
    )
    width = CASES[case]
    names = [f"x{i}" for i in range(width)]
    params = ", ".join(f"{x}: u8" for x in names)
    grid = list(product(range(4), repeat=width))
    if case == "distance":
        expr = "if x0 > x1 { x0 - x1 } else { x1 - x0 }"
        labels = bytes(abs(a - b) for a, b in grid)
        limit = 3
    elif case == "pairs":
        expr = ("(if x0 >= 2 && x1 >= 2 { 2u8 } else { 0u8 }) + "
                "(if x2 >= 2 && x3 >= 2 { 0u8 } else { 3u8 })")
        labels = bytes(3 + 2 * (min(a, b) >= 2) - 3 * (min(c, d) >= 2)
                       for a, b, c, d in grid)
        limit = 5
    else:
        expr = " + ".join(f"(if {x} >= 2 {{ 1u8 }} else {{ 0u8 }})" for x in names)
        labels = bytes(sum(v >= 2 for v in row) for row in grid)
        limit = width
    (src / "sensor.mkt").write_text(
        f"pub fn read({params}) -> u8 {{\n    {expr}\n}}\n"
        f"pub fn preview({params}) -> u8 {{\n    read({', '.join(names)})\n}}\n"
    )
    # The contracts bound the answer on the grid. Python checks exact equality.
    guard = " && ".join(f"{x} <= 3" for x in names)
    zeros = ", ".join("0" for _ in names)
    (src / "sensor.spec.mkt").write_text("".join(
        f"pub fn {fn}({params}) -> u8\n    ensures {guard} ==> result <= {limit};\n"
        f"example {fn}({zeros}) admits 0;\nexample {fn}({zeros}) forbids 255;\n"
        for fn in ("read", "preview")
    ))
    # Hold out entire threshold patterns. Each retained pattern still covers
    # both levels on each side of every split.
    train = [i for i, y in enumerate(labels) if case != "even" or y % 2 == 0]
    (package.parent / "rows.json").write_text(json.dumps([grid[i] for i in train]))
    return grid, labels, train


def learn(tool, package, output, architecture, objective, count, timeout):
    command = [tool, "--package", package, "learn", "--item", "sensor::read",
               "--as", "sensor::preview", "--inputs", package.parent / "rows.json",
               "--max-error", "0", "--selection", "static", "--architecture", architecture,
               "--optimize", objective, "--out", output]
    start = perf_counter_ns()
    try:
        run = subprocess.run(command, env=ENV, text=True, capture_output=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return dict(status="timeout", learn_ns=perf_counter_ns() - start)
    elapsed = perf_counter_ns() - start
    if run.returncode:
        diagnostic = run.stdout + run.stderr
        if run.returncode != 1 or output.exists() or "K0603" not in diagnostic:
            raise RuntimeError(diagnostic)
        status = "no fit" if f"no {architecture} model" in diagnostic else "rejected"
        return dict(status=status, diagnostic=diagnostic, learn_ns=elapsed)
    report = json.loads((output / "learn.json").read_text())
    proof, validation = report["proof"], report["validation"]
    if (proof["assumptions"] or not proof["obligations"]
            or validation["inputs"] != count or validation["exact"] != count
            or validation["max_error"] or validation["total_error"]
            or report["selection"] != "static" or report["optimize"] != objective
            or report["model"]["architecture"] != architecture):
        raise ValueError(f"unchecked or inaccurate fit in {output}")
    for filename in ("Kamotsu.toml", "src/sensor.spec.mkt"):
        if (package / filename).read_bytes() != (output / filename).read_bytes():
            raise ValueError(f"unexpected change to {filename}")
    source = (output / "src/sensor.mkt").read_bytes()
    body = source.split(b"pub fn preview", 1)[1]
    return dict(status="ok", learn_ns=elapsed, body_bytes=len(body[body.index(b"{"):].strip()),
                fit=report)


def compile_pair(makotoc, output, width, timeout, flags):
    generated = subprocess.run([makotoc, "emit-c", "--library", "--release", output],
                               capture_output=True, text=True, env=ENV, timeout=timeout)
    if generated.returncode:
        raise RuntimeError(generated.stderr)
    params = ", ".join(f"const uint8_t *x{i}" for i in range(width))
    inputs = ", ".join(f"x{i}[i]" for i in range(width))
    code = generated.stdout
    for fn in ("read", "preview"):
        code += f"""
void batch_{fn}({params}, uint8_t *out, size_t n) {{
    for (size_t i = 0; i < n; i++) out[i] = makoto_6levels_6sensor_{fn}({inputs});
}}
"""
    darwin = sys.platform == "darwin"
    lib = output.with_suffix(".dylib" if darwin else ".so")
    subprocess.run(["clang", "-std=c11", *flags, "-fPIC", "-dynamiclib" if darwin else "-shared",
                    "-x", "c", "-", "-o", lib], input=code, text=True, check=True, timeout=timeout)
    dll = c.CDLL(str(lib))
    pair = dll.batch_read, dll.batch_preview
    for fn in pair:
        fn.argtypes = [c.POINTER(U8)] * (width + 1) + [c.c_size_t]
        fn.restype = None
    return pair


def columns(grid, indices):
    return tuple((U8 * len(indices)).from_buffer_copy(bytes(grid[i][j] for i in indices))
                 for j in range(len(grid[0])))


def measure(args, directory, case, flags):
    package = directory / "teacher"
    grid, labels, train = fixture(package, case)
    domain = range(len(grid))
    unseen = sorted(set(domain).difference(train))
    inputs = columns(grid, domain)
    fits, functions, predictions, compiled = {}, {}, {}, {}
    sources = set()
    print(f"\n{case}  {len(train)} fit rows, {len(unseen)} held out", flush=True)
    print("request   selected         body   proofs  learn ms  held-out max / total", flush=True)
    for name, build, architecture, objective in FITS:
        output = directory / name
        tool = args.baseline if build == "baseline" else args.kamotsu
        record = learn(tool, package, output, architecture, objective, len(train), args.timeout)
        fits[name] = record
        if record["status"] != "ok":
            print(f"{name:9} {record['status']}", flush=True)
            continue
        report = record["fit"]
        if build == "baseline" and any(t["family"] == "boosted" for t in report["model"]["trials"]):
            raise ValueError("--baseline must precede the addition of boosted trees")
        sources.add((report["input_sources"], report["validation"]["rows_digest"]))
        if len(sources) != 1:
            raise ValueError("teacher or fit inputs changed between runs")
        # Independent CLI fits can emit identical packages. Compile each
        # source once, so identical winners also use the same machine code.
        source = report["output_sources"]
        if source not in compiled:
            compiled[source] = compile_pair(args.makotoc, output, len(grid[0]), args.timeout, flags)
        for key, fn in zip(("teacher", name), compiled[source]):
            result = (U8 * len(grid))()
            fn(*inputs, result, len(grid))
            if key == "teacher" and bytes(result) != labels:
                raise ValueError(f"teacher disagrees with Python in {case}")
            functions[key] = fn
            predictions[key] = bytes(result)
        if any(predictions[name][i] != labels[i] for i in train):
            raise ValueError(f"native training mismatch in {case} {name}")
        errors = [abs(predictions[name][i] - labels[i]) for i in unseen]
        if errors:
            record["held_out"] = dict(exact=errors.count(0), max_error=max(errors),
                                      total_error=sum(errors))
        error = f"{max(errors)} / {sum(errors)}" if errors else "—"
        print(f"{name:9} {report['model']['family']:15} {record['body_bytes']:6}"
              f" {report['proof']['obligations']:7} {record['learn_ns']/1e6:9.1f}  {error}",
              flush=True)

    # Validate each timed batch against its independently checked output on
    # the whole grid. For holdouts this includes any generalization errors.
    order = list(domain) * (262144 // len(grid))
    Random(71).shuffle(order)
    inputs = columns(grid, order)
    answers = {key: (U8 * len(order)).from_buffer_copy(bytes(values[i] for i in order))
               for key, values in predictions.items()}
    timings = []
    pairs = [("tree", "boosted"), ("relu", "boosted"), ("old_auto", "new_auto"),
             ("old_size", "new_size"), ("teacher", "boosted")]
    pairs = [(a, b) for a, b in pairs if a in functions and b in functions]
    compared = {name for pair in pairs for name in pair}
    pairs.extend(("teacher", name) for name in fits if name in functions and name not in compared)
    for left, right in pairs:
        timing = timed(f"{left} to {right}", len(order), [functions[left], functions[right]],
                       inputs, [answers[left], answers[right]], args.trials)
        timing["left_ns_per_row"] = timing.pop("exact_ns_per_item")
        timing["right_ns_per_row"] = timing.pop("learned_ns_per_item")
        timing["right_wins"] = timing.pop("learned_wins")
        timings.append(dict(left=left, right=right, **timing))
    return dict(case=case, training=len(train), held_out=len(unseen), fits=fits, timings=timings)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", required=True, help="Kamotsu before boosted trees")
    parser.add_argument("--kamotsu", default="kamotsu")
    parser.add_argument("--makotoc", default="makotoc", help="same C backend for both builds")
    parser.add_argument("--scalar", action="store_true",
                        help="disable Clang inlining and vectorization in the same native batches")
    parser.add_argument("--trials", type=int, default=40)
    parser.add_argument("--timeout", type=int, default=90, help="seconds per external command")
    parser.add_argument("--report", type=Path, help="JSON with fits, failures and raw timings")
    args = parser.parse_args()
    if args.trials < 2 or args.trials % 2 or args.timeout < 1:
        parser.error("trials must be positive and even, timeout must be positive")
    compiler = shutil.which(args.makotoc)
    if compiler is None:
        parser.error(f"could not find {args.makotoc}")
    tools = dict(baseline=args.baseline, current=args.kamotsu, clang="clang")
    builds = {name: subprocess.check_output([tool, "--version"], text=True).splitlines()[0]
              for name, tool in tools.items()}
    builds["makotoc_sha256"] = hashlib.sha256(Path(compiler).read_bytes()).hexdigest()
    flags = ["-O3"]
    if args.scalar:
        flags += ["-fno-vectorize", "-fno-slp-vectorize", "-fno-inline"]
    runs = []
    report = dict(builds=builds, host=platform.platform(), cpus=os.cpu_count(),
                  mode="scalar" if args.scalar else "default", clang_flags=flags,
                  load_start=os.getloadavg(), timeout=args.timeout, runs=runs)
    with TemporaryDirectory() as workspace:
        for case in CASES:
            runs.append(measure(args, Path(workspace) / case, case, flags))
    report["load_end"] = os.getloadavg()
    if args.report:
        args.report.write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
