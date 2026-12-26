"""Compare greedy and error-bounded trees, then compare automatic selection across builds.

Both builds receive identical teachers. Time their two selected programs on
the same shuffled byte batches using a single C backend. Errors cover all 256 bytes.
"""

import argparse
import ctypes as c
import hashlib
import json
import shutil
import subprocess
import sys
from bisect import bisect_right
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
from time import perf_counter_ns

from benchmark import U8, timed


# The first case samples only x=0..5. All other cases use exhaustive labels.
# "exposure" uses the original cuts in src/exposure.mkt as a control.
CASES = [
    ("six", [3, 4, 5], [0, 2, 3, 5], 1, 6),
    ("skew", [16, 32, 112], [0, 1, 2, 3], 0, 256),
    ("irregular", [8, 16, 48, 97, 202], [0, 1, 2, 3, 4, 5], 1, 256),
    ("exposure", [32, 128, 208], [0, 1, 2, 3], 0, 256),
]


def fixture(package, cuts, labels, limit):
    src = package / "src"
    src.mkdir(parents=True)
    (package / "Kamotsu.toml").write_text(
        '[package]\nname = "steps"\nversion = "0.1.0"\nedition = "2027"\n'
        '[toolchain]\nmakoto = "0.1.0"\n[library]\nmodules = ["sensor"]\n'
    )
    body = "".join(f"    if x < {c} {{ return {y}; }}\n" for c, y in zip(cuts, labels))
    (src / "sensor.mkt").write_text(
        "pub fn read(x: u8) -> u8 {\n" + body + f"    {labels[-1]}\n}}\n"
        "pub fn preview(x: u8) -> u8 {\n    read(x)\n}\n"
    )
    guards = [f"x < {cuts[0]}"]
    guards.extend(f"{a} <= x < {b}" for a, b in zip(cuts, cuts[1:]))
    guards.append(f"{cuts[-1]} <= x")
    specs = []
    for name, error in [("read", 0), ("preview", limit)]:
        specs.append(f"pub fn {name}(x: u8) -> u8")
        for guard, y in zip(guards, labels):
            specs.append(f"    ensures {guard} ==> {max(0, y - error)} <= result <= {y + error}")
        specs[-1] += ";"
        specs.extend([f"example {name}(0) admits 0;", f"example {name}(255) forbids 0;"])
    (src / "sensor.spec.mkt").write_text("\n".join(specs) + "\n")


def invoke(*args):
    run = subprocess.run(args, capture_output=True, text=True)
    if run.returncode:
        raise RuntimeError(run.stdout + run.stderr)
    return run.stdout


def native(makotoc, output):
    source = invoke(makotoc, "emit-c", "--library", "--release", output)
    batch = """
    void preview_batch(const uint8_t *x, uint8_t *out, size_t n) {
        for (size_t i = 0; i < n; ++i) out[i] = makoto_5steps_6sensor_preview(x[i]);
    }
    """
    darwin = sys.platform == "darwin"
    lib = output.parent / ("steps.dylib" if darwin else "steps.so")
    subprocess.run(["clang", "-std=c11", "-O3", "-fPIC", "-dynamiclib" if darwin else "-shared",
                    "-x", "c", "-", "-o", lib], input=source + batch, text=True, check=True)
    function = c.CDLL(str(lib)).preview_batch
    function.argtypes = [c.POINTER(U8), c.POINTER(U8), c.c_size_t]
    function.restype = None
    return function


def measure(tool, makotoc, directory, case, architecture):
    name, cuts, labels, limit, count = case
    package, output = directory / "teacher", directory / "model"
    fixture(package, cuts, labels, limit)
    sample = []
    if count < 256:
        rows = directory / "rows.json"
        rows.write_text(json.dumps([[x] for x in range(count)]))
        sample = ["--inputs", rows]
    start = perf_counter_ns()
    invoke(tool, "--package", package, "learn", "--item", "sensor::read", "--as", "sensor::preview",
           "--max-error", str(limit), "--architecture", architecture, "--selection", "native",
           *sample, "--out", output)
    elapsed = perf_counter_ns() - start
    fit = json.loads((output / "learn.json").read_text())
    model = fit["model"]
    if architecture == "tree" and any(t["family"] == "error-tree" for t in model["trials"]):
        raise ValueError("--baseline must be built before error-bounded trees were added")
    if architecture != "auto" and model["family"] != architecture:
        raise ValueError(f"expected {architecture} for {name}")
    selected = fit["attempts"][fit["selected_attempt"]]
    if (fit["proof"]["assumptions"] or not fit["proof"]["obligations"]
            or not selected["accepted"] or selected["native"]["rows"] != count):
        raise ValueError(f"unverified or incomplete timing for {name}")

    # Recompile the emitted package and check even the 250 unseen bytes in "six".
    function = native(makotoc, output)
    answers = (U8 * 256)()
    function((U8 * 256)(*range(256)), answers, 256)
    errors = [abs(value - labels[bisect_right(cuts, x)]) for x, value in enumerate(answers)]
    if max(errors) > limit:
        raise ValueError(f"byte-domain check failed for {name}")
    validation = fit["validation"]
    if (validation["inputs"] != count or validation["max_error"] != max(errors[:count])
            or validation["total_error"] != sum(errors[:count])):
        raise ValueError(f"inconsistent fit report for {name}")
    body = (output / "src" / "sensor.mkt").read_bytes().split(b"pub fn preview", 1)[1]
    body = body[body.index(b"{"):].strip()
    print(f"{model['family']:10} {len(body):5} {max(errors):3} {sum(errors):4}", flush=True)
    full = dict(exact=errors.count(0), max_error=max(errors), total_error=sum(errors))
    result = dict(learn_ns=elapsed, full_domain=full, preview_bytes=len(body), fit=fit)
    return result, function, bytes(answers)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", required=True, help="Kamotsu built before bounded trees")
    parser.add_argument("--kamotsu", default="kamotsu")
    parser.add_argument("--makotoc", default="makotoc", help="shared compiler for final timings")
    parser.add_argument("--report", type=Path, help="JSON with per-candidate paired timing and errors")
    args = parser.parse_args()
    if not shutil.which(args.makotoc):
        parser.error(f"could not find {args.makotoc}")
    tools = {"baseline": args.baseline, "current": args.kamotsu}
    builds = {k: invoke(path, "--version").strip() for k, path in tools.items()}
    compiler = Path(shutil.which(args.makotoc))
    builds["makotoc_sha256"] = hashlib.sha256(compiler.read_bytes()).hexdigest()
    builds["clang"] = invoke("clang", "--version").splitlines()[0]
    records = []
    batch = bytearray(range(256)) * 4096
    Random(71).shuffle(batch)
    array = U8 * len(batch)
    print("case       version  requested  selected   bytes max  sum")
    with TemporaryDirectory() as temp:
        for case in CASES:
            for mode in ("direct", "auto"):
                pair, functions, answers = {}, [], []
                for version, tool in tools.items():
                    architecture = "tree" if version == "baseline" else "error-tree"
                    if mode == "auto":
                        architecture = "auto"
                    print(f"{case[0]:10} {version:8} {architecture:10}", end=" ")
                    dest = Path(temp) / case[0] / mode / version
                    pair[version], fn, lookup = measure(tool, args.makotoc, dest, case, architecture)
                    functions.append(fn)
                    answers.append(array.from_buffer_copy(batch.translate(lookup)))
                before, after = [r["fit"] for r in pair.values()]
                if (before["input_sources"] != after["input_sources"]
                        or before["validation"]["rows_digest"] != after["validation"]["rows_digest"]):
                    raise ValueError("the builds did not use the same sources and rows")
                timing = timed(f"{case[0]} {mode}", len(batch), functions,
                               (array.from_buffer(batch),), answers, 40)
                timing["baseline_ns_per_item"] = timing.pop("exact_ns_per_item")
                timing["current_ns_per_item"] = timing.pop("learned_ns_per_item")
                records.append(dict(case=case[0], mode=mode, timing=timing, **pair))
    if args.report:
        args.report.write_text(json.dumps(dict(builds=builds, runs=records), indent=2) + "\n")


if __name__ == "__main__":
    main()
