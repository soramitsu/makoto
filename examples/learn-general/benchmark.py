"""Learn four functions and compare their native throughput over complete domains."""
import argparse
import ctypes as c
import json
import platform
import subprocess
import sys
from pathlib import Path
from random import Random
from runpy import run_path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
# Use the same package checks and balanced native timing protocol as examples/learn.
helpers = run_path(str(HERE.parent / "learn" / "benchmark.py"))
learn, timed = helpers["learn"], helpers["timed"]
FUNCTIONS = [("exposure", "band", 0), ("contrast", "distance", 0),
             ("meter", "score", 0), ("calibration", "corrected", 1)]
U8, U16 = c.c_uint8, c.c_uint16


def compile_library(makotoc, package):
    source = subprocess.check_output([makotoc, "emit-c", "--library", "--release", package])
    darwin = sys.platform == "darwin"
    lib = package.parent / ("photometry.dylib" if darwin else "photometry.so")
    subprocess.run(
        ["clang", "-std=c11", "-O3", "-fPIC", "-dynamiclib" if darwin else "-shared",
         "-x", "c", "-", "-o", lib],
        input=source + b"\n" + (HERE / "bench.c").read_bytes(), check=True,
    )
    return c.CDLL(str(lib))


def calibrated(x):
    offset = [10, 11, 10, 9, 9, 10, 11, 10]
    return 2 * x + offset[x // 32]


def measure(dll, trials):
    # Each channel pair appears once before repetition. Random order avoids a
    # single series of predictable branches across the exposure thresholds.
    domain, repeats = 65536, 16
    ranks = list(range(domain))
    Random(71).shuffle(ranks)
    a = bytes(x >> 8 for x in ranks)
    b = bytes(x & 255 for x in ranks)
    expected = {
        "exposure": (U8, [(x >= 32) + (x >= 128) + (x >= 208) for x in a]),
        "contrast": (U8, [abs(x - y) for x, y in zip(a, b)]),
        "meter": (U16, [3 * x + 5 * y + 7 for x, y in zip(a, b)]),
        "calibration": (U16, [calibrated(x) for x in a]),
    }
    count = domain * repeats
    inputs = tuple((U8 * count).from_buffer_copy(data * repeats) for data in (a, b))
    results = []
    for module, teacher, limit in FUNCTIONS:
        dtype, data = expected[module]
        functions = [getattr(dll, f"{prefix}_{module}") for prefix in ("reference", "fitted")]
        for fn in functions:
            fn.argtypes = [c.POINTER(U8), c.POINTER(U8), c.POINTER(dtype), c.c_size_t]
            fn.restype = None
        observed = (dtype * domain)()
        functions[1](*inputs, observed, domain)
        errors = [abs(x - y) for x, y in zip(data, observed)]
        if max(errors) > limit:
            raise ValueError(f"{module} error {max(errors)} exceeds {limit}")
        # Every timed teacher batch must match the independent formula.
        # Every preview batch must match the already validated native output.
        reference = (dtype * domain)(*data)
        answers = [(dtype * count).from_buffer_copy(bytes(values) * repeats)
                   for values in (reference, observed)]
        result = timed(f"{module}::{teacher}", count, functions, inputs, answers, trials)
        result.update(max_error=max(errors), exact_fraction=errors.count(0) / domain)
        print(f"  Exact {result['exact_fraction']:.2%}, maximum error {max(errors)}.")
        results.append(result)
    return results


def reject_affine_distance(kamotsu, out):
    # Restricted to b = 128, distance decreases and then increases, while
    # a clipped, quantized affine fit is monotone in a.
    refusal = subprocess.run(
        [kamotsu, "--package", HERE, "learn", "--item", "contrast::distance",
         "--as", "contrast::preview", "--architecture", "affine", "--max-error", "0",
         "--out", out], text=True, capture_output=True,
    )
    if refusal.returncode != 1 or out.exists() or "K0603" not in refusal.stdout + refusal.stderr:
        raise ValueError(f"expected an affine fit refusal\n{refusal.stdout}{refusal.stderr}")
    print("Control passed. An exact affine fit to absolute difference was refused.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", default="kamotsu")
    parser.add_argument("--makotoc", default="makotoc")
    parser.add_argument("--trials", type=int, default=40, help="even number of measured pairs")
    parser.add_argument("--report", type=Path, help="save fits and raw paired timings as JSON")
    args = parser.parse_args()
    if args.trials < 2 or args.trials % 2:
        parser.error("--trials must be positive and even")
    with TemporaryDirectory() as temp:
        package, fits, times = HERE, [], {}
        for module, teacher, limit in FUNCTIONS:
            out = Path(temp) / module
            target = f"{module}::preview"
            fit, elapsed = learn(args.kamotsu, package, out, f"{module}::{teacher}", target,
                                 "--architecture", "auto", "--max-error", str(limit))
            print(f"Selected {fit['model']['family']} for {target}.")
            fits.append(fit)
            times[target] = elapsed
            package = out

        reject_affine_distance(args.kamotsu, Path(temp) / "impossible")
        subprocess.run([args.kamotsu, "--package", package, "test", "--native"], check=True)
        results = measure(compile_library(args.makotoc, package), args.trials)
        if args.report:
            compiler = subprocess.check_output(["clang", "--version"], text=True).splitlines()[0]
            report = dict(host=platform.platform(), compiler=compiler, learn_command_ns=times,
                          fits=fits, workloads=results)
            args.report.write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
