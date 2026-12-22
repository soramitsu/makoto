"""Measure label budgets and verify accepted photometry fits over their full domains."""

import argparse
import ctypes as c
import json
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory
from time import perf_counter_ns

from benchmark import FUNCTIONS, HERE, U8, U16, calibrated, compile_library


def verify(makotoc, path, module, tolerance):
    # Use a separate shared object for each generated package. Both functions
    # are compared to independent formulas, including on unmeasured inputs.
    count = 65536 if module in ("contrast", "meter") else 256
    a = (U8 * count)(*(i % 256 for i in range(count)))
    b = (U8 * count)(*(i // 256 for i in range(count)))
    dtype, formula = {
        "exposure": (U8, lambda x, _: (x >= 32) + (x >= 128) + (x >= 208)),
        "contrast": (U8, lambda x, y: abs(x - y)),
        "meter": (U16, lambda x, y: 3 * x + 5 * y + 7),
        "calibration": (U16, lambda x, _: calibrated(x)),
    }[module]
    library = compile_library(makotoc, path)
    expected = [formula(x, y) for x, y in zip(a, b)]
    for prefix, limit in [("reference", 0), ("fitted", tolerance)]:
        function = getattr(library, f"{prefix}_{module}")
        function.argtypes = [c.POINTER(U8), c.POINTER(U8), c.POINTER(dtype), c.c_size_t]
        function.restype = None
        result = (dtype * count)()
        function(a, b, result, count)
        errors = [abs(x - y) for x, y in zip(result, expected)]
        if max(errors) > limit:
            raise ValueError(f"{module} {prefix} error {max(errors)} exceeds {limit}")
    return {"inputs": count, "exact": errors.count(0), "max_error": max(errors)}


def compare(tools, directory, task, mode):
    module, function, tolerance = task
    directory.mkdir()
    dest = directory / "fit"
    flags = {"fixed": ["--samples", "32"], "adaptive": ["--probes", "32"], "all": []}
    cmd = [
        tools.kamotsu,
        "--package",
        HERE,
        "learn",
        "--item",
        f"{module}::{function}",
        "--as",
        f"{module}::preview",
        "--max-error",
        str(tolerance),
        "--architecture",
        "auto",
        "--selection",
        "static",
        "--out",
        dest,
        *flags[mode],
    ]
    start = perf_counter_ns()
    run = subprocess.run(cmd, check=False, capture_output=True, text=True)
    record = {"module": module, "mode": mode, "learn_ns": perf_counter_ns() - start}
    if run.returncode:
        if run.returncode != 1 or dest.exists():
            raise RuntimeError(run.stdout + run.stderr)
        return dict(record, rejected=(run.stdout + run.stderr).strip())
    fit = json.loads((dest / "learn.json").read_text())
    result = verify(tools.makotoc, dest, module, tolerance)
    validation = fit["validation"]
    n = result["inputs"] if mode == "all" else 32
    if (
        validation["inputs"] != n
        or validation["exhaustive"] != (mode == "all")
        or fit["proof"]["assumptions"] != 0
    ):
        raise ValueError(f"unexpected report for {module} {mode}")
    return dict(
        record,
        model=fit["model"]["family"],
        proof=fit["proof"],
        validation=validation,
        full_domain=result,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", default="kamotsu")
    parser.add_argument("--makotoc", default="makotoc")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    records = []
    with TemporaryDirectory() as temp:
        for task in FUNCTIONS:
            for mode in ["fixed", "adaptive", "all"]:
                record = compare(args, Path(temp) / f"{task[0]}-{mode}", task, mode)
                records.append(record)
                print(
                    task[0],
                    mode,
                    record.get("model", "rejected"),
                    record.get("full_domain", ""),
                    flush=True,
                )
    if args.report:
        args.report.write_text(json.dumps(records, indent=2) + "\n")
    for record in records:
        if "rejected" in record and (
            record["mode"] != "fixed"
            or record["module"] != "exposure"
            or "K0201" not in record["rejected"]
        ):
            raise RuntimeError(record["rejected"])


if __name__ == "__main__":
    main()
