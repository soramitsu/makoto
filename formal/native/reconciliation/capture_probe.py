#!/usr/bin/env python3
"""Observe the measured Rust driver on Darwin ARM64 or recheck a retained report.

Run from a trusted checkout. --run names the original delta-run directory.
--output compiles a new Rust probe and the exact generated kernel.c in a
private temporary directory. Clang must reproduce the measured object.
--report reads data only. Add --independent to regenerate a million rows
and all four prefix ledgers from the original seed. Both modes check
all 13 defect classes on each receipt kind and two no-op assignments.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from . import arm
else:
    import arm

PROBE = Path(__file__).with_suffix(".rs")
CHECKER = "reconciliation/capture_rows"
SOURCES = ("main.rs", "selfcheck.rs", "oracles.rs", "timing.rs", "kernel.c")

# The independent bounded projection and subsequent archive hosts also
# import the measured toolchain identities, widths and stream parameters.
OBJECT = "38613d42f51d0e580991e90767e88dff228555a3baa177b65b7fdab1bf71330b"
CC_FLAGS = ["-std=c11", "-O3", "-fwrapv", "-fno-strict-aliasing", "-fno-builtin"]
RUSTC = "rustc 1.97.1 (8bab26f4f 2026-07-14)"
HOST = "aarch64-apple-darwin"
FLAGS = ["--edition=2021", "--cfg", "inline_port", "--cfg", "thread_cpu",
         "-C", "opt-level=3", "-C", "codegen-units=1", "-C", "lto=fat", "-C", "link-arg=kernel.o"]
NAMES = ("kind", "scheduled", "collected", "waived", "count", "assessed_count", "assessed_fee", "flags")
WIDTHS = (1, 8, 8, 8, 8, 8, 8, 1)
SEED = 0x0123456789ABCDEF
ROWS = 1_000_000
RETAIL_SHA256 = "8b5c0ffa4b9ce53291c07f10d1de4a8802733df2142c984e22e5903e1556fb20"


def _digest(data):
    return hashlib.sha256(data).hexdigest()


def _retail():
    """Expose native column slices and prefix balances to projection.py."""
    observed = arm.run_checker(CHECKER, ["columns"], [])
    size = sum(WIDTHS) * ROWS
    receipt = json.loads(observed[size:])
    retail = receipt["retail"]
    _require(retail["bytes"] == size and retail["rows"] == ROWS, "column lengths")
    columns = []
    pos = 0
    for width in WIDTHS:
        stop = pos + width * ROWS
        columns.append(memoryview(observed)[pos:stop])
        pos = stop
    return columns, retail, [r["sums"] for r in receipt["refusals"][::3]]


def _pinned(name, data):
    arm.run_checker(CHECKER, ["input", name], [data])
    return data


def _encode(value):
    return (json.dumps(value, sort_keys=True, indent=2, allow_nan=False) + "\n").encode("ascii")


def _require(condition, label):
    if not condition:
        raise ValueError("capture probe " + label)


def _sources(run):
    files = {}
    for name in SOURCES:
        path = run / name
        _require(path.is_file() and not path.is_symlink(), "missing or indirect " + name)
        files[name] = _pinned(name, path.read_bytes())
    return files


def build(run):
    """Compile only the trusted observer and exact source bytes checked above."""
    sources = _sources(run)
    probe = _pinned(PROBE.name, PROBE.read_bytes())
    pins = json.loads(arm.run_checker(CHECKER, ["metadata"], []))
    version = subprocess.check_output(["rustc", "-vV"], text=True).splitlines()
    _require(version[0] == pins["rustc"] and "host: " + pins["host"] in version, "different rustc or host")
    with TemporaryDirectory(prefix="capture-observer-") as tmp:
        work = Path(tmp)
        for name, data in sources.items():
            (work / name).write_bytes(data)
        (work / PROBE.name).write_bytes(probe)
        subprocess.run(["clang", *pins["cc_flags"], "-c", "kernel.c", "-o", "kernel.o"], check=True, cwd=work)
        _pinned("kernel.o", (work / "kernel.o").read_bytes())
        subprocess.run(["rustc", *pins["flags"], PROBE.name, "-o", "observe"], check=True, cwd=work)
        with (work / "data").open("wb") as f:
            subprocess.run([work / "observe"], stdout=f, check=True, cwd=work)
        report = json.loads(arm.run_checker(CHECKER, ["trace"], [], trailing=[work / "data"]))
    return check(run, report)


def check(run, report, independent=False):
    """Check retained bytes without invoking Rust or running an archived program."""
    _sources(run)
    _pinned(PROBE.name, PROBE.read_bytes())
    raw = _encode(report)
    arm.run_checker(CHECKER, ["check"], [raw])
    if independent:
        _require(arm.run_checker(CHECKER, ["report"], []) == raw, "retail regeneration")
    return report


def controls(run, report):
    """Run the native report controls and change each source on a private copy."""
    check(run, report)
    rejected = json.loads(arm.run_checker(CHECKER, ["controls"], [_encode(report)]))
    sources = _sources(run)
    with TemporaryDirectory(prefix="capture-edits-") as tmp:
        work = Path(tmp)
        for name, data in sources.items():
            (work / name).write_bytes(data)
        check(work, report)
        for name, data in sources.items():
            (work / name).write_bytes(data + b" ")
            try:
                check(work, report)
            except ValueError as error:
                _require("different " + name in str(error), "wrong rejection " + name)
                rejected.append(name)
            else:
                raise ValueError("accepted " + name)
            (work / name).write_bytes(data)
    return rejected


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--run", type=Path, required=True)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--output", type=Path, help="new report from local Clang and rustc")
    mode.add_argument("--report", type=Path, help="offline data from an earlier build")
    parser.add_argument("--independent", action="store_true", help="regenerate the full retail stream offline")
    parser.add_argument("--controls", action="store_true")
    args = parser.parse_args()
    if args.output:
        if args.output.exists():
            parser.error("choose a fresh output file")
        data = build(args.run)
        with args.output.open("xb") as dest:
            dest.write(_encode(data))
    else:
        raw = args.report.read_bytes()
        data = check(args.run, json.loads(raw), args.independent)
        _require(_encode(data) == raw, "noncanonical report")
    print("Checked", data["edges"]["rows"], "edge cases and", data["retail"]["rows"], "retail rows")
    print("Checked", len(data["defects"]["refusals"]), "defects with retries and",
          len(data["defects"]["noops"]), "unchanged payments")
    if args.controls:
        print("Rejected", len(controls(args.run, data)), "mutations")
