"""Prove and measure two reserve sizes, including both failure paths."""
import argparse
import ctypes as c
import json
import subprocess
from pathlib import Path
from runpy import run_path
from tempfile import TemporaryDirectory
from time import perf_counter_ns

HERE = Path(__file__).resolve().parent
shared = run_path(str(HERE.parent / "learn-sequence-graph" / "sequence.py"))
FLAGS = run_path(str(HERE.parent / "learn-length-graph" / "benchmark.py"))["FLAGS"]
U8 = c.c_uint8


def compare(args, out):
    start = perf_counter_ns()
    subprocess.run([args.kamotsu, "--package", HERE, "learn", "--compare",
                    "--item", "retry::bulk", "--as", "retry::small",
                    "--prove-equivalent", HERE / "domain.json", "--out", out], check=True)
    elapsed = perf_counter_ns() - start
    info = json.loads((out / "learn.json").read_text())
    expected = dict(method="exhaustive-allocations-v1", allocation="all", status="proved",
                    inputs=88, paths=264, max_queries=2, allocation_errors=88,
                    multiple_failure_paths=88, output_rows=176, coordinates=176,
                    domain=json.loads((HERE / "domain.json").read_text()))
    if (info["selection"] != "comparison" or info["proof"]["assumptions"]
            or info["input_sources"] != info["output_sources"]
            or any(info["equivalence"][k] != v for k, v in expected.items())):
        raise ValueError("incomplete allocation proof")
    start = perf_counter_ns()
    subprocess.run([args.kamotsu, "--package", out, "learn", "--check-equivalence"], check=True)
    replay = perf_counter_ns() - start
    subprocess.run([args.kamotsu, "--package", out, "test", "--native"], check=True)
    return dict(comparison=info, compare_command_ns=elapsed, equivalence_replay_ns=replay)


def checked(status, fn, args):
    if status:
        raise ValueError(f"{fn.__name__} wrong result or allocation trace with {args[1]} failures")


def functions(makotoc, package):
    core = json.loads(subprocess.check_output([makotoc, "emit-core", package]))
    ids = {f["name"]["name"]: i for i, f in enumerate(core["fns"])
           if f["name"]["module"] == "retry"}
    result = core["fns"][ids["bulk"]]["ret"]["Enum"]
    unit = subprocess.check_output([makotoc, "emit-c", "--release", package])
    library = package.parent / "retry.so"
    subprocess.run(["clang", *FLAGS, f"-DBULK=mk_fn{ids['bulk']}",
                    f"-DSMALL=mk_fn{ids['small']}", f"-DRESULT=mk_e{result}",
                    "-x", "c", "-", "-o", library],
                   input=(HERE / "failure.h").read_bytes() + unit + b"\n"
                   + (HERE / "bench.c").read_bytes(), check=True)
    lib = c.CDLL(str(library))
    pair = [lib.reference, lib.candidate]
    for fn in pair:
        fn.argtypes = [c.POINTER(U8), c.c_uint, c.POINTER(U8), c.c_size_t]
        fn.restype = c.c_int
        fn.errcheck = checked
    return pair


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", default="kamotsu")
    parser.add_argument("--makotoc", default="makotoc")
    parser.add_argument("--report", type=Path)
    parser.add_argument("--trials", type=int, default=16)
    args = parser.parse_args()
    if args.trials < 2 or args.trials % 2:
        parser.error("choose a positive even number of pairs")
    workloads = []
    with TemporaryDirectory() as tmp:
        out = Path(tmp) / "checked"
        report = compare(args, out)
        pair = functions(args.makotoc, out)
        data = (U8 * 256)(*range(256))
        count = 256 * 256
        for failures, name in enumerate(["first success", "retry success", "both fail"]):
            expected = bytes(count) if failures == 2 else bytes(data) * 256
            answers = (U8 * count).from_buffer_copy(expected)
            result = shared["helpers"]["timed"](name, count, pair, (data, failures),
                                                 [answers, answers], args.trials)
            workloads.append(dict(result, failed_prefix=failures))
    shared["save"](args, FLAGS, report, workloads, byte_values_per_schedule=256)


if __name__ == "__main__":
    main()
