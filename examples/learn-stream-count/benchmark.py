"""Measure a learned duration and verify every generated tick on long chains."""
import argparse
import ctypes as c
import json
import subprocess
import sys
from pathlib import Path
from runpy import run_path
from tempfile import TemporaryDirectory
from time import perf_counter_ns

HERE = Path(__file__).resolve().parent
seq = run_path(str(HERE.parent / "learn-sequence-graph" / "sequence.py"))
trees = run_path(str(HERE.parent / "learn-tree-outputs" / "benchmark.py"))
FLAGS, STACK = trees["FLAGS"], trees["STACK"]
U8, SIZE, PTR = c.c_uint8, c.c_size_t, c.c_void_p


def compile_library(makotoc, package):
    core = json.loads(subprocess.check_output([makotoc, "emit-core", package]))
    ids = {f["name"]["name"]: i for i, f in enumerate(core["fns"]) if f["name"]["module"] == "tree"}
    node, = [i for i, t in enumerate(core["types"])
             if t.get("Struct", {}).get("name") == {"module": "tree", "name": "Tree"}]
    fields = core["types"][node]["Struct"]["fields"]
    shape = [("weight", {"Int": "U8"}), ("next", {"Option": {"Box": {"Struct": node}}})]
    if [(f["name"], f["ty"]) for f in fields] != shape:
        raise ValueError("unexpected input layout")
    if any(core["fns"][ids[k]]["ret"] != {"Vec": {"Int": "U8"}} for k in ("exact", "preview")):
        raise ValueError("unexpected result layout")
    unit = subprocess.check_output([makotoc, "emit-c", "--release", package])
    if unit.count(b"mk_descend:") != 2:
        raise ValueError("expected exactly two explicit stacks for the teacher and raw count")
    macros = (f"\n#define TREE mk_s{node}\n#define TEACHER mk_fn{ids['exact']}\n"
              f"#define PREVIEW mk_fn{ids['preview']}\n").encode()
    output = package.parent / ("ticks.dylib" if sys.platform == "darwin" else "ticks.so")
    subprocess.run(["clang", *FLAGS, "-x", "c", "-", "-o", output],
                   input=unit + macros + (HERE / "bench.c").read_bytes(), check=True)
    dll = c.CDLL(str(output))
    dll.make_chain.argtypes = [c.POINTER(U8), SIZE]
    dll.make_chain.restype = PTR
    dll.release_chain.argtypes = [PTR]
    dll.release_chain.restype = None
    for fn in [dll.reference, dll.fitted, dll.small_stack]:
        fn.argtypes = [PTR, SIZE, c.POINTER(U8), SIZE]
        fn.restype = c.c_int
        fn.errcheck = trees["check_length"]
    return dll


def measure(dll, weights, trials):
    n = len(weights)
    rows = 2 * sum(weights) + 1
    calls = max(1, 131072 // (rows + n))
    one = (bytes(range(256)) * ((rows + 255) // 256))[:rows]
    expected = (U8 * (rows * calls)).from_buffer_copy(one * calls)
    tree = dll.make_chain((U8 * n).from_buffer_copy(weights), n)
    if not tree:
        raise MemoryError("could not allocate chain")
    try:
        dll.small_stack(tree, rows, expected, STACK)
        label = f"depth {n}, {rows} rows"
        timing = seq["helpers"]["timed"](label, calls, [dll.reference, dll.fitted],
                                         (tree, rows), [expected, expected], trials)
        return dict(timing, depth=n, output_rows=rows, checked_stack_bytes=STACK)
    finally:
        dll.release_chain(tree)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", default="kamotsu")
    parser.add_argument("--makotoc", default="makotoc")
    parser.add_argument("--trials", type=int, default=16)
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    if args.trials < 2 or args.trials % 2:
        parser.error("choose a positive even number of timing pairs")
    with TemporaryDirectory() as tmp:
        out = Path(tmp) / "fitted"
        fit, elapsed = seq["helpers"]["learn"](
            args.kamotsu, HERE, out, "tree::exact", "tree::preview",
            "--architecture", "fold", "--hidden-width", "1", "--inputs", HERE / "inputs.json",
            "--output-length", "sequence", "--max-error", "0", "--selection", "native",
            "--prove-equivalent", HERE / "domain.json")
        seq["helpers"]["check_selection"](fit, "tree::exact", "fold", 0)
        model, validation, proof = fit["model"], fit["validation"], fit["equivalence"]
        if (model["output_length"] != "stream" or validation["exact"] != 6
                or model["count"] != dict(source="feature-sum", feature=0, scale=2, bias=1)
                or validation["exact_coordinates"] != 2168 or proof["inputs"] != 14
                or proof["output_rows"] != 4434 or proof["method"] != "exhaustive-interpreter-v1"
                or fit["proof"]["assumptions"]):
            raise ValueError("unexpected duration fit or finite proof")
        start = perf_counter_ns()
        subprocess.run([args.kamotsu, "--package", out, "learn", "--check-equivalence"], check=True)
        replay = perf_counter_ns() - start
        subprocess.run([args.kamotsu, "--package", out, "test", "--native"], check=True)
        dll = compile_library(args.makotoc, out)
        cases = [bytes([0]), bytes([127]), bytes([128]), bytes(range(256)),
                 bytes(8191) + bytes([255]), bytes([1]) * 262144]
        workloads = [measure(dll, weights, args.trials) for weights in cases]
        seq["save"](args, FLAGS, dict(fit=fit, learn_command_ns=elapsed,
                                    equivalence_replay_ns=replay), workloads)


if __name__ == "__main__":
    main()
