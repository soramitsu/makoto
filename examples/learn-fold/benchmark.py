"""Fit a tree fold on three levels, then validate and time deeper native trees."""
import argparse
import ctypes as c
import json
from pathlib import Path
import platform
from random import Random
from runpy import run_path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
helpers = run_path(str(HERE.parent / "learn-shapes" / "benchmark.py"))
learn, timed = helpers["learn"], helpers["timed"]
U8, SIZE, PTR = c.c_uint8, c.c_size_t, c.c_void_p
FLAGS = ["-std=c11", "-O3", "-pthread", "-fPIC", "-dynamiclib" if sys.platform == "darwin" else "-shared"]


def compile_library(makotoc, package, two_readings=False):
    # A record with Box fields cannot cross the public C ABI. Attach a
    # private driver to the same checked translation unit as the functions.
    core = json.loads(subprocess.check_output([makotoc, "emit-core", package]))
    ids = {f["name"]["name"]: i for i, f in enumerate(core["fns"])
           if f["name"]["module"] == "tree"}
    node, = [i for i, t in enumerate(core["types"])
             if t.get("Struct", {}).get("name") == {"module": "tree", "name": "Tree"}]
    fields = core["types"][node]["Struct"]["fields"]
    link = {"Option": {"Box": {"Struct": node}}}
    readings = ["supply", "demand"] if two_readings else ["value"]
    layout = [(name, {"Int": "U8"}) for name in readings] + [("left", link), ("right", link)]
    if [(f["name"], f["ty"]) for f in fields] != layout:
        raise ValueError("unexpected tree layout")
    generated = subprocess.check_output([makotoc, "emit-c", "--release", package])
    if generated.count(b"mk_descend:") != (3 if two_readings else 2):
        raise ValueError("expected stack-safe lowering for the teacher and learned fold")
    bridge = (f"\n#define TREE mk_s{node}\n#define TEACHER mk_fn{ids['score']}\n"
              f"#define PREVIEW mk_fn{ids['preview']}\n").encode()
    if two_readings:
        bridge += b"#define TWO_READINGS\n"
    output = package.parent / ("fold.dylib" if sys.platform == "darwin" else "fold.so")
    subprocess.run(["clang", *FLAGS, "-x", "c", "-", "-o", output],
                   input=generated + bridge + (HERE / "bench.c").read_bytes(), check=True)
    dll = c.CDLL(str(output))
    dll.make_trees.argtypes = [c.POINTER(U8), SIZE, SIZE, c.c_int]
    dll.make_trees.restype = PTR
    dll.release_trees.argtypes = [PTR]
    dll.release_trees.restype = None
    dll.small_stack_check.argtypes = [SIZE, SIZE]
    dll.small_stack_check.restype = c.c_int
    for f in [dll.reference, dll.fitted]:
        f.argtypes = [PTR, SIZE, SIZE, c.POINTER(U8), SIZE]
        f.restype = None
    return dll


def measure(dll, width, balanced, trials):
    cases = 64 if width <= 2048 else 4
    rng = Random(width)
    rows = [bytearray(width) for _ in range(cases)]
    # Keep half the totals below 255. Reading only a prefix must be
    # observable, even for chains much deeper than the training set.
    for i, row in enumerate(rows):
        row[-1] = rng.randrange(1, 31)
        if i >= 2:
            for j in rng.sample(range(width - 1), 6):
                row[j] = rng.randrange(1, 31)
        if i >= cases // 2:
            row[0] = 254
    expected = bytes(min(255, sum(row)) for row in rows)
    elements = (U8 * (cases * width)).from_buffer_copy(b"".join(rows))
    trees = dll.make_trees(elements, width, cases, balanced)
    if not trees:
        raise MemoryError("cannot create benchmark trees")
    try:
        repeats = max(1, (1 << 19) // (cases * width))
        count = cases * repeats
        answers = (U8 * count).from_buffer_copy(expected * repeats)
        depth = width.bit_length() if balanced else width
        label = f"{'balanced' if balanced else 'zigzag'} depth {depth}"
        result = timed(label, count, [dll.reference, dll.fitted],
                       (trees, width, cases), [answers, answers], trials)
        return dict(result, depth=depth, nodes_per_tree=width, trees_per_batch=cases, repetitions=repeats)
    finally:
        dll.release_trees(trees)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", default="kamotsu")
    parser.add_argument("--makotoc", default="makotoc")
    parser.add_argument("--trials", type=int, default=40, help="even number of timed pairs")
    parser.add_argument("--report", type=Path, help="save the fit and native timings as JSON")
    args = parser.parse_args()
    if args.trials < 2 or args.trials % 2:
        parser.error("--trials must be positive and even")
    with TemporaryDirectory() as temp:
        out = Path(temp) / "learned"
        fit, elapsed = learn(args.kamotsu, HERE, out, "tree::score", "tree::preview",
                             "--inputs", HERE / "trees.json", "--max-error", "0",
                             "--architecture", "fold", "--selection", "native")
        helpers["check_selection"](fit, "tree::score", "fold", 0)
        score, model = fit["validation"], fit["model"]
        if (fit["selection"] != "native" or model["family"] != "fold"
                or model["training_nodes"] != 108 or model["subtree_max_error"] != 0
                or score["inputs"] != 32 or score["exact"] != score["inputs"]):
            raise ValueError("expected an exact native-selected fold on all 32 trees and 108 nodes")
        subprocess.run([args.kamotsu, "--package", out, "test", "--native"], check=True)
        dll = compile_library(args.makotoc, out)
        probe = dict(depth=262144, stack_bytes=65536, expected=137)
        result = dll.small_stack_check(probe["depth"], probe["stack_bytes"])
        if result:
            raise ValueError(f"small-stack worker failed with status {result}")
        print("Both functions reached the last reading at depth 262144 on a 64 KiB stack.")
        workloads = [measure(dll, width, balanced, args.trials)
                     for width, balanced in [(31, True), (2047, True), (64, False),
                                             (2048, False), (262144, False)]]
    if args.report:
        compiler = subprocess.check_output(["clang", "--version"], text=True).splitlines()[0]
        data = dict(host=platform.platform(), compiler=compiler, flags=FLAGS,
                    learn_command_ns=elapsed, fit=fit, small_stack=probe, workloads=workloads)
        args.report.write_text(json.dumps(data, indent=2) + "\n")


if __name__ == "__main__":
    main()
