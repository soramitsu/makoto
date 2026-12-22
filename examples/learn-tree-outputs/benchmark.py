"""Learn root and per-node tree outputs and time the emitted native functions."""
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
harness = run_path(str(HERE.parent / "learn-fold" / "benchmark.py"))
FLAGS = harness["FLAGS"]
TREES = HERE.parent / "learn-hidden-fold" / "trees.json"
U8, SIZE, PTR = c.c_uint8, c.c_size_t, c.c_void_p
STACK = 64 * 1024
# Number of nodes, balanced shape, distinct trees in the batch.
SHAPES = [(31, True, 32), (2047, True, 12), (64, False, 32),
          (2048, False, 12), (262144, False, 2)]


def check_length(status, fn, _args):
    if status:
        raise ValueError(f"{fn.__name__} returned an invalid vector length or allocation")


def compile_library(makotoc, package, item, target):
    core = json.loads(subprocess.check_output([makotoc, "emit-core", package]))
    ids = {f["name"]["name"]: i for i, f in enumerate(core["fns"])
           if f["name"]["module"] == "tree"}
    node, = [i for i, t in enumerate(core["types"])
             if t.get("Struct", {}).get("name") == {"module": "tree", "name": "Tree"}]
    fields = core["types"][node]["Struct"]["fields"]
    link = {"Option": {"Box": {"Struct": node}}}
    byte = {"Int": "U8"}
    pair = {"Array": [byte, 2]}
    layout = [("supply", byte), ("demand", byte), ("left", link), ("right", link)]
    if [(f["name"], f["ty"]) for f in fields] != layout:
        raise ValueError("unexpected tree layout")
    mode, result = {"root": ("ROOT_PAIR", pair), "each": ("NODE_BYTES", {"Vec": byte}),
                    "both": ("NODE_PAIRS", {"Vec": pair})}[target]
    if any(core["fns"][ids[name]]["ret"] != result for name in [item, target]):
        raise ValueError(f"unexpected {target} result type")

    # Keep the private recursive record and vector carriers in the same
    # translation unit. Each library needs a unique name for ctypes.
    generated = subprocess.check_output([makotoc, "emit-c", "--release", package])
    bridge = (f"\n#define TREE mk_s{node}\n#define TEACHER mk_fn{ids[item]}\n"
              f"#define PREVIEW mk_fn{ids[target]}\n#define {mode}\n").encode()
    output = package.parent / (target + (".dylib" if sys.platform == "darwin" else ".so"))
    subprocess.run(["clang", *FLAGS, "-x", "c", "-", "-o", output],
                   input=generated + bridge + (HERE / "bench.c").read_bytes(), check=True)
    dll = c.CDLL(str(output))
    dll.make_trees.argtypes = [c.POINTER(U8), SIZE, SIZE, c.c_int]
    dll.make_trees.restype = PTR
    dll.release_trees.argtypes = [PTR]
    dll.release_trees.restype = None
    for fn in [dll.reference, dll.fitted, dll.small_stack_check]:
        fn.argtypes = [PTR, SIZE, SIZE, c.POINTER(U8), SIZE]
        fn.restype = c.c_int
    for fn in [dll.reference, dll.fitted]:
        fn.errcheck = check_length
    return dll


def postorder(n, balanced):
    if not balanced:
        return range(n - 1, -1, -1)
    # Reverse a root-right-left walk over the heap-indexed tree.
    pending, order = [0], []
    while pending:
        i = pending.pop()
        order.append(i)
        for j in (2*i + 1, 2*i + 2):
            if j < n:
                pending.append(j)
    return order[::-1]


def oracle(target, supply, demand, balanced, order):
    if target == "root":
        return bytes([min(255, sum(supply)), min(255, sum(demand))])
    # Accumulate each finished child's totals into its parent. Zero-based
    # heap indices describe the balanced input. In a chain the parent is i-1.
    have, want = supply.copy(), demand.copy()
    output = bytearray()
    for i in order:
        if target == "each":
            output.append(max(0, have[i] - want[i]))
        else:
            output.extend((have[i], want[i]))
        if i:
            parent = (i - 1) // 2 if balanced else i - 1
            have[parent] = min(255, have[parent] + have[i])
            want[parent] = min(255, want[parent] + want[i])
    return output


def measure(dll, target, trials, width, balanced, cases):
    rng = Random(width)
    order = postorder(width, balanced)
    values, expected = bytearray(), bytearray()
    for k in range(cases):
        supply, demand = bytearray(width), bytearray(width)
        # The first tree has a single reading at the deepest leaf. Other
        # cases vary sibling order and where each channel saturates.
        supply[-1], demand[-1] = 177, 40
        if k:
            for j in rng.sample(range(width - 1), min(24, width - 1)):
                supply[j], demand[j] = rng.randrange(15), rng.randrange(18)
            if k % 3 == 1:
                supply[width // 2], demand[0] = 250, 225
            elif k % 3 == 2:
                demand[width // 3] = 250
        values.extend(supply)
        values.extend(demand)
        expected.extend(oracle(target, supply, demand, balanced, order))

    trees = dll.make_trees((U8 * len(values)).from_buffer(values), width, cases, balanced)
    if not trees:
        raise MemoryError("could not allocate tree arena")
    depth = width.bit_length() if balanced else width
    label = f"{target}, {'balanced' if balanced else 'zigzag'} depth {depth}"
    try:
        repeats = max(1, (1 << 16) // (width * cases))
        answers = (U8 * (len(expected) * repeats)).from_buffer_copy(expected * repeats)
        status = dll.small_stack_check(trees, width, cases, answers, STACK)
        if status:
            raise ValueError(f"{label} failed the 64 KiB stack check with status {status}")
        result = harness["timed"](label, cases * repeats, [dll.reference, dll.fitted],
                                  (trees, width, cases), [answers, answers], trials)
        return dict(result, depth=depth, nodes_per_tree=width, trees=cases, repetitions=repeats,
                    output_bytes_per_tree=len(expected) // cases, checked_stack_bytes=STACK)
    finally:
        dll.release_trees(trees)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", default="kamotsu")
    parser.add_argument("--makotoc", default="makotoc")
    parser.add_argument("--trials", type=int, default=16, help="even number of timing pairs")
    parser.add_argument("--report", type=Path, help="write fits and native timings to JSON")
    args = parser.parse_args()
    if args.trials < 2 or args.trials % 2:
        parser.error("choose a positive even number of pairs")
    fits, workloads, times = [], [], {}
    with TemporaryDirectory() as temp:
        for item, target in [("totals", "root"), ("scores", "each"), ("labels", "both")]:
            out = Path(temp) / target
            fit, times[target] = harness["learn"](
                args.kamotsu, HERE, out, "tree::" + item, "tree::" + target,
                "--inputs", TREES, "--max-error", "0", "--architecture", "fold",
                "--hidden-width", "auto", "--selection", "native")
            harness["helpers"]["check_selection"](fit, "tree::" + item, "fold", 0)
            model, check = fit["model"], fit["validation"]
            if (model["output_scope"] != ("root" if target == "root" else "nodes")
                    or model["output_channels"] != (1 if target == "each" else 2)
                    or model["subtree_max_error"] != 0 or model["training_nodes"] != 146
                    or check["inputs"] != 40 or check["exact"] != 40
                    or check["coordinates"] != {"root": 80, "each": 146, "both": 292}[target]
                    or check["exact_coordinates"] != check["coordinates"]
                    or fit["proof"]["assumptions"]):
                raise ValueError(f"unexpected tree fit for {target}")
            subprocess.run([args.kamotsu, "--package", out, "test", "--native"], check=True)
            dll = compile_library(args.makotoc, out, item, target)
            fits.append(fit)
            workloads.extend(measure(dll, target, args.trials, *case) for case in SHAPES)
    if args.report:
        compiler = subprocess.check_output(["clang", "--version"], text=True).splitlines()[0]
        data = dict(host=platform.platform(), compiler=compiler, flags=FLAGS, fits=fits,
                    learn_command_ns=times, workloads=workloads,
                    small_stack=dict(depth=262144, stack_bytes=STACK))
        args.report.write_text(json.dumps(data, indent=2) + "\n")


if __name__ == "__main__":
    main()
