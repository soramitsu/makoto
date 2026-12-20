"""Learn a tree expansion, replay its finite proof and time native postorder results."""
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
from time import perf_counter_ns

HERE = Path(__file__).resolve().parent
trees = run_path(str(HERE.parent / "learn-tree-outputs" / "benchmark.py"))
harness, FLAGS, STACK = trees["harness"], trees["FLAGS"], trees["STACK"]
U8, SIZE, PTR = c.c_uint8, c.c_size_t, c.c_void_p
# Number of nodes, balanced shape, distinct trees per batch.
SHAPES = [(31, True, 32), (2047, True, 12), (64, False, 32),
          (2048, False, 12), (262144, False, 4)]


def compile_library(makotoc, package):
    core = json.loads(subprocess.check_output([makotoc, "emit-core", package]))
    ids = {f["name"]["name"]: i for i, f in enumerate(core["fns"])
           if f["name"]["module"] == "tree"}
    node, = [i for i, t in enumerate(core["types"])
             if t.get("Struct", {}).get("name") == {"module": "tree", "name": "Tree"}]
    fields = core["types"][node]["Struct"]["fields"]
    link = {"Option": {"Box": {"Struct": node}}}
    byte = {"Int": "U8"}
    layout = [("supply", byte), ("demand", byte), ("left", link), ("right", link)]
    if [(f["name"], f["ty"]) for f in fields] != layout:
        raise ValueError("unexpected tree layout")
    result = {"Vec": {"Array": [byte, 2]}}
    if any(core["fns"][ids[name]]["ret"] != result for name in ["labels", "both"]):
        raise ValueError("unexpected result type")

    unit = subprocess.check_output([makotoc, "emit-c", "--release", package])
    if unit.count(b"mk_descend:") != 2:
        raise ValueError("expected stack-safe lowering of teacher and learned fold")
    bridge = (f"\n#define TREE mk_s{node}\n#define TEACHER mk_fn{ids['labels']}\n"
              f"#define PREVIEW mk_fn{ids['both']}\n").encode()
    output = package.parent / ("tree.dylib" if sys.platform == "darwin" else "tree.so")
    subprocess.run(["clang", *FLAGS, "-x", "c", "-", "-o", output],
                   input=unit + bridge + (HERE / "bench.c").read_bytes(), check=True)
    dll = c.CDLL(str(output))
    dll.make_trees.argtypes = [c.POINTER(U8), SIZE, SIZE, c.c_int]
    dll.make_trees.restype = PTR
    dll.release_trees.argtypes = [PTR]
    dll.release_trees.restype = None
    for fn in [dll.reference, dll.fitted, dll.small_stack_check]:
        fn.argtypes = [PTR, SIZE, SIZE, c.POINTER(SIZE), c.POINTER(U8), SIZE]
        fn.restype = c.c_int
    for fn in [dll.reference, dll.fitted]:
        fn.errcheck = trees["check_length"]
    return dll


def oracle(supply, demand, balanced, order):
    # Add each finished child's totals to its parent, even if the child
    # contributed no output. Only the original supply decides emission.
    have, want = supply.copy(), demand.copy()
    output = bytearray()
    for i in order:
        if supply[i] >= 5:
            output.extend((have[i], want[i], have[i], want[i]))
        if i:
            parent = (i - 1) // 2 if balanced else i - 1
            have[parent] = min(255, have[parent] + have[i])
            want[parent] = min(255, want[parent] + want[i])
    return output


def measure(dll, trials, width, balanced, cases):
    rng = Random(width)
    order = trees["postorder"](width, balanced)
    values, expected, lengths = bytearray(), bytearray(), []
    for k in range(cases):
        supply, demand = bytearray(width), bytearray(width)
        if k % 4 == 0:
            supply[0] = 4  # no qualifying nodes
        elif k % 4 == 1:
            # The only contributing leaf is at the deepest level. Its
            # supply is below the threshold, but the root must include it.
            supply[0], supply[-1], demand[-1] = 5, 4, 181
        elif k % 4 == 2:
            supply[:] = bytes([5]) * width  # emit twice for every node
            demand[-1] = 193
        else:
            for j in rng.sample(range(width), min(128, width)):
                supply[j], demand[j] = rng.randrange(12), rng.randrange(20)
            supply[0], demand[-1] = 240, 222
        values.extend(supply)
        values.extend(demand)
        answer = oracle(supply, demand, balanced, order)
        expected.extend(answer)
        lengths.append(len(answer) // 2)

    forest = dll.make_trees((U8 * len(values)).from_buffer(values), width, cases, balanced)
    if not forest:
        raise MemoryError("could not allocate tree arena")
    depth = width.bit_length() if balanced else width
    label = f"{'balanced' if balanced else 'zigzag'} depth {depth}"
    try:
        repeats = max(1, (1 << 16) // (width * cases))
        answers = (U8 * (len(expected) * repeats)).from_buffer_copy(expected * repeats)
        inputs = (forest, width, cases, (SIZE * cases)(*lengths))
        status = dll.small_stack_check(*inputs, answers, STACK)
        if status:
            raise ValueError(f"{label} failed the 64 KiB stack check with status {status}")
        result = harness["timed"](label, cases * repeats, [dll.reference, dll.fitted],
                                  inputs, [answers, answers], trials)
        return dict(result, depth=depth, nodes_per_tree=width, trees=cases,
                    output_rows=sum(lengths), max_output_rows=max(lengths),
                    empty_outputs=lengths.count(0), checked_stack_bytes=STACK)
    finally:
        dll.release_trees(forest)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", default="kamotsu")
    parser.add_argument("--makotoc", default="makotoc")
    parser.add_argument("--trials", type=int, default=16, help="even number of timing pairs")
    parser.add_argument("--all-inputs", action="store_true",
                        help="require full executable Core identity instead of a finite domain")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    if args.trials < 2 or args.trials % 2:
        parser.error("choose a positive even number of pairs")
    with TemporaryDirectory() as tmp:
        out = Path(tmp) / "fitted"
        fit, elapsed = harness["learn"](
            args.kamotsu, HERE, out, "tree::labels", "tree::both", "--architecture", "fold",
            "--hidden-width", "2", "--inputs", HERE / "inputs.json",
            "--output-length", "learned", "--max-error", "0", "--selection", "native",
            "--prove-equivalent", "all" if args.all_inputs else HERE / "domain.json")
        harness["helpers"]["check_selection"](fit, "tree::labels", "fold", 0)
        model, check, proof = fit["model"], fit["validation"], fit["equivalence"]
        if (model["output_length"] != "learned" or model["output_channels"] != 2
                or model["emission"] != dict(feature=0, threshold=5, below=0, above=2)
                or check["exact"] != 16 or check["exact_coordinates"] != 96
                or check["exact_lengths"] != 16 or proof["status"] != "proved"
                or fit["proof"]["assumptions"]):
            raise ValueError("unexpected tree emissions, fit or proof")
        if args.all_inputs:
            if (proof["domain"] != "all" or proof["method"] != "core-identity-v1"
                    or proof["teacher_digest"] != proof["candidate_digest"]
                    or proof["canonical_bytes"] <= 0):
                raise ValueError("missing all-input proof")
        elif (proof["method"] != "exhaustive-interpreter-v1" or proof["inputs"] != 356
              or proof["output_rows"] != 1028 or proof["coordinates"] != 2056
              or proof["domain"] != json.loads((HERE / "domain.json").read_text())):
            raise ValueError("unexpected finite domain proof")
        start = perf_counter_ns()
        subprocess.run([args.kamotsu, "--package", out, "learn", "--check-equivalence"], check=True)
        replay = perf_counter_ns() - start
        subprocess.run([args.kamotsu, "--package", out, "test", "--native"], check=True)
        dll = compile_library(args.makotoc, out)
        workloads = [measure(dll, args.trials, *shape) for shape in SHAPES]
    if args.report:
        compiler = subprocess.check_output(["clang", "--version"], text=True).splitlines()[0]
        data = dict(host=platform.platform(), compiler=compiler, flags=FLAGS, fit=fit,
                    learn_command_ns=elapsed, equivalence_replay_ns=replay, workloads=workloads,
                    small_stack=dict(depth=262144, stack_bytes=STACK))
        args.report.write_text(json.dumps(data, indent=2) + "\n")


if __name__ == "__main__":
    main()
