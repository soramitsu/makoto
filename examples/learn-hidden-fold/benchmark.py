"""Compare two independent teacher walks with one learned vector fold."""
import argparse
import ctypes as c
import json
from pathlib import Path
import platform
from random import Random
from runpy import run_path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
harness = run_path(str(HERE.parent / "learn-fold" / "benchmark.py"))
U8 = c.c_uint8


def measure(dll, width, balanced, trials):
    rng = Random(width)
    cases = 16 if width >= 262144 else 64
    rows = []
    for i in range(cases):
        have, want = bytearray(width), bytearray(width)
        have[-1] = rng.randrange(1, 80)
        if i % 4:
            for j in rng.sample(range(width - 1), 6):
                have[j] = rng.randrange(1, 32)
                want[j] = rng.randrange(1, 18)
        if i % 4 == 2:
            have[0], want[-1] = 250, 130
        elif i % 4 == 3:
            want[0] = 250
        rows.append((have, want))
    expected = bytes(max(0, min(255, sum(a)) - min(255, sum(b))) for a, b in rows)
    flat = b"".join(a for channel in zip(*rows) for a in channel)
    trees = dll.make_trees((U8 * len(flat)).from_buffer_copy(flat), width, cases, balanced)
    if not trees:
        raise MemoryError("tree allocation failed")
    try:
        repetitions = max(1, (1 << 18) // (cases * width))
        n = cases * repetitions
        answers = (U8 * n).from_buffer_copy(expected * repetitions)
        depth = width.bit_length() if balanced else width
        label = f"{'balanced' if balanced else 'zigzag'} depth {depth}"
        result = harness["timed"](label, n, [dll.reference, dll.fitted],
                                  (trees, width, cases), [answers, answers], trials)
        return dict(result, depth=depth, trees=cases)
    finally:
        dll.release_trees(trees)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", default="kamotsu")
    parser.add_argument("--makotoc", default="makotoc")
    parser.add_argument("--trials", type=int, default=16)
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    if args.trials < 2 or args.trials % 2:
        parser.error("use a positive even trial count")
    with TemporaryDirectory() as temp:
        out = Path(temp) / "learned"
        fit, elapsed = harness["learn"](args.kamotsu, HERE, out, "tree::score", "tree::preview",
                                        "--inputs", HERE / "trees.json", "--max-error", "0",
                                        "--architecture", "fold", "--hidden-width", "auto",
                                        "--selection", "native")
        harness["helpers"]["check_selection"](fit, "tree::score", "fold", 0)
        widths = {t["rank"]: t["hidden_width"] for t in fit["model"]["trials"]}
        measured = {widths[a["ranks"][0]] for a in fit["attempts"] if a["accepted"]}
        if (measured != {2, 3, 4} or fit["model"]["subtree_max_error"] != 0
                or fit["validation"]["exact"] != 40 or fit["proof"]["assumptions"]):
            raise ValueError("unexpected tree fit or unverified width")
        subprocess.run([args.kamotsu, "--package", out, "test", "--native"], check=True)
        dll = harness["compile_library"](args.makotoc, out, two_readings=True)
        if dll.small_stack_check(262144, 65536):
            raise ValueError("64 KiB stack probe failed")
        workloads = [measure(dll, n, balanced, args.trials)
                     for n, balanced in [(31, True), (2047, True), (64, False),
                                         (2048, False), (262144, False)]]
    if args.report:
        data = dict(host=platform.platform(), learn_command_ns=elapsed, fit=fit,
                    small_stack=dict(depth=262144, stack_bytes=65536, expected=137),
                    workloads=workloads)
        args.report.write_text(json.dumps(data, indent=2) + "\n")


if __name__ == "__main__":
    main()
