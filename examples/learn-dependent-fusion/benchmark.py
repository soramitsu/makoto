"""Check same-index producer/consumer fusion and time the two checked programs."""
import argparse
import json
import shutil
import subprocess
from pathlib import Path
from random import Random
from runpy import run_path
from tempfile import TemporaryDirectory
from time import perf_counter_ns

HERE = Path(__file__).resolve().parent
nested = run_path(str(HERE.parent / "learn-nested-fusion" / "benchmark.py"))
shared, U8, Row, case = (nested[k] for k in ["shared", "U8", "Row", "case"])


def variant(root, flat, failures):
    if not (flat or failures):
        return HERE
    root.mkdir()
    shutil.copy(HERE / "Kamotsu.toml", root)
    shutil.copytree(HERE / "src", root / "src")
    path = root / "src" / "pairs.mkt"
    code = path.read_text()
    if flat:
        # Keep both slice parameters but use just the first offset.
        for name in ["split", "joined"]:
            start = code.index("    let mut k:", code.index("pub fn " + name))
            inner = code.index("        let mut i:", start)
            end = code.index("        k = k + 1;", inner)
            suffix = code.index("    let mut out:", end)
            loop = "".join(line[4:] for line in code[inner:end].splitlines(keepends=True))
            code = (code[:start] + "    let v = if y.len() == 0 { 0u8 } else { y[0] };\n"
                    + loop + code[suffix:])
        spec = root / "src" / "pairs.spec.mkt"
        spec.write_text(spec.read_text().replace("([0, 255], [1, 4, 9]) admits [249, 6]",
                                                "([0, 255], [1, 4, 9]) admits [89, 166]"))
    if failures:
        push = "    vec_push(&mut out, acc);"
        if code.count(push) != 2:
            raise ValueError("expected a first push in both functions")
        code = code.replace(push, """    let extra = vec_try_reserve(&mut out, 1);
    if !extra {
        return vec_new();
    }
""" + push, 1)
    path.write_text(code)
    return root


def compare(args, root):
    source = variant(root / "variant", args.flat, args.failures)
    out = root / "checked"
    start = perf_counter_ns()
    subprocess.run([args.kamotsu, "--package", source, "learn", "--compare",
                    "--item", "pairs::split", "--as", "pairs::joined",
                    "--prove-equivalent", "all", "--out", out], check=True)
    elapsed = perf_counter_ns() - start
    info = json.loads((out / "learn.json").read_text())
    proof = info["equivalence"]
    expected = dict(function=0, first_loop=0, loops=2, accumulators=1, dependencies=1,
                    bounds_checks=3, array_limit=4096)
    if not args.flat:
        expected["depth"] = 2
    if (info["selection"] != "comparison" or info["proof"]["assumptions"]
            or info["input_sources"] != info["output_sources"]
            or proof["status"] != "proved" or proof["method"] != "core-dependent-fusion-v1"
            or proof["domain"] != "all" or proof["teacher_digest"] == proof["candidate_digest"]
            or proof["candidate_fusions"] or proof["teacher_fusions"] != [expected]):
        raise ValueError(f"wrong producer/consumer proof {proof}")
    if args.failures and (proof["allocation"] != "all" or proof["teacher_elided_reservations"] != 2
                          or proof["candidate_elided_reservations"] != 1):
        raise ValueError("expected proof across redundant reservations")
    start = perf_counter_ns()
    subprocess.run([args.kamotsu, "--package", out, "learn", "--check-equivalence"], check=True)
    replay = perf_counter_ns() - start
    subprocess.run([args.kamotsu, "--package", out, "test", "--native"], check=True)
    return out, dict(comparison=info, compare_command_ns=elapsed, equivalence_replay_ns=replay)


def oracle(x, y, flat):
    # Direct sum over the rectangle with no temporary buffer.
    offsets = (y[:1] or [0]) if flat else y
    result = sum(((a + b) & 255) ^ 173 for b in offsets for a in x) & 255
    return bytes([result, 255 - result])


def check_pairs(pairs):
    for a in range(256):
        data = (Row * 256)(*(case([a], [b]) for b in range(256)))
        labels = b"".join(oracle([a], [b], False) for b in range(256))
        for failed, pair in enumerate(pairs):
            for fn in pair:
                result = (U8 * (0 if failed else len(labels)))()
                fn(data, 256, result, 256)
                if bytes(result) != (b"" if failed else labels):
                    raise ValueError(f"bad result on {a} from {fn.__name__}")
    return 256 * 256


def workload(args, pair, failed, n, m):
    rng = Random(593 * n + m)
    rows = [(rng.randbytes(n), rng.randbytes(m)) for _ in range(8)]
    data = (Row * len(rows))(*(case(x, y) for x, y in rows))
    visits = n * (1 if args.flat else m)
    repeats = max(1, (1 << 19) // (len(rows) * max(32, visits)))
    expected = b"" if failed else b"".join(oracle(x, y, args.flat) for x, y in rows) * repeats
    labels = (U8 * len(expected)).from_buffer_copy(expected)
    name = f"{n} bytes, {m} offsets, " + ("failed allocation" if failed else "success")
    result = shared["helpers"]["timed"](name, len(rows) * repeats, pair, (data, len(rows)),
                                        [labels, labels], args.trials)
    return dict(result, left_length=n, right_length=m, failed_allocation=bool(failed))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", default="kamotsu")
    parser.add_argument("--makotoc", default="makotoc")
    parser.add_argument("--report", type=Path)
    parser.add_argument("--trials", type=int, default=16)
    parser.add_argument("--flat", action="store_true", help="run the producer and consumer once")
    parser.add_argument("--failures", action="store_true", help="inject native allocation failures")
    args = parser.parse_args()
    if args.trials < 2 or args.trials % 2:
        parser.error("use a positive even number of timing pairs")
    shapes = ([(0, 3), (1, 0), (1, 1), (5, 1), (31, 7), (128, 1), (511, 1), (4096, 1)]
              if args.flat else [(0, 3), (17, 0), (1, 1), (7, 3), (31, 17), (511, 32),
                                  (4096, 1), (4096, 64)])
    with TemporaryDirectory() as tmp:
        out, report = compare(args, Path(tmp))
        pairs = nested["functions"](args.makotoc, out, args.failures)
        checked = check_pairs(pairs)
        workloads = [workload(args, pair, failed, *shape)
                     for failed, pair in enumerate(pairs) for shape in shapes]
    shared["save"](args, nested["FLAGS"], report, workloads, byte_pairs_per_schedule=checked,
                   failure_injection=args.failures, flat=args.flat)


if __name__ == "__main__":
    main()
