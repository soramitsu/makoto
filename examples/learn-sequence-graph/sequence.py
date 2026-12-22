"""Shared qualification steps for the two autoregressive sequence examples."""
import argparse
import json
import platform
import subprocess
from pathlib import Path
from runpy import run_path
from time import perf_counter_ns

helpers = run_path(str(Path(__file__).resolve().parents[1] / "learn-shapes" / "benchmark.py"))


def options(description):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("--kamotsu", default="kamotsu")
    parser.add_argument("--makotoc", default="makotoc")
    parser.add_argument("--trials", type=int, default=16, help="even number of timing pairs")
    parser.add_argument("--all-inputs", action="store_true",
                        help="require equivalence on all inputs using scalar rewrites")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    if args.trials < 2 or args.trials % 2:
        parser.error("choose a positive even number of pairs")
    return args


def expected_decoder(width):
    # Both examples count down from context[0]. The tree's second channel
    # counts up from context[1]. Clipping applies after every update.
    identity = [[int(i == j) for j in range(width)] for i in range(width)]
    heads = [dict(weights=row, bias=0) for row in identity]
    updates = [dict(weights=[0] * width + row + [0], bias=delta)
               for row, delta in zip(identity, [-1, 1])]
    return dict(kind="autoregressive", limit=255, length=heads[0], initial=heads,
                transition=updates, transition_inputs=["context", "previous_row", "index"])


def prepare(args, source, out, item, target, width, enumerate_domain, oracle):
    graph = width == 1
    architecture = "gnn" if graph else "fold"
    hops = ["--hops", "1"] if graph else []
    domain = json.loads((source / "domain.json").read_text())
    training = json.loads((source / "inputs.json").read_text())
    lengths = [len(oracle(row)) // width for row in training]
    cases = list(enumerate_domain(domain))
    covered = sum(len(oracle(row)) // width for row in cases)
    unseen = sum(row not in training for row in cases)
    if min(lengths) != 0 or max(lengths) != 255 or not unseen:
        raise ValueError("need empty and full training sequences and held-out inputs")
    fit, elapsed = helpers["learn"](
        args.kamotsu, source, out, item, target, "--architecture", architecture, *hops,
        "--hidden-width", str(width), "--inputs", source / "inputs.json",
        "--output-length", "sequence", "--max-error", "0", "--selection", "native",
        "--prove-equivalent", "all" if args.all_inputs else source / "domain.json")
    helpers["check_selection"](fit, item, architecture, 0)
    model, check, proof = fit["model"], fit["validation"], fit["equivalence"]
    if (model["output_length"] != "sequence" or model["output_scope"] != "sequence"
            or model["output_channels"] != width or not model["variable_length"]
            or model["pooling"] != ("clipped-sum" if graph else "root")
            or model["decoder"] != expected_decoder(width)):
        raise ValueError(f"unexpected sequence model for {item}")
    if (check["exact"] != len(training) or check["exact_lengths"] != len(training)
            or check["exact_coordinates"] != sum(lengths) * width
            or check["empty_outputs"] != lengths.count(0)
            or proof["status"] != "proved" or fit["proof"]["assumptions"]):
        raise ValueError(f"unexpected fit or proof for {item}")
    if args.all_inputs:
        if (proof["domain"] != "all" or proof["method"] != "core-scalar-v1"
                or proof["teacher_digest"] == proof["candidate_digest"]):
            raise ValueError("expected an all-input proof across distinct executable Core")
    elif (proof["method"] != "exhaustive-interpreter-v1" or proof["inputs"] != len(cases)
          or proof["output_rows"] != covered or proof["coordinates"] != covered * width
          or proof["domain"] != domain):
        raise ValueError("unexpected finite domain proof")
    start = perf_counter_ns()
    subprocess.run([args.kamotsu, "--package", out, "learn", "--check-equivalence"], check=True)
    replay = perf_counter_ns() - start
    subprocess.run([args.kamotsu, "--package", out, "test", "--native"], check=True)
    return dict(fit=fit, learn_command_ns=elapsed, equivalence_replay_ns=replay,
                finite_domain=dict(inputs=len(cases), unseen=unseen, output_rows=covered))


def save(args, flags, report, workloads, **checks):
    if args.report:
        compiler = subprocess.check_output(["clang", "--version"], text=True).splitlines()[0]
        data = dict(host=platform.platform(), compiler=compiler, flags=flags,
                    **report, **checks, workloads=workloads)
        args.report.write_text(json.dumps(data, indent=2) + "\n")
