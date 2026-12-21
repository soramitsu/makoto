"""Verify graph and tree fits that infer full-width stopping functions."""
import argparse
import json
import subprocess
from pathlib import Path
from runpy import run_path
from time import perf_counter_ns

sequence = run_path(str(Path(__file__).resolve().parents[1] / "learn-sequence-graph" / "sequence.py"))
helpers, save = sequence["helpers"], sequence["save"]


def options(description):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("--kamotsu", default="kamotsu")
    parser.add_argument("--makotoc", default="makotoc")
    parser.add_argument("--trials", type=int, default=16, help="even number of timing pairs")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--failures", action="store_true", help="exhaust a finite domain with allocation failures")
    mode.add_argument("--all-inputs", action="store_true", help="require executable Core identity")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    if args.trials < 2 or args.trials % 2:
        parser.error("choose a positive even number of pairs")
    return args


def check_function(model, width):
    # Both fixtures repeat a fixed row until reaching a full-width threshold.
    rule = model["function"]
    if not rule["before_emit"] or rule["limit"] != "steps" or rule["index"] != "usize":
        raise ValueError("the inferred guard needs a full-width index and a hard step limit")
    tests = [dict(op="==", left=dict(channel=0), right=dict(constant=0))]
    tests.extend(dict(op=">=", base=dict(context=i), offset=k)
                 for i, k in enumerate([257, 300][:width]))
    tree = False
    for test in reversed(tests):
        tree = dict(test=test, yes=True, no=tree)
    if rule["tree"] != tree:
        raise ValueError(f"unexpected stopping function {rule}")
    eye = [[int(i == j) for j in range(width)] for i in range(width)]
    first = [dict(weights=row, bias=0) for row in eye]
    updates = [dict(weights=[0] * width + row + [0], bias=0) for row in eye]
    decoder = model["decoder"]
    if (model["output_length"] != "function" or model["output_scope"] != "sequence"
            or model["output_channels"] != width or not model["variable_length"]
            or model["pooling"] != ("clipped-sum" if width == 1 else "root")
            or "predicate" in model or "stop" in model or "count" in model
            or decoder["kind"] != "autoregressive" or decoder["limit"] is not None
            or decoder.get("length") is not None or decoder["index"] != "low-byte"
            or decoder["initial"] != first or decoder["transition"] != updates):
        raise ValueError("unexpected repetition model")


def prepare(args, source, out, item, target, width, enumerate_domain, count):
    graph = width == 1
    architecture = "gnn" if graph else "fold"
    hops = ["--hops", "1"] if graph else []
    scope = source / ("failures.json" if args.failures else "domain.json")
    domain = json.loads(scope.read_text())
    training = json.loads((source / "inputs.json").read_text())
    lengths = [count(row) for row in training]
    cases = [dict(**(data if graph else {"tree": data}), steps=steps)
             for data in enumerate_domain(domain) for steps in domain["steps"]]
    covered = sum(count(row) for row in cases)
    unseen = sum(row not in training for row in cases)
    truncated = any(length == row["steps"] > 0 for row, length in zip(training, lengths))
    stopped = any(256 < length < row["steps"] for row, length in zip(training, lengths))
    if not (0 in lengths and unseen and truncated and stopped):
        raise ValueError("need empty, truncated, naturally stopped and held-out examples")
    fit, elapsed = helpers["learn"](
        args.kamotsu, source, out, item, target, "--architecture", architecture, *hops,
        "--hidden-width", str(width), "--inputs", source / "inputs.json",
        "--output-length", "function", "--max-error", "0", "--selection", "native",
        "--prove-equivalent", "all" if args.all_inputs else scope)
    helpers["check_selection"](fit, item, architecture, 0)
    check_function(fit["model"], width)
    check, proof = fit["validation"], fit["equivalence"]
    if (check["exact"] != len(training) or check["exact_lengths"] != len(training)
            or check["exact_coordinates"] != sum(lengths) * width
            or check["empty_outputs"] != lengths.count(0)
            or proof["status"] != "proved" or fit["proof"]["assumptions"]):
        raise ValueError(f"unexpected fit or proof for {item}")
    if args.all_inputs:
        if (proof["domain"] != "all" or proof["method"] != "core-identity-v1"
                or proof["teacher_digest"] != proof["candidate_digest"]
                or proof["canonical_bytes"] <= 0):
            raise ValueError("expected executable Core identity")
    elif args.failures:
        if (proof["method"] != "exhaustive-allocations-v1" or proof["domain"] != domain
                or proof["inputs"] != len(cases) or proof["paths"] != (56 if graph else 132)
                or proof["output_rows"] != covered or proof["coordinates"] != covered * width
                or proof["allocation_errors"] or proof["multiple_failure_paths"]
                or any(t["accepted"] for t in fit["attempts"] if t["optimization"])):
            raise ValueError("expected rejection of bulk reservation after an injected failure")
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
