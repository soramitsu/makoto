"""Fit symbolic stop rules and verify disjoint training, proof and native checks."""
import argparse
import json
import subprocess
from pathlib import Path
from runpy import run_path
from time import perf_counter_ns

sequence = run_path(str(Path(__file__).resolve().parents[1] / "learn-sequence-graph" / "sequence.py"))
helpers, save = sequence["helpers"], sequence["save"]


def options(description, *, tree=False):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("--kamotsu", default="kamotsu")
    parser.add_argument("--makotoc", default="makotoc")
    parser.add_argument("--all-inputs", action="store_true",
                        help="require executable Core identity on every input")
    if tree:
        parser.add_argument("--isolate-fold", action="store_true",
                            help="use identical decoders to time just the fold optimization")
    parser.add_argument("--trials", type=int, default=16, help="even number of timing pairs")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    if args.trials < 2 or args.trials % 2:
        parser.error("choose a positive even number of pairs")
    if tree and args.isolate_fold and args.all_inputs:
        parser.error("the fold comparison requires the finite proof and optimized traversal")
    return args


def check_model(model, width):
    rule = model["function"]
    if (rule["index"] != "usize" or rule["limit"] != "steps" or not rule["before_emit"]
            or rule["symbolic"] is not True):
        raise ValueError("expected a symbolic stop function over the full position")
    graph = width == 1
    test = dict(op="deadline", context=[2] if graph else [3, 2], row=[0] * width,
                offset=257 if graph else 263)
    expected = dict(test=test, yes=True, no=False)
    if graph:
        mod = dict(op="modulo", feature=dict(channel=0), modulus=7, remainder=3)
        expected = dict(test=mod, yes=True, no=expected)
    if rule["tree"] != expected:
        raise ValueError(f"unexpected stopping function {rule}")
    decoder = model["decoder"]
    eye = [[int(i == j) for j in range(width)] for i in range(width)]
    initial = [dict(weights=row, bias=0) for row in eye]
    update = [dict(weights=[0] * width + row + [0], bias=0) for row in eye]
    if (model["output_length"] != "generalize" or model["output_scope"] != "sequence"
            or model["output_channels"] != width or not model["variable_length"]
            or model["pooling"] != ("clipped-sum" if graph else "root")
            or decoder["kind"] != "autoregressive" or decoder["limit"] is not None
            or decoder.get("length") is not None or decoder["initial"] != initial
            or decoder["transition"] != update):
        raise ValueError("unexpected repetition model")


def audit(source, enumerate_domain, context, oracle):
    domain = json.loads((source / "domain.json").read_text())
    train = json.loads((source / "inputs.json").read_text())
    graph = domain["kind"] == "graph"
    width = 1 if graph else 2
    cases = [dict(**(row if graph else {"tree": row}), steps=steps)
             for row in enumerate_domain(domain) for steps in domain["steps"]]
    seen, held = set(map(context, train)), set(map(context, cases))
    # Check individual byte values too. A tree pair assembled from two
    # familiar totals would pass a check of tuple disjointness alone.
    trained_values = {v for state in seen for v in state}
    proof_values = {v for state in held for v in state}
    if trained_values & proof_values or any(v % 2 for v in trained_values):
        raise ValueError("expected even training totals absent from the proof fixtures")
    lengths = [len(oracle(context(row), row["steps"])) // width for row in train]
    truncated = any(n == row["steps"] > 0 for row, n in zip(train, lengths))
    stopped = any(256 < n < row["steps"] for row, n in zip(train, lengths))
    if not (truncated and stopped and 0 in lengths):
        raise ValueError("need capped, naturally stopped and empty training sequences")
    rows = sum(len(oracle(context(row), row["steps"])) // width for row in cases)
    report = dict(training_contexts=sorted(seen), proof_fixture_contexts=sorted(held),
                  finite_domain=dict(inputs=len(cases), unseen=len(cases),
                                     output_rows=rows, coordinates=rows * width))
    return domain, seen, lengths, report


def prepare(args, source, out, enumerate_domain, context, oracle):
    domain, seen, lengths, report = audit(source, enumerate_domain, context, oracle)
    graph = domain["kind"] == "graph"
    width = 1 if graph else 2
    if graph:
        item, target, architecture, hops = "flow::incoming", "flow::amounts", "gnn", ["--hops", "1"]
    else:
        item, target, architecture, hops = "tree::labels", "tree::both", "fold", []
    fit, elapsed = helpers["learn"](
        args.kamotsu, source, out, item, target, "--architecture", architecture, *hops,
        "--hidden-width", str(width), "--inputs", source / "inputs.json",
        "--output-length", "generalize", "--max-error", "0", "--selection", "native",
        "--prove-equivalent", "all" if args.all_inputs else source / "domain.json")
    helpers["check_selection"](fit, item, architecture, 0)
    check_model(fit["model"], width)
    check, proof = fit["validation"], fit["equivalence"]
    if (check["exact"] != len(lengths) or check["exact_lengths"] != len(lengths)
            or check["exact_coordinates"] != width * sum(lengths)
            or check["empty_outputs"] != lengths.count(0)
            or proof["status"] != "proved" or fit["proof"]["assumptions"]):
        raise ValueError(f"unexpected fit or proof for {item}")
    if args.all_inputs:
        if (proof["method"] != "core-identity-v1" or proof["domain"] != "all"
                or proof["teacher_digest"] != proof["candidate_digest"]
                or proof["canonical_bytes"] <= 0):
            raise ValueError("expected identical executable Core")
    elif (proof["method"] != "exhaustive-interpreter-v1" or proof["domain"] != domain
          or any(proof[k] != report["finite_domain"][k]
                 for k in ["inputs", "output_rows", "coordinates"])):
        raise ValueError("unexpected finite domain proof")
    start = perf_counter_ns()
    subprocess.run([args.kamotsu, "--package", out, "learn", "--check-equivalence"], check=True)
    replay = perf_counter_ns() - start
    subprocess.run([args.kamotsu, "--package", out, "test", "--native"], check=True)
    return seen, dict(report, fit=fit, learn_command_ns=elapsed, equivalence_replay_ns=replay)


def coverage(states, report):
    # Called after native length and byte equality checks for every state.
    train = set(report["training_contexts"])
    held = set(report["proof_fixture_contexts"])
    if len(states) != 256 ** len(next(iter(train))) or not train | held <= states:
        raise ValueError("incomplete native coverage of the encoder state space")
    return dict(total=len(states), unseen_in_training=len(states - train),
                outside_both_fixtures=len(states - train - held))
