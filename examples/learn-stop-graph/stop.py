"""Shared verification for graph and tree examples with learned stopping."""
import argparse
import json
import subprocess
from pathlib import Path
from runpy import run_path
from time import perf_counter_ns

sequence = run_path(str(Path(__file__).resolve().parents[1] / "learn-sequence-graph" / "sequence.py"))
helpers = sequence["helpers"]
save = sequence["save"]


def options(description):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("--kamotsu", default="kamotsu")
    parser.add_argument("--makotoc", default="makotoc")
    parser.add_argument("--trials", type=int, default=16, help="even number of timing pairs")
    parser.add_argument("--all-inputs", action="store_true",
                        help="require all-input equivalence across different loop structures")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    if args.trials < 2 or args.trials % 2:
        parser.error("choose a positive even number of pairs")
    return args


def check_decoder(model, width):
    graph = width == 1
    decoder = model["decoder"]
    rhs = {"constant": 3} if graph else {"channel": 1}
    stop = dict(channel=0, op="<=", rhs=rhs, before_emit=True, limit="steps")
    first = [dict(weights=[1], bias=0)] if graph else [
        dict(weights=[1, 0], bias=0), dict(weights=[0, 1], bias=0)]
    updates = [dict(weights=[0, 1, 0], bias=-1)] if graph else [
        dict(weights=[0, 0, 1, 0, 0], bias=-1), dict(weights=[0, 0, 0, 1, 0], bias=1)]
    if (model["output_length"] != "stop" or model["output_scope"] != "sequence"
            or model["output_channels"] != width or not model["variable_length"]
            or model["pooling"] != ("clipped-sum" if graph else "root")
            or model["stop"] != stop
            or decoder["kind"] != "autoregressive" or decoder["limit"] is not None
            or decoder.get("length") is not None or decoder["index"] != "low-byte"
            or decoder["initial"] != first or decoder["transition"] != updates):
        raise ValueError(f"unexpected stop rule or decoder for {model['family']}")


def prepare(args, source, out, item, target, width, enumerate_domain, count):
    graph = width == 1
    architecture = "gnn" if graph else "fold"
    hops = ["--hops", "1"] if graph else []
    domain = json.loads((source / "domain.json").read_text())
    training = json.loads((source / "inputs.json").read_text())
    lengths = [count(row) for row in training]
    cases = [dict(**(data if graph else {"tree": data}), steps=steps)
             for data in enumerate_domain(domain) for steps in domain["steps"]]
    covered = sum(count(row) for row in cases)
    unseen = sum(row not in training for row in cases)
    if not (0 in lengths and unseen and any(length == row["steps"] > 0
                                              for row, length in zip(training, lengths))
            and any(0 < length < row["steps"] for row, length in zip(training, lengths))):
        raise ValueError("need empty, truncated, naturally stopped and held-out examples")
    fit, elapsed = helpers["learn"](
        args.kamotsu, source, out, item, target, "--architecture", architecture, *hops,
        "--hidden-width", str(width), "--inputs", source / "inputs.json",
        "--output-length", "stop", "--max-error", "0", "--selection", "native",
        "--prove-equivalent", "all" if args.all_inputs else source / "domain.json")
    helpers["check_selection"](fit, item, architecture, 0)
    check_decoder(fit["model"], width)
    check, proof = fit["validation"], fit["equivalence"]
    if (check["exact"] != len(training) or check["exact_lengths"] != len(training)
            or check["exact_coordinates"] != sum(lengths) * width
            or check["empty_outputs"] != lengths.count(0)
            or proof["status"] != "proved" or fit["proof"]["assumptions"]):
        raise ValueError(f"unexpected fit or proof for {item}")
    if args.all_inputs:
        if (proof["domain"] != "all" or proof["method"] != "core-loop-v1"
                or proof["teacher_unrolls"] != int(graph)
                or proof["teacher_peels"] != int(not graph)
                or proof["candidate_peels"] or proof["candidate_unrolls"]
                or proof["teacher_digest"] == proof["candidate_digest"]):
            raise ValueError("expected all-input proof across different loop structures")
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
