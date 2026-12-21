"""Shared verification for graph and tree examples with a step-count input."""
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
                        help="require all-input equivalence across complementary branches")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    if args.trials < 2 or args.trials % 2:
        parser.error("choose a positive even number of pairs")
    return args


def check_decoder(model, width):
    graph = width == 1
    count = model["count"]
    decoder = model["decoder"]
    first = [[1]] if graph else [[1, 0], [0, 1]]
    # Inputs are the context, previous row and low byte of the new index.
    transition = [[1, -1, 0]] if graph else [[0, 0, 0, 1, 0], [0, 0, 1, 0, 0]]

    def heads(rows):
        return [dict(weights=row, bias=0) for row in rows]

    if (model["output_length"] != "stream" or model["output_scope"] != "sequence"
            or model["output_channels"] != width or not model["variable_length"]
            or model["pooling"] != ("clipped-sum" if graph else "root")
            or count != dict(source="steps", scale=1, bias=0)
            or decoder["kind"] != "autoregressive" or decoder["limit"] is not None
            or decoder.get("length") is not None or decoder["index"] != "low-byte"
            or decoder["initial"] != heads(first) or decoder["transition"] != heads(transition)):
        raise ValueError(f"unexpected stream decoder {count} {decoder}")


def prepare(args, source, out, item, target, width, enumerate_domain):
    graph = width == 1
    architecture = "gnn" if graph else "fold"
    hops = ["--hops", "1"] if graph else []
    domain = json.loads((source / "domain.json").read_text())
    training = json.loads((source / "inputs.json").read_text())
    lengths = [row["steps"] for row in training]
    cases = [dict(**(data if graph else {"tree": data}), steps=steps)
             for data in enumerate_domain(domain) for steps in domain["steps"]]
    covered = sum(row["steps"] for row in cases)
    unseen = sum(row not in training for row in cases)
    if min(lengths) != 0 or max(lengths) <= 255 or not unseen:
        raise ValueError("need empty and long training streams and held-out inputs")
    fit, elapsed = helpers["learn"](
        args.kamotsu, source, out, item, target, "--architecture", architecture, *hops,
        "--hidden-width", str(width), "--inputs", source / "inputs.json",
        "--output-length", "stream", "--max-error", "0", "--selection", "native",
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
        if (proof["domain"] != "all" or proof["method"] != "core-control-v1"
                or proof["teacher_digest"] == proof["candidate_digest"]):
            raise ValueError("expected all-input proof across complementary branches")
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
