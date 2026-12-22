"""Shared verification for graph and tree examples with learned Boolean stop predicates."""
import argparse
import json
import subprocess
from pathlib import Path
from runpy import run_path
from time import perf_counter_ns

sequence = run_path(str(Path(__file__).resolve().parents[1] / "learn-sequence-graph" / "sequence.py"))
helpers = sequence["helpers"]
save = sequence["save"]


def options(description, function=None):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("--kamotsu", default="kamotsu")
    parser.add_argument("--makotoc", default="makotoc")
    parser.add_argument("--trials", type=int, default=16, help="even number of timing pairs")
    parser.add_argument("--all-success", action="store_true",
                        help="compare returned values on all inputs assuming allocation succeeds")
    parser.set_defaults(stop_predicate=None)
    if function:
        parser.add_argument("--stop-predicate", action="store_const", const=function,
                            help=f"supply {function} in a temporary copy of the teacher")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    if args.trials < 2 or args.trials % 2:
        parser.error("choose a positive even number of pairs")
    return args


def check_predicate(predicate, graph):
    if not predicate["before_emit"] or predicate["limit"] != "steps":
        raise ValueError("expected an explicit step limit and a test before emission")

    def evaluate(row):
        def read(operand):
            if "constant" in operand:
                return operand["constant"]
            return row[operand["channel"]]

        node = predicate["tree"]
        while isinstance(node, dict):
            test = node["test"]
            left, right = read(test["left"]), read(test["right"])
            yes = {"==": left == right, "<=": left <= right}[test["op"]]
            node = node["yes"] if yes else node["no"]
        return node

    # These fixtures depend only on the current row. Check the learned
    # decision tree on the entire byte cube, including unreachable states.
    for a in range(256):
        if graph:
            if evaluate([a]) is not (a in (3, 7)):
                raise ValueError(f"wrong learned graph stop decision at {a}")
        else:
            for b in range(256):
                if evaluate([a, b]) is not (a <= 2 or b >= 9):
                    raise ValueError(f"wrong learned tree stop decision at {(a, b)}")


def check_decoder(model, width, function=None):
    graph = width == 1
    decoder = model["decoder"]
    if function is None:
        check_predicate(model["predicate"], graph)
    elif model["predicate"] != dict(before_emit=True, limit="steps", function=function, index="usize"):
        raise ValueError(f"expected custom predicate {function}")
    first = [dict(weights=[1], bias=0)] if graph else [
        dict(weights=[1, 0], bias=0), dict(weights=[0, 1], bias=0)]
    updates = [dict(weights=[0, 1, 0], bias=-1)] if graph else [
        dict(weights=[0, 0, 1, 0, 0], bias=-1), dict(weights=[0, 0, 0, 1, 0], bias=1)]
    if (model["output_length"] != "predicate" or model["output_scope"] != "sequence"
            or model["output_channels"] != width or not model["variable_length"]
            or model["pooling"] != ("clipped-sum" if graph else "root")
            or "stop" in model or "count" in model
            or decoder["kind"] != "autoregressive" or decoder["limit"] is not None
            or decoder.get("length") is not None or decoder["index"] != "low-byte"
            or decoder["initial"] != first or decoder["transition"] != updates):
        raise ValueError(f"unexpected stop rule or decoder for {model['family']}")


def prepare(args, source, out, item, target, width, enumerate_domain, count):
    graph = width == 1
    architecture = "gnn" if graph else "fold"
    hops = ["--hops", "1"] if graph else []
    function = args.stop_predicate
    guard = ["--stop-predicate", function] if function else []
    domain = json.loads((source / "domain.json").read_text())
    training = json.loads((source / "inputs.json").read_text())
    lengths = [count(row) for row in training]
    cases = [dict(**(data if graph else {"tree": data}), steps=steps)
             for data in enumerate_domain(domain) for steps in domain["steps"]]
    covered = sum(count(row) for row in cases)
    unseen = sum(row not in training for row in cases)
    truncated = any(length == row["steps"] > 0 for row, length in zip(training, lengths))
    stopped = any(0 < length < row["steps"] for row, length in zip(training, lengths))
    if not (0 in lengths and unseen and truncated and stopped):
        raise ValueError("need empty, truncated, naturally stopped and held-out examples")
    fit, elapsed = helpers["learn"](
        args.kamotsu, source, out, item, target, "--architecture", architecture, *hops,
        "--hidden-width", str(width), "--inputs", source / "inputs.json",
        "--output-length", "predicate", *guard, "--max-error", "0", "--selection", "native",
        "--prove-equivalent", "all-success" if args.all_success else source / "domain.json")
    helpers["check_selection"](fit, item, architecture, 0)
    check_decoder(fit["model"], width, function)
    check, proof = fit["validation"], fit["equivalence"]
    if (check["exact"] != len(training) or check["exact_lengths"] != len(training)
            or check["exact_coordinates"] != sum(lengths) * width
            or check["empty_outputs"] != lengths.count(0)
            or proof["status"] != "proved" or fit["proof"]["assumptions"]):
        raise ValueError(f"unexpected fit or proof for {item}")
    if args.all_success:
        if (proof["domain"] != "all-success" or proof["method"] != "core-reserve-v1"
                or proof["allocation"] != "successful" or proof["observations"] != "return-values"
                or proof["teacher_reservations"] != 2 or proof["candidate_reservations"] != 1
                or proof["teacher_digest"] == proof["candidate_digest"]):
            raise ValueError("expected a return-value proof under successful allocation")
    elif (proof["method"] != "exhaustive-interpreter-v1" or proof["inputs"] != len(cases)
          or proof["output_rows"] != covered or proof["coordinates"] != covered * width
          or proof["domain"] != domain):
        raise ValueError("unexpected finite domain proof")
    start = perf_counter_ns()
    subprocess.run([args.kamotsu, "--package", out, "learn", "--check-equivalence"], check=True)
    replay = perf_counter_ns() - start
    subprocess.run([args.kamotsu, "--package", out, "test", "--native"], check=True)
    return dict(fit=fit, learn_command_ns=elapsed, equivalence_replay_ns=replay,
                predicate_rows_checked=0 if function else 256 ** width,
                finite_domain=dict(inputs=len(cases), unseen=unseen, output_rows=covered))
