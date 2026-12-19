"""Fit structured and scalar functions and independently check native selection from raw paired timings."""
import argparse
import json
import platform
import subprocess
from math import isclose
from pathlib import Path
from runpy import run_path
from statistics import median
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
HISTORY = HERE.parent / "learn-recursive"
TREE = HERE.parent / "learn-tree"
TONE = HERE.parent / "learn"
# Reuse the original benchmark's package integrity checks and wall clock timer.
helpers = run_path(str(TONE / "benchmark.py"))
learn, timed = helpers["learn"], helpers["timed"]
PACKAGES = [
    (HERE, [
        ("samples::energy", "affine", 0, ["--samples", "128"]),
        ("network::influence", "affine", 0, ["--samples", "128"]),
        ("channels::brightest", "deep", 0, ["--samples", "1024"]),
    ]),
    (HISTORY, [
        ("history::score", "affine", 0, ["--inputs", HISTORY / "histories.json"]),
        ("window::drift", "affine", 0, ["--samples", "256"]),
    ]),
    (TREE, [("tree::score", "affine", 0, ["--inputs", TREE / "trees.json"])]),
    (TONE, [("tone::exact", "auto", 1, [])]),
]


def check_times(item, timing):
    pairs = timing["paired_batch_ns"]
    if (len(pairs) != timing["pairs"] or len(pairs) < 2 or len(pairs) % 2
            or any(a <= 0 or b <= 0 for a, b in pairs)
            or timing["rows"] <= 0 or timing["repeats"] <= 0):
        raise ValueError(f"{item} has invalid native timing samples")
    calls = timing["rows"] * timing["repeats"]
    teacher, candidate = (median(column) / calls for column in zip(*pairs))
    speedup = median(a / b for a, b in pairs)
    if not (isclose(teacher, timing["teacher_ns"])
            and isclose(candidate, timing["candidate_ns"])
            and isclose(speedup, timing["speedup"])):
        raise ValueError(f"{item} has inconsistent native timing summaries")
    return candidate


def check_selection(fit, item, architecture, limit):
    model, validation = fit["model"], fit["validation"]
    if (fit["item"] != item or fit["selection"] != "native" or fit["optimize"] != "latency"
            or model["architecture"] != architecture or validation["max_error"] > limit):
        raise ValueError(f"{item} did not satisfy the requested fit")

    # These workloads each have one output. Resolve the static rank back
    # to its training trial, then rank only the candidates admitted for timing.
    trials = {t["rank"]: t for t in model["trials"] if t["rank"] is not None}
    times, families = {}, set()
    for i, attempt in enumerate(fit["attempts"]):
        if not attempt["accepted"]:
            if "native" in attempt:
                raise ValueError(f"{item} timed a rejected candidate")
            continue
        rank, = attempt["ranks"]
        trial = trials[rank]
        families.add(trial["family"])
        times[i] = check_times(item, attempt["native"])
        strategy = attempt.get("optimization") or "standard"
        print(f"  {trial['family']:8} capacity {trial['capacity']:2}   {strategy:18} {times[i]:8.3f} ns/call")

    if item == "tone::exact" and (len(families) < 2 or not validation["exhaustive"]):
        raise ValueError("tone requires multiple verified families and exhaustive validation")
    # Kamotsu keeps the first candidate on a tie. Compare absolute latency,
    # since the measured teacher time can vary across builds.
    winner = min(times, key=times.get)
    attempt = fit["attempts"][winner]
    selected = model["trials"][model["selected_trial"]]
    if fit["selected_attempt"] != winner or attempt["ranks"] != [selected["rank"]]:
        raise ValueError(f"{item} failed to select the fastest verified candidate")
    timing = attempt["native"]
    print(f"{item:24} {model['family']:15} {timing['teacher_ns']:8.3f} → "
          f"{times[winner]:8.3f} ns/call   {timing['speedup']:.2f}× paired speedup")
    graph_variants = architecture == "gnn" and item in {"features::signal", "paths::signal"}
    if graph_variants or (architecture == "affine" and item in {
            "tree::score", "history::score", "window::drift", "network::influence"}):
        variants = {fit["attempts"][i]["optimization"] or "standard": ns
                    for i, ns in times.items() if fit["attempts"][i]["ranks"] == attempt["ranks"]}
        if (len(variants) != 2 or "standard" not in variants or
                (graph_variants and "small-graph-gather" not in variants)):
            raise ValueError(f"{item} needs both verified implementations")
        return dict(candidate_ns=variants, selected=attempt["optimization"] or "standard",
                    speedup_over_standard=variants["standard"] / times[winner])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", default="kamotsu")
    parser.add_argument("--report", type=Path, help="save fits and raw paired timings as JSON")
    args = parser.parse_args()
    fits, times, comparisons = [], {}, {}
    with TemporaryDirectory() as temp:
        for package, functions in PACKAGES:
            for item, architecture, limit, options in functions:
                module = item.split("::")[0]
                out = Path(temp) / module
                target = f"{module}::preview"
                fit, times[target] = learn(
                    args.kamotsu, package, out, item, target, "--selection", "native",
                    "--architecture", architecture, "--max-error", str(limit), *options,
                )
                comparison = check_selection(fit, item, architecture, limit)
                if comparison:
                    comparisons[item] = comparison
                fits.append(fit)
                package = out
            subprocess.run([args.kamotsu, "--package", package, "test", "--native"], check=True)

    if args.report:
        report = dict(host=platform.platform(), learn_command_ns=times, fits=fits,
                      optimization_comparisons=comparisons)
        args.report.write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
