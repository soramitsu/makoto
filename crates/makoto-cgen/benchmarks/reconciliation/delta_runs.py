#!/usr/bin/env python3
"""Compare the deferred Makoto loop with per-row and deferred Rust totals."""
import argparse
from contextlib import redirect_stdout
from dataclasses import replace
import json
from pathlib import Path
import sys

import delta
import grouped_runs
import local_ref
import mixes
import paired_stats
import room_chain
import room_controls
from run import check_timing


REFERENCES = {"delta": local_ref.DELTA, "difference": local_ref.DIFFERENCE}
MIX_CODE = {
    "delta": "9fb7288941e78ca54011e59103b9d029d002bde40279b24135eeb6fc16f3459b",
    "difference": "639aca322330d538befc398ae72e871f63fea1e010327ac351ccc4d1a7a1408b",
}
CHAIN_CODE = {
    "original": "2e9f811ea89c489ef76e9d58f6df52dd59097a3dbb7f4f5fce2239ec93993cc4",
    "delta": "10974e9cfb3e91b02b0af78dd454e96bbe0f868786c2f2f10ce605d1806bc451",
    "difference": "78b89203bec493aa677338fa6c156c04aeee290a4d0408a3f4f98cc2174e0342",
}


def primary(base):
    fixture = delta.fixture(base)
    body = mixes.check_inputs(base, fixture)
    meta = grouped_runs.load(base)
    check_timing(base, meta)
    mixes.require(meta["thread_cpu"] and meta["samples"] % 4 == 0, "incomplete primary run")
    mixes.require(grouped_runs.rust_body(base / "measure") == CHAIN_CODE["original"],
                  "changed primary Rust loop")
    return fixture, body, meta


def measure(base, folder):
    fixture, body, meta = primary(base)
    folder.mkdir()
    for key, reference in REFERENCES.items():
        (folder / "comparisons" / key).mkdir(parents=True)
        edge = folder / "edges" / key
        edge.mkdir(parents=True)
        with redirect_stdout(sys.stderr):
            room_controls.run(base, fixture, edge, reference=reference)
    for label in room_chain.RUNS:
        for key in REFERENCES if label == "first" else reversed(REFERENCES):
            option = replace(fixture, reference=REFERENCES[key])
            mixes.measure(base, folder / "comparisons" / key / label, meta["samples"], body, option)
    for key, reference in REFERENCES.items():
        room_chain.check(base, folder / "comparisons" / key / "chain", True,
                         fixture=replace(fixture, reference=reference))


def check(base, folder):
    result = grouped_runs.check(base, folder, fixture=delta.fixture(base),
                                references=REFERENCES, mix_code=MIX_CODE, chain_code=CHAIN_CODE)
    mixes.require(result["unique_streams"] == 9, "incomplete delta comparison")
    paths = {"original/primary": base}
    for key in REFERENCES:
        root = folder / "comparisons" / key
        for run in room_chain.RUNS:
            paths[f"{key}/{run}/chain"] = root / "chain" / run
            paths[f"{key}/{run}/slices"] = root / run
    result["paired"] = {name: paired_stats.analyze(path / "trials.csv", result["samples"])
                        for name, path in paths.items()}
    result["rust_primary_body"] = CHAIN_CODE["original"]
    return result


def matched(base, folder, *, fresh=False):
    """Two chains and seven independent mixes with the same deferred Rust algorithm."""
    fixture, body, meta = primary(base)
    option = replace(fixture, reference=REFERENCES["delta"])
    samples = meta["samples"]
    slices, chain = folder / "slices", folder / "chain"
    if fresh:
        folder.mkdir()
    seen = set()
    paired_stats.read_blocks(base / "trials.csv", samples, seen=seen)
    trials = room_chain.check(base, chain, measure=fresh, fixture=option, seen=seen)
    mixes.require(grouped_runs.rust_body(chain / "measure") == CHAIN_CODE["delta"],
                  "changed matched Rust chain")
    if fresh:
        mixes.measure(base, slices, samples, body, option)
    report, count = mixes.replay(slices, body, option, seen=seen)
    info = grouped_runs.load(slices)
    mixes.require(count == samples and info["cpu"] == trials["cpu"]
                  and info["versions"] == meta["versions"] and info["platform"] == meta["platform"],
                  "inconsistent matched measurement")
    mixes.require(grouped_runs.rust_body(slices / "measure") == MIX_CODE["delta"],
                  "changed matched Rust slices")
    missed = [label for label, row in trials["trials"].items() if not row["faster"]]
    missed.extend(mixes.slower_profiles(report, samples))
    paths = {label: chain / label for label in room_chain.RUNS}
    paths["slices"] = slices
    return {"faster": not missed, "missed": missed, "samples": samples,
            "chain": trials, "slices": report,
            "paired": {key: paired_stats.analyze(path / "trials.csv", samples)
                       for key, path in paths.items()}}


def markdown(result):
    if "slices" in result:
        rows = [
            "# Matched maintenance totals", "",
            "Each comparison needs a favorable paired elapsed median and a strict majority "
            "of Makoto wins. The two schedules retain their original ratio conventions.", "",
            "| Trial | Paired elapsed median | Makoto wins | Passed |",
            "| --- | ---: | ---: | --- |",
        ]
        def record(label, ratio, wins):
            verdict = "no" if label in result["missed"] else "yes"
            rows.append(f"| {label} | {ratio} | {wins}/{result['samples']} | {verdict} |")

        for label in room_chain.RUNS:
            wall = result["chain"]["trials"][label]["wall"]["rust_columns"]
            record(label, f"{wall['median_paired_speedup']:.4f} Rust/Makoto", wall["wins"])
        for label in mixes.MIXES:
            wall = result["slices"][label]["wall"]
            record(label, f"{wall['paired_median']:.4f} Makoto/Rust", wall["wins"])
        return "\n".join(rows) + "\n\n#" + paired_stats.markdown(result["paired"])
    table = grouped_runs.markdown(result, title="Maintenance delta results", references=REFERENCES)
    intro = (
        "The delta control gives Rust the same delayed maintenance count and scheduled amount. "
        "The difference control uses the earlier per-row additions. Both use guarded subtraction, "
        "local accumulation and the checked fallback. The original baseline is shared across reports "
        "for this release.\n\n"
    )
    return (table.replace("## One million", intro + "## One million", 1)
            + "\nThe elapsed gate requires a favorable paired median and a strict majority of wins "
            "on every comparison. The diagnostics below use Rust time divided by Makoto time. "
            "The position-adjusted intervals assume independent, stationary samples within each "
            "position and apply to each comparison separately.\n\n#" + paired_stats.markdown(result["paired"]))


def observations(base, folder, plan=None):
    """Return the benchmark's independent replay and position diagnostics.

    The formal reader supplies a local scope plan for incomplete campaigns.
    It verifies the directory inventory, raw clocks, gates and report bytes.
    """
    if plan is None:
        import seed_timing
        study = check(base, folder / "study")
        result = {"study": [study, markdown(study)]}
        for key, reference in REFERENCES.items():
            fixture = replace(delta.fixture(base), reference=reference)
            hold = seed_timing.replay(base, fixture, folder / ("hold-" + key))
            result["hold-" + key] = [hold, seed_timing.markdown(hold)]
        return result

    root = folder / "study"
    meta = grouped_runs.load(base)
    check_timing(base, meta)
    fixture = delta.fixture(base)
    body = mixes.check_inputs(base, fixture)
    edges, parts = {}, {}
    for key, ref in REFERENCES.items():
        option = replace(fixture, reference=ref)
        mixes.check_inputs(base, option)
        edges[key] = grouped_runs.boundaries(base, root / "edges" / key, option, meta)
    for key, step in plan["stages"]:
        option = replace(fixture, reference=REFERENCES[key])
        path = root / "comparisons" / key / step
        chain = step == "chain"
        if chain:
            row = room_chain.check(base, path, fixture=option)
        else:
            data = grouped_runs.load(path)
            ratios, samples = mixes.replay(path, body, option)
            row = dict(cpu=data["cpu"], platform=data["platform"], versions=data["versions"],
                       samples=samples, missed=mixes.slower_profiles(ratios, samples),
                       load=[data["load_before"][0], data["load_after"][0]])
        target = CHAIN_CODE if chain else MIX_CODE
        mixes.require(grouped_runs.rust_body(path / "measure") == target[key], "different Rust control")
        for label in room_chain.RUNS if chain else (step,):
            trials = (path / label if chain else path) / "trials.csv"
            part = row["trials"][label] if chain else row
            name = f"{key}/{label}/" + ("chain" if chain else "slices")
            parts[name] = dict(cpu=row["cpu"], data=part, paired=paired_stats.analyze(trials, 120))
    result = dict(parts=parts, boundaries=edges, primary=meta)
    if len(plan["stages"]) == 6:
        study = check(base, root)
        result["study"] = [study, markdown(study)]
    return result


def limits(samples):
    """Expose the original position estimates for independently parsed blocks."""
    estimates = []
    for name, block, _ in samples["cases"]:
        orders = paired_stats.CHAIN if name.endswith("/chain") else paired_stats.SLICE
        entry = {}
        for i, clock in ((0, "wall"), (2, "cpu")):
            row = paired_stats.estimate([b[i + 1] / b[i] for b in block], orders)
            entry[clock] = dict(order_adjusted=row["balanced"], interval95=row["interval95"])
        estimates.append([name, entry])
    return estimates


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("primary", type=Path)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out", type=Path)
    mode.add_argument("--replay", type=Path)
    mode.add_argument("--harness", action="store_true", help=argparse.SUPPRESS)
    mode.add_argument("--observations", type=Path, help=argparse.SUPPRESS)
    mode.add_argument("--position-estimates", type=Path, help=argparse.SUPPRESS)
    p.add_argument("--plan", type=Path, help=argparse.SUPPRESS)
    p.add_argument("--full-report", type=Path, help=argparse.SUPPRESS)
    p.add_argument("--matched-only", action="store_true",
                   help="compare only against the matched Rust loop in two chains and seven mixes")
    p.add_argument("--markdown", action="store_true")
    p.add_argument("--require-faster", action="store_true")
    args = p.parse_args()
    if args.plan and not args.observations:
        p.error("--plan requires --observations")
    if args.full_report and not args.position_estimates:
        p.error("--full-report requires --position-estimates")
    if args.harness:
        summary = dict(references=list(REFERENCES), sources=list(mixes.SOURCES),
                       files=mixes.FILES, runs=room_chain.RUNS)
    elif args.observations:
        plan = json.loads(args.plan.read_bytes()) if args.plan else None
        summary = observations(args.primary, args.observations, plan)
    elif args.position_estimates:
        full = json.loads(args.full_report.read_bytes()) if args.full_report else None
        summary = dict(estimates=limits(json.loads(args.position_estimates.read_bytes())), full=full)
    elif args.matched_only:
        summary = matched(args.primary, args.out or args.replay, fresh=args.out is not None)
    else:
        if args.out:
            measure(args.primary, args.out)
        summary = check(args.primary, args.out or args.replay)
    print(markdown(summary) if args.markdown else
          json.dumps(summary, indent=2, sort_keys=True, allow_nan=False) + "\n", end="")
    if args.require_faster and not summary["faster"]:
        raise SystemExit(2)
