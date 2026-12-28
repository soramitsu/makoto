#!/usr/bin/env python3
"""Compare the count-first batch with the original and matched Rust columns.

The primary run supplies the original Rust control. The difference control
gets two distribution files, two chains and the separate boundary corpus.
All 17 elapsed comparisons must pass independently for --require-faster.
The execution-order diagnostics do not affect the gate.
"""
import argparse
from contextlib import redirect_stdout
from dataclasses import replace
import json
from pathlib import Path
import sys

import grouped_runs
import local_ref
import mixes
import paired_stats
import room_chain
import room_controls
from run import check_timing


REFERENCES = {"difference": local_ref.DIFFERENCE}
# PC-relative branches depend on the linked driver and kernel layout.
MIX_CODE = {"difference": "b8bba8c92c343eec6cf2ef9d1709168578d47eda27b149323e90d0421aa570e5"}
CHAIN_CODE = {
    "original": "e1bb56b337d510270ad5c4d31433d1b8e0be47425a7eadbcfe9513653ddae9b7",
    "difference": "2e3f9b131d6fd8e806d6ab5088fc922faae2078ce95f94777e34855ada140661",
}


def measure(base, folder):
    fixture = mixes.count_fixture(base)
    candidate = replace(fixture, reference=local_ref.DIFFERENCE)
    body = mixes.check_inputs(base, candidate)
    meta = grouped_runs.load(base)
    check_timing(base, meta)
    mixes.require(meta["thread_cpu"] and meta["samples"] % 4 == 0, "incomplete primary run")
    mixes.require(grouped_runs.rust_body(base / "measure") == CHAIN_CODE["original"],
                  "changed primary Rust loop")
    folder.mkdir()
    controls = folder / "comparisons/difference"
    controls.mkdir(parents=True)
    for label in room_chain.RUNS:
        mixes.measure(base, controls / label, meta["samples"], body, candidate)
    room_chain.check(base, controls / "chain", measure=True, fixture=candidate)
    edge = folder / "edges/difference"
    edge.mkdir(parents=True)
    # Keep the CLI output valid JSON or Markdown even on a fresh run.
    with redirect_stdout(sys.stderr):
        room_controls.run(base, fixture, edge, reference=candidate.reference)


def check(base, folder):
    result = grouped_runs.check(base, folder, fixture=mixes.count_fixture(base),
                                references=REFERENCES, mix_code=MIX_CODE, chain_code=CHAIN_CODE)
    mixes.require(result["unique_streams"] == 5, "incomplete count comparison")
    root = folder / "comparisons/difference"
    paths = {"original/primary": base}
    for run in room_chain.RUNS:
        paths[f"difference/{run}/chain"] = root / "chain" / run
        paths[f"difference/{run}/slices"] = root / run
    result["paired"] = {name: paired_stats.analyze(path / "trials.csv", result["samples"])
                        for name, path in paths.items()}
    result["rust_primary_body"] = CHAIN_CODE["original"]
    return result


def markdown(result):
    table = grouped_runs.markdown(result, title="Count-first reconciliation results",
                                  references=REFERENCES)
    notes = [
        "",
        "The elapsed gate requires a favorable paired median and a strict majority",
        "of wins separately on all three chains and 14 distribution trials. The",
        "matched Rust control uses guarded subtraction and one writeback per call.",
        "The separate boundary check covered 4,674 batches.",
        "",
        "The two runs reuse the same synthetic rows. Load and execution order can",
        "affect small differences. These Apple ARM64 timings leave native Linux",
        "service performance open. The diagnostics below do not change the gate.",
        "",
    ]
    # Keep the harness order when rendering the sorted JSON report as well.
    paired = result["paired"]
    ordered = {"original/primary": paired["original/primary"]}
    for run in room_chain.RUNS:
        name = f"difference/{run}"
        ordered[name + "/chain"] = paired[name + "/chain"]
        slices = paired[name + "/slices"]
        ordered[name + "/slices"] = {label: slices[label] for label in mixes.MIXES}
    diagnostics = paired_stats.markdown(ordered)
    return table + "\n".join(notes) + "\n#" + diagnostics


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("primary", type=Path, help="count-run primary archive")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out", type=Path, help="run a fresh comparison on Apple ARM64")
    mode.add_argument("--replay", type=Path, help="read retained data without running binaries")
    parser.add_argument("--markdown", action="store_true")
    parser.add_argument("--require-faster", action="store_true", help="exit 2 on any missed gate")
    args = parser.parse_args()
    if args.out:
        measure(args.primary, args.out)
    summary = check(args.primary, args.out or args.replay)
    if args.markdown:
        print(markdown(summary), end="")
    else:
        print(json.dumps(summary, indent=2, sort_keys=True, allow_nan=False))
    if args.require_faster and not summary["faster"]:
        raise SystemExit(2)
