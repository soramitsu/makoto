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
import timing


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


def measure(base, folder):
    fixture = delta.fixture(base)
    body = mixes.check_inputs(base, fixture)
    meta = grouped_runs.load(base)
    timing.check(base, meta)
    mixes.require(meta["thread_cpu"] and meta["samples"] % 4 == 0, "incomplete primary run")
    mixes.require(grouped_runs.rust_body(base / "measure") == CHAIN_CODE["original"],
                  "changed primary Rust loop")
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


def markdown(result):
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


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("primary", type=Path)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out", type=Path)
    mode.add_argument("--replay", type=Path)
    p.add_argument("--markdown", action="store_true")
    p.add_argument("--require-faster", action="store_true")
    args = p.parse_args()
    if args.out:
        measure(args.primary, args.out)
    summary = check(args.primary, args.out or args.replay)
    print(markdown(summary) if args.markdown else
          json.dumps(summary, indent=2, sort_keys=True, allow_nan=False) + "\n", end="")
    if args.require_faster and not summary["faster"]:
        raise SystemExit(2)
