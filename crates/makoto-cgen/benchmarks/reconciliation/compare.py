#!/usr/bin/env python3
"""Replay a payment or capacity release against each Rust reference twice."""
import argparse
from dataclasses import replace
import json
from pathlib import Path

import mixes
import paired_stats
from run import check_timing


def compare(primary, first, repeat, matched, matched_repeat, *, room=False,
            headroom=None, headroom_repeat=None):
    fixture = (mixes.room_fixture if room else mixes.pay_fixture)(primary)
    body = mixes.check_inputs(primary, fixture)
    manifest = json.loads((primary / "manifest.json").read_bytes())
    primary_times = check_timing(primary, manifest)
    measurements = {}
    missed = []
    if not primary_times["faster"]:
        missed.append("primary")
    seen = set()
    blocks = set()
    if manifest["thread_cpu"]:
        paired_stats.read_blocks(primary / "trials.csv", manifest["samples"], seen=blocks)
    runs = [("original", first, fixture.reference), ("repeat", repeat, fixture.reference),
            ("matched", matched, mixes.MATCHED), ("matched-repeat", matched_repeat, mixes.MATCHED)]
    if room or headroom or headroom_repeat:
        mixes.require(headroom and headroom_repeat, "need both Rust headroom controls")
        runs.extend([("headroom", headroom, mixes.HEADROOM),
                     ("headroom-repeat", headroom_repeat, mixes.HEADROOM)])
    for label, path, reference in runs:
        candidate = replace(fixture, reference=reference)
        mixes.check_inputs(primary, candidate)
        report, samples = mixes.replay(path, body, candidate, seen=blocks)
        meta = json.loads((path / "manifest.json").read_bytes())
        mixes.require(meta["versions"] == manifest["versions"], "different compiler versions")
        mixes.require(meta["platform"] == manifest["platform"], "different target")
        if measurements:
            mixes.require(samples == measurements["original"]["samples"], "different pair count")
            mixes.require(meta["cpu"] == measurements["original"]["cpu"], "different CPU")
        raw = mixes.digest(path / "trials.csv")
        mixes.require(raw not in seen, "duplicate trial data")
        seen.add(raw)
        losses = mixes.slower_profiles(report, samples)
        missed.extend(label + "/" + name for name in losses)
        measurements[label] = {
            "manifest": mixes.digest(path / "manifest.json"), "trials": raw,
            "reference": candidate.reference, "samples": samples, "cpu": meta["cpu"],
            "load": [meta["load_before"][0], meta["load_after"][0]],
            "missed": losses, "ratios": report,
        }
    return {"primary_manifest": mixes.digest(primary / "manifest.json"),
            "batch_sha256": fixture.body, "primary": primary_times,
            "measurements": measurements, "missed": missed, "faster": not missed}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("primary", type=Path, help="payment or capacity run from run.py")
    parser.add_argument("--room", action="store_true", help="require all six runs for the capacity fixture")
    parser.add_argument("--headroom", type=Path)
    parser.add_argument("--headroom-repeat", type=Path)
    for name in ("first", "repeat", "matched", "matched-repeat"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--output", type=Path, help="write full results to a new JSON file")
    parser.add_argument("--require-faster", action="store_true",
                        help="fail if the primary or any distribution fails the elapsed speed gate")
    args = parser.parse_args()
    if (args.room or args.headroom or args.headroom_repeat) and not (args.headroom and args.headroom_repeat):
        parser.error("supply both --headroom and --headroom-repeat")
    result = compare(args.primary, args.first, args.repeat, args.matched, args.matched_repeat,
                     room=args.room, headroom=args.headroom, headroom_repeat=args.headroom_repeat)
    if args.output:
        with args.output.open("x", encoding="utf-8") as f:
            json.dump(result, f, indent=2, sort_keys=True, allow_nan=False)
            f.write("\n")
    retail = result["primary"]["wall"]["rust_columns"]
    print(f"Primary Rust/Makoto {retail['median_paired_speedup']:.4f}x, "
          f"{retail['wins']}/{result['primary']['samples']} wins")
    print("Makoto/Rust elapsed medians and Makoto wins per workload")
    print(f"{'Workload':<18}" + "".join(f"{label:>20}" for label in result["measurements"]))
    for name in mixes.MIXES:
        cells = []
        for trial in result["measurements"].values():
            wall = trial["ratios"][name]["wall"]
            cell = f"{wall['paired_median']:.4f} ({wall['wins']}/{trial['samples']})"
            cells.append(f"{cell:>20}")
        print(f"{name:<18}" + "".join(cells))
    if result["missed"]:
        print("Missed elapsed gate on " + ", ".join(result["missed"]))
        if args.require_faster:
            raise SystemExit(2)
    else:
        print("All elapsed comparisons passed")


if __name__ == "__main__":
    main()
