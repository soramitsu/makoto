#!/usr/bin/env python3
"""Replay the million-row chain with both optimizations in the archived control."""
import argparse
from dataclasses import replace
import json
from pathlib import Path

import mixes
import paired_stats
from mixes import archived_commands, batch, digest, linked, require
from run import check_timing

RUNS = ("first", "repeat")


def files(root, names):
    values = {}
    for name in names:
        path = root / name
        require(path.is_file() and not path.is_symlink(), "missing or indirect " + name)
        values[name] = digest(path)
    return values


def image(root, fixture, body, inputs):
    require(files(root, inputs) == inputs, "changed build inputs")
    require(linked(root / "measure") == body, "different linked batch")
    require(digest(root / "kernel.o") == fixture.obj, "different C object")
    return digest(root / "measure")


def harness(path):
    adapter = json.loads(batch("adapter", path))
    lift = json.loads(batch("lift", path))
    model, closure = lift["source"], lift["report"]
    require(adapter["start"] == closure["wrapper"], "timing closure calls a different adapter")
    require(len(closure["calls"]) == 16, "expected sixteen calls")
    return adapter["expression"], model, closure["calls"]


def check(base, root, *, fixture=None, seen=None):
    if fixture is None:
        fixture = replace(mixes.room_fixture(base), reference=mixes.HEADROOM)
    body = mixes.check_inputs(base, fixture)
    meta = json.loads((base / "manifest.json").read_bytes())
    check_timing(base, meta)
    require(meta["thread_cpu"], "need primary CPU timings")
    inputs = {name: fixture.inputs[name] for name in mixes.SOURCES}
    inputs["main.rs"] = meta["files"]["main.rs"]
    info = json.loads((root / "manifest.json").read_bytes())
    names = [*inputs, "kernel.o", "measure", *(s + "/manifest.json" for s in RUNS)]
    require(info["files"] == files(root, names) and info["commands"] == archived_commands("thread")
            and info["platform"] == meta["platform"] and info["versions"] == meta["versions"]
            and info["primary_manifest"] == digest(base / "manifest.json")
            and info["linked_sha256"] == fixture.body, "invalid comparison manifest")
    binary = image(root, fixture, body, inputs)
    require(harness(root / "measure") == harness(base / "measure"), "changed measured path")
    unique = {meta["files"]["trials.csv"]}
    if seen is None:
        # For a standalone replay, include the primary in the comparison.
        # A multi-control study registers that same primary once up front.
        seen = set()
        paired_stats.read_blocks(base / "trials.csv", meta["samples"], seen=seen)
    trials = {}
    for label in RUNS:
        trial = root / label
        run = json.loads((trial / "manifest.json").read_bytes())
        require(run["image"] == binary and run["samples"] == meta["samples"]
                and run["thread_cpu"] is True, "different run parameters")
        actual = check_timing(trial, run)
        raw = digest(trial / "trials.csv")
        require(raw not in unique, "duplicate trial data")
        unique.add(raw)
        paired_stats.read_blocks(trial / "trials.csv", meta["samples"], seen=seen)
        trials[label] = {**actual, "load": [run["load_before"][0], run["load_after"][0]]}
    return {"trials": trials, "cpu": info["cpu"], "batch_sha256": fixture.body,
            "reference": fixture.reference, "faster": all(t["faster"] for t in trials.values())}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("primary", type=Path)
    p.add_argument("--replay", type=Path, required=True, help="check a saved comparison without running it")
    p.add_argument("--require-faster", action="store_true")
    args = p.parse_args()
    report = check(args.primary, args.replay)
    print(json.dumps(report, indent=2, sort_keys=True))
    if args.require_faster and not report["faster"]:
        raise SystemExit(2)
