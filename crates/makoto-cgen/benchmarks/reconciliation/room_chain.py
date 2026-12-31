#!/usr/bin/env python3
"""Retest the exact million-row harness with both optimizations in Rust."""
import argparse
from dataclasses import replace
import json
import os
from pathlib import Path
import platform
import subprocess

import mixes
import paired_stats
from mixes import batch, compile_commands, digest, linked, require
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


def build(base, root, body, fixture, inputs, meta):
    require(platform.system() == "Darwin" and platform.machine() == "arm64", "need Apple ARM64")
    require(platform.platform() == meta["platform"], "different platform")
    root.mkdir()
    for name in inputs:
        data = (mixes.matching_reference(base, fixture.reference) if name == "selfcheck.rs"
                else (base / name).read_bytes())
        (root / name).write_bytes(data)
    require(files(root, inputs) == inputs, "changed prepared source")
    commands = compile_commands(True)
    versions = {cmd[0]: subprocess.check_output([cmd[0], "--version"], text=True).strip()
                for cmd in commands}
    require(versions == meta["versions"], "different toolchain")
    cpu = subprocess.check_output(["sysctl", "-n", "machdep.cpu.brand_string"], text=True).strip()
    for cmd in commands:
        subprocess.run(cmd, cwd=root, check=True)
    binary = image(root, fixture, body, inputs)
    require(harness(root / "measure") == harness(base / "measure"), "changed measured path")
    executable = (root / "measure").absolute()
    for label in RUNS:
        trial = root / label
        trial.mkdir()
        before = os.getloadavg()
        result = subprocess.run([executable, str(meta["samples"]), "trials.csv"], cwd=trial,
                                stdout=subprocess.PIPE)
        after = os.getloadavg()
        require(result.returncode in (0, 2), "benchmark failed")
        require(digest(executable) == binary, "changed executable during measurement")
        (trial / "measurement.log").write_bytes(result.stdout)
        record = {
            "format": 1, "samples": meta["samples"], "thread_cpu": True,
            "files": files(trial, ("measurement.log", "trials.csv")), "exit": result.returncode,
            "load_before": before, "load_after": after, "image": binary,
        }
        check_timing(trial, record)
        mixes.write(trial / "manifest.json", record)
    mixes.write(root / "manifest.json", {
        "primary_manifest": digest(base / "manifest.json"), "commands": commands,
        "cpu": cpu, "platform": platform.platform(), "versions": versions,
        "files": files(root, [*inputs, "kernel.o", "measure", *(s + "/manifest.json" for s in RUNS)]),
        "linked_sha256": fixture.body,
    })


def check(base, root, measure=False, *, fixture=None, seen=None):
    if fixture is None:
        fixture = replace(mixes.room_fixture(base), reference=mixes.HEADROOM)
    body = mixes.check_inputs(base, fixture)
    meta = json.loads((base / "manifest.json").read_bytes())
    check_timing(base, meta)
    require(meta["thread_cpu"], "need primary CPU timings")
    inputs = {name: fixture.inputs[name] for name in mixes.SOURCES}
    inputs["main.rs"] = meta["files"]["main.rs"]
    if measure:
        build(base, root, body, fixture, inputs, meta)
    info = json.loads((root / "manifest.json").read_bytes())
    names = [*inputs, "kernel.o", "measure", *(s + "/manifest.json" for s in RUNS)]
    require(info["files"] == files(root, names) and info["commands"] == compile_commands(True)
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
    group = p.add_mutually_exclusive_group(required=True)
    group.add_argument("--out", type=Path, help="compile locally and run two trials in a new directory")
    group.add_argument("--replay", type=Path, help="check a saved comparison without running it")
    p.add_argument("--require-faster", action="store_true")
    args = p.parse_args()
    report = check(args.primary, args.out or args.replay, measure=args.out is not None)
    print(json.dumps(report, indent=2, sort_keys=True))
    if args.require_faster and not report["faster"]:
        raise SystemExit(2)
