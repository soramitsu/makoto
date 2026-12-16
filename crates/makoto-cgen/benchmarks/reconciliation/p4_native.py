#!/usr/bin/env python3
"""Run the pinned, single-worker P4 pair on Linux x86-64 or replay saved trials.

The host check excludes the Darwin rehearsal. It cannot attest hardware,
virtualization or the clock. Only --out executes code, and only after the
complete locally selected pair has passed its independent build checks.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile

import p4_build

# The small standalone bundle places timing.py next to the runner.
HERE = Path(__file__).resolve().parent
if not (HERE / "timing.py").is_file():
    sys.path.insert(0, str(HERE.parents[3] / "formal/native/reconciliation"))
import timing

ORDER = ("original", "difference", "difference", "original")
SAMPLES = 120
TARGET = "x86_64-unknown-linux-musl"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    require(path.is_file() and not path.is_symlink(), f"invalid file {path}")
    return sha256(path.read_bytes()).hexdigest()


def save(path, record):
    with path.open("x", encoding="utf-8") as out:
        json.dump(record, out, indent=2, sort_keys=True, allow_nan=False)
        out.write("\n")


def record(folder, image, status):
    require(status in (0, 2), "driver or self-check failed")
    run = {
        "format": 1, "samples": SAMPLES, "thread_cpu": True, "exit": status, "image": image,
        "files": {name: digest(folder / name) for name in ("measurement.log", "trials.csv")},
    }
    timing.check(folder, run)
    return run


def identity(inputs, *, count=False):
    """Bind both measurement and replay to the explicitly selected build."""
    build = p4_build.pin(count=count)
    raw = (json.dumps(inputs, sort_keys=True, indent=2, allow_nan=False) + "\n").encode()
    require(sha256(raw).hexdigest() == build, "different P4 release inputs")
    return build


def measure(pair, inputs, root, *, count=False):
    require(platform.system() == "Linux" and platform.machine() == "x86_64",
            "P4 timing requires an x86-64 Linux host")
    build = identity(inputs, count=count)
    root.mkdir()
    runs = []
    with tempfile.TemporaryDirectory(dir=root) as tmp:
        programs = {}
        for name in sorted(set(ORDER)):
            binary = (pair / name / "measure").read_bytes()
            require(sha256(binary).hexdigest() == inputs["files"][name + "/measure"],
                    "changed executable " + name)
            program = Path(tmp).absolute() / name
            program.write_bytes(binary)
            program.chmod(0o500)
            programs[name] = program
        for i, name in enumerate(ORDER, 1):
            trial = root / f"{i}-{name}"
            trial.mkdir()
            program = programs[name]
            image = inputs["files"][name + "/measure"]
            require(digest(program) == image, "different driver")
            before = os.getloadavg()
            with (trial / "measurement.log").open("xb") as log:
                result = subprocess.run([program, str(SAMPLES), "trials.csv"], cwd=trial, stdout=log)
            after = os.getloadavg()
            require(digest(program) == image, "changed driver")
            run = record(trial, image, result.returncode)
            runs.append({**run, "reference": name, "load_before": before, "load_after": after})
    save(root / "manifest.json", {
        "format": 1, "build": build, "target": TARGET, "workers": 1,
        "host": platform.platform(), "runs": runs,
    })


def trials(root, data, images):
    """Recompute both clocks, all self-checks and every elapsed verdict."""
    require(len(data) == len(ORDER), "incomplete trial set")
    seen = set()
    results = {}
    for i, (name, run) in enumerate(zip(ORDER, data), 1):
        label = f"{i}-{name}"
        trial = root / label
        require(not trial.is_symlink() and run["reference"] == name and run["image"] == images[name],
                "wrong trial identity " + label)
        require(run["samples"] == SAMPLES and run["thread_cpu"] is True, "wrong trial parameters")
        result = timing.check(trial, run)
        raw = run["files"]["trials.csv"]
        require(raw not in seen, "duplicated trial file")
        seen.add(raw)
        results[label] = result
    return results


def replay(inputs, root, *, count=False):
    build = identity(inputs, count=count)
    data = json.loads((root / "manifest.json").read_bytes())
    require(type(data["format"]) is int and data["format"] == 1 and data["build"] == build
            and data["target"] == inputs["target"] == TARGET and type(data["workers"]) is int
            and data["workers"] == 1, "different release or target")
    images = {name: inputs["files"][name + "/measure"] for name in ORDER}
    runs = trials(root, data["runs"], images)
    failed = [label for label, result in runs.items() if not result["faster"]]
    return {"host": data["host"], "build": data["build"], "target": TARGET,
            "trials": runs, "missed": failed, "faster": not failed}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("pair", type=Path, help="the p4 directory from p4_build.py")
    p.add_argument("--count", action="store_true", help="select count-first (default grouped)")
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true", help="check only the pinned input files")
    mode.add_argument("--out", type=Path, help="run four trials in a new directory on Linux x86-64")
    mode.add_argument("--replay", type=Path, help="check saved results without executing the drivers")
    p.add_argument("--require-faster", action="store_true")
    args = p.parse_args()
    inputs = p4_build.check_bundle(args.pair, count=args.count)
    if args.check:
        if args.require_faster:
            p.error("--require-faster needs --out or --replay")
        print("Verified both Linux benchmark drivers and", len(inputs["exports"]), "linked functions")
        return
    if args.out:
        measure(args.pair, inputs, args.out, count=args.count)
    summary = replay(inputs, args.out or args.replay, count=args.count)
    print(json.dumps(summary, indent=2, sort_keys=True))
    if args.require_faster and not summary["faster"]:
        raise SystemExit(2)


if __name__ == "__main__":
    main()
