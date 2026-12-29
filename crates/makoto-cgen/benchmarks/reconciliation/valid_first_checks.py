#!/usr/bin/env python3
"""Measure or replay two complete valid-first comparisons with the deferred Rust loop.

Use --measure OUT --base DELTA_ARCHIVE --kernel GUARDED_C on Apple ARM64.
Use --replay OUT to inspect the saved data without running any archived program.
Add --repeat-archive OTHER to compare two studies and reject reused trial blocks.
The measurements are specific to these builds and input distributions.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess

import adaptive_checks
import delta
import delta_checks
import grouped_runs
import local_ref
import mixes
import paired_stats
import room_chain
import room_controls
from run import check_timing

require = mixes.require
SAMPLES = 120
SOURCE = "6283b15a9678ea0cdaafc0a45e186c4684b9f888f36d0835a155fc8ed1ddb0eb"
OBJECT = "c9d5efd4b40cd72439293ef7d0d5f2f58e0a92017427e7ebbd50ceef8199f8c9"
BODY = "c5933ac35ad5e54bf46adfb3937af27d4b5ddf22109d44f1760ce740cedd1644"
# Adapter expression, driver model and all sixteen calls in the delta harness.
HARNESS = "170fab9ad6d8ee93d3ba95ae72dbfbfad8afca3bdedf199b16d14288daa95cf9"
RUST = {
    "slices": "d07092d95bde233064534697b3c8a6bc82a7b72f69ad97850dc82b40a573d8b5",
    "chain": "949e9a7d7e59b9b3bd2fe6e822eed6f14ca171155d877eed94815813ab7d45eb",
}
DRIVERS = {
    "slices": "558543d5244f7b1804a7f2ad04bbc61366b630e91acc33246a056436497edb9d",
    "chain": "efd58cf6c62a1c7958d48506e005e1a535462fc51cf2ba24a41792c6837ecd45",
    "edge": "fa54d010d76805a50d26f346af163603709f7e18ba7babf8230c2d38b06f81b9",
    "threshold": "836f5d8947825d7bc3091cd9285cdf33a1565dfa8c2e16d916b3394b967b978b",
}
# The link UUID and symbol paths can differ across fresh builds. Pin the
# complete instruction section, including the callers outside the timed loop.
TEXT = {
    "slices": "f1c860bdc1b2e49dc0825a00687eb4a3d4e7fcdfbe8ab5fcbbb131111b0df90c",
    "chain": "afbc22f76c3d6fb979b6ac2600408756fa6f3a482e8e46dd4eab78f4db66f85e",
    "edge": "2078a84cb68d433bfb602a9b17e62797d2aa4ac7eb6d25de7298f16cb6f411af",
    "threshold": "1a3183237d62eca3978eb5a5ed97e13271f79a0f56dbaa2ae7197c114d3a6e69",
}


def inputs(name):
    expected = {**mixes.SOURCES, "kernel.c": SOURCE, "main.rs": DRIVERS[name]}
    if name == "threshold":
        expected["cases.rs"] = "e1ba79571e265c923374ed2bf492ccb0cd67fd69418f2ed9f77faa72ef0f8079"
    else:
        expected["selfcheck.rs"] = local_ref.DELTA
    return expected


def image(folder):
    name = folder.name
    expected = {**inputs(name), "kernel.o": OBJECT}
    require(room_chain.files(folder, expected) == expected, "changed benchmark inputs")
    exe = folder / "measure"
    linked = mixes.arm.Image(exe)
    start = linked.text.offset
    require(sha256(linked.data[start:start + linked.text.size]).hexdigest() == TEXT[name],
            "different linked instructions")
    require(sha256(mixes.arm.linked(exe)).hexdigest() == BODY, "different batch instructions")
    if name in RUST:
        require(grouped_runs.rust_body(exe) == RUST[name], "changed Rust loop")
    if name == "chain":
        model = json.dumps(room_chain.harness(exe), sort_keys=True).encode()
        require(sha256(model).hexdigest() == HARNESS, "changed adapter or timing calls")
    return room_chain.files(folder, ["measure"])["measure"]


def build(folder, base, kernel):
    name = folder.name
    folder.mkdir()
    files = {key: (base / key).read_bytes() for key in ("timing.rs", "oracles.rs")}
    if name == "threshold":
        files.update(delta_checks.inputs(base))
        del files["kernel.o"]
    else:
        files["selfcheck.rs"] = mixes.matching_reference(base, local_ref.DELTA)
        if name == "edge":
            shared, marker, _ = room_controls.driver(base).partition("    // Every row increments")
            require(marker, "changed boundary driver")
            files["main.rs"] = (shared + (mixes.HERE / "adaptive_checks.rs.in").read_text() + "\n").encode()
        else:
            files["main.rs"] = (mixes.HERE / ("mixes.rs" if name == "slices" else "main.rs")).read_bytes()
    files["kernel.c"] = kernel
    require({k: sha256(v).hexdigest() for k, v in files.items()} == inputs(name), "different sources")
    for key, data in files.items():
        (folder / key).write_bytes(data)
    for command in mixes.compile_commands(True):
        subprocess.run(command, cwd=folder, check=True)
    return image(folder)


def measure(root, base, kernel):
    mixes.check_inputs(base, delta.fixture(base))
    root.mkdir()
    first, repeat = (root / label for label in room_chain.RUNS)
    first.mkdir()
    repeat.mkdir()
    for name in DRIVERS:
        folder = (first if name in RUST else root) / name
        binary = build(folder, base, kernel)
        if name in RUST:
            # Copy once before collecting any timings. No prior run supplies executable code.
            shutil.copytree(folder, repeat / name)
        else:
            data = subprocess.check_output(["./measure"], cwd=folder)
            require(image(folder) == binary, "executable changed during boundary checks")
            (folder / ("checks.log" if name == "edge" else "snapshots.csv")).write_bytes(data)
    for study in (first, repeat):
        for folder in (study / "slices", study / "chain"):
            binary = image(folder)
            chain = folder.name == "chain"
            for label in room_chain.RUNS if chain else ("",):
                out = folder / label
                if chain:
                    out.mkdir()
                command = [folder.absolute() / "measure", str(SAMPLES)]
                if chain:
                    command.append("trials.csv")
                before = os.getloadavg()
                result = subprocess.run(command, cwd=out, stdout=subprocess.PIPE)
                after = os.getloadavg()
                require(result.returncode in ((0, 2) if chain else (0,)), "measurement failed")
                require(mixes.digest(folder / "measure") == binary, "timing binary changed")
                (out / "measurement.log").write_bytes(result.stdout)
                info = dict(format=1, samples=SAMPLES, thread_cpu=True, image=binary,
                            files=room_chain.files(out, ("trials.csv", "measurement.log")),
                            exit=result.returncode, load_before=before, load_after=after)
                mixes.write(out / "manifest.json", info)
                report = check_timing(out, info) if chain else mixes.summarize(out, SAMPLES)
                mixes.write(out / "report.json", report)


def replay(root, *, seen=None):
    if seen is None:
        seen = set()
    previous = len(seen)
    image(root / "edge")
    require((root / "edge/checks.log").read_bytes() == adaptive_checks.EXPECTED, "selector mismatch")
    image(root / "threshold")
    rows = list(delta_checks.expected())
    snapshots = delta_checks.HEADER + "\n" + "".join(",".join(map(str, row)) + "\n" for row in rows)
    require((root / "threshold/snapshots.csv").read_bytes() == snapshots.encode("ascii"),
            "wrong high-word boundary snapshots")
    reports, images = {}, {}
    for study in room_chain.RUNS:
        results = {}
        for name in RUST:
            folder = root / study / name
            binary = image(folder)
            require(images.setdefault(name, binary) == binary, "different repeat binary")
            for label in room_chain.RUNS if name == "chain" else ("",):
                out = folder / label
                info = grouped_runs.load(out)
                require(info["image"] == binary and info["thread_cpu"] is True
                        and info["samples"] == SAMPLES and info["format"] == 1
                        and info["files"] == room_chain.files(out, ("trials.csv", "measurement.log")),
                        "changed measurement")
                if name == "chain":
                    report = check_timing(out, info)
                    pairs = paired_stats.read_blocks(out / "trials.csv", SAMPLES, seen=seen)["chain"]
                    results["chain_" + label] = {
                        "wall": adaptive_checks.chain_stats([r[:2] for r in pairs]),
                        "cpu": adaptive_checks.chain_stats([r[2:] for r in pairs]),
                    }
                else:
                    require(info["exit"] == 0, "failed distribution run")
                    report = mixes.summarize(out, SAMPLES, seen=seen)
                    results.update(report)
                expected = (json.dumps(report, indent=2, allow_nan=False) + "\n").encode()
                require((out / "report.json").read_bytes() == expected, "changed report")
        missed = [key for key, r in results.items() if r["wall"]["wins"] <= SAMPLES // 2
                  or r["wall"]["paired_median"] >= 1]
        reports[study] = {"missed": missed, "tests": results}
    count = len(seen) - previous
    require(count == 18, "incomplete comparison")
    return dict(batch=BODY, images=images, samples=SAMPLES, unique_blocks=count,
                snapshots=len(rows), selector=adaptive_checks.EXPECTED.decode().strip(), runs=reports)


def ranges(tests):
    """Keep per-block estimates separate. Only wall time sets the comparison gate."""
    summary = {}
    for clock in ("wall", "cpu"):
        ratios = [test[clock]["paired_median"] for test in tests]
        wins = [test[clock]["wins"] for test in tests]
        summary[clock] = {"paired_median_range": [min(ratios), max(ratios)],
                          "win_count_range": [min(wins), max(wins)]}
    return summary


def compare(first, repeat):
    # Share the set across both archives. A copy under another path or label
    # must fail even with fresh manifests and recomputed per-run summaries.
    seen = set()
    archives = {"first": replay(first, seen=seen), "repeat": replay(repeat, seen=seen)}
    runs = [run for archive in archives.values() for run in archive["runs"].values()]
    workloads = [*mixes.MIXES, "chain_first", "chain_repeat"]
    require(len(seen) == 36 and all(list(run["tests"]) == workloads for run in runs),
            "incomplete two-archive comparison")
    tests = [test for run in runs for test in run["tests"].values()]
    return {
        "unique_blocks": len(seen),
        "pairs_per_block": SAMPLES,
        "wall_passes": len(tests) - sum(len(run["missed"]) for run in runs),
        "overall": ranges(tests),
        "workloads": {key: ranges([run["tests"][key] for run in runs]) for key in workloads},
        "archives": archives,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--replay", type=Path)
    action.add_argument("--measure", type=Path)
    parser.add_argument("--repeat-archive", type=Path, help="second archive for joint replay")
    parser.add_argument("--base", type=Path, help="original delta archive")
    parser.add_argument("--kernel", type=Path, help="guarded valid-first C file")
    args = parser.parse_args()
    if args.measure:
        if args.repeat_archive:
            parser.error("--repeat-archive requires --replay")
        if not args.base or not args.kernel:
            parser.error("--measure requires --base and --kernel")
        measure(args.measure, args.base, args.kernel.read_bytes())
    elif args.base or args.kernel:
        parser.error("replay reads the supplied archive only")
    result = (compare(args.replay, args.repeat_archive) if args.repeat_archive
              else replay(args.replay or args.measure))
    print(json.dumps(result, indent=2))
    if args.measure and any(run["missed"] for run in result["runs"].values()):
        raise SystemExit(2)


if __name__ == "__main__":
    main()
