#!/usr/bin/env python3
"""Replay valid-first against the same selection and validation rules in safe Rust.

--replay STUDY checks the retained files without running any stored program.
Only the capacity block of the archived control changes. Both loops keep the
original fallback, the accepted-prefix checks and the same seven accumulator
fields. driver/study.sh --references valid-first makes a fresh comparison.
"""
import argparse
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path

import valid_first_checks as valid
from valid_first_checks import (adaptive_checks, delta_checks, grouped_runs, mixes,
                                paired_stats, require, room_chain, check_timing)

MATCHED = "f603fdbc75e29f8aee87b1c8f0a1b75d2d1ae51803971ccd1769c54d4ef1b2cd"
RUST = {
    "chain": "60d891ac91b8af43571304bedf81785d95ad31af02f277c0f9258e43d7fccd9d",
    "slices": "853df2d5a4bd070598f52abaf04ca9dfbe434d725bd5b3ed745f08251b731686",
}
TEXT = {
    "chain": "6de0ae5fdb06908c4d3ae4ad9a4d1601e424a7ef2df2fd3e5253e4cde93951ca",
    "slices": "33d3f6b5d9b5f98268b70c3684ef5b41df6e47cfe9d6b7b5901290793c6e8022",
    "edge": "bdcc1d41ef01d552ed7533951be9a9b81738a190407d6fec409b7beef8da4823",
    "threshold": "1e93c70a4654189b91d6e2330a88946cbd85cde883696fa8089a5018b378b789",
}


@dataclass(frozen=True)
class Build:
    source: str
    obj: str
    # A local helper call can have a different displacement in each
    # executable. For those builds require the digest of this driver.
    batch: str | dict[str, str]
    rust: dict
    text: dict


ORIGINAL = Build(valid.SOURCE, valid.OBJECT, valid.BODY, RUST, TEXT)


def inputs(name, build=ORIGINAL):
    return {**valid.inputs(name), "selfcheck.rs": MATCHED, "kernel.c": build.source, "kernel.o": build.obj}


def image(folder, build=ORIGINAL):
    name = folder.name
    expected = inputs(name, build)
    require(room_chain.files(folder, expected) == expected, "changed comparison inputs")
    exe = folder / "measure"
    linked = mixes.arm.Image(exe)
    start = linked.text.offset
    require(sha256(linked.data[start:start + linked.text.size]).hexdigest() == build.text[name],
            "different linked instructions")
    batch = build.batch[name] if isinstance(build.batch, dict) else build.batch
    require(sha256(mixes.arm.linked(exe)).hexdigest() == batch, "different Makoto batch")
    if name in RUST:
        require(grouped_runs.rust_body(exe) == build.rust[name], "different Rust control")
    if name == "chain":
        model = json.dumps(room_chain.harness(exe), sort_keys=True).encode()
        require(sha256(model).hexdigest() == valid.HARNESS, "different timed call sites")
    return room_chain.files(folder, ["measure"])["measure"]


def boundaries(root, build=ORIGINAL):
    image(root / "edge", build)
    require((root / "edge/checks.log").read_bytes() == adaptive_checks.EXPECTED,
            "changed selector checks")
    image(root / "threshold", build)
    rows = list(delta_checks.expected())
    snapshots = delta_checks.HEADER + "\n" + "".join(",".join(map(str, row)) + "\n" for row in rows)
    require((root / "threshold/snapshots.csv").read_bytes() == snapshots.encode("ascii"),
            "wrong integer totals")
    return {"selector": adaptive_checks.EXPECTED.decode().strip(), "snapshots": len(rows)}


def replay(root, build=ORIGINAL, *, seen=None, samples=valid.SAMPLES, blocks=None):
    """Optionally return the validated clock tuples keyed by (run, workload)."""
    if seen is None:
        seen = set()
    initial = len(seen)
    checks = boundaries(root, build)
    images = {name: image(root / name, build) for name in RUST}
    reports, checked = {}, {}
    for run in room_chain.RUNS:
        results, clocks = {}, {}
        for label in ("slices", "chain_first", "chain_repeat"):
            folder = root / run / label
            info = grouped_runs.load(folder)
            name = "slices" if label == "slices" else "chain"
            require(type(info["format"]) is int and info["format"] == 1
                    and type(info["samples"]) is int and info["samples"] == samples
                    and type(info["exit"]) is int
                    and info["thread_cpu"] is True and info["image"] == images[name]
                    and info["files"] == room_chain.files(folder, ("trials.csv", "measurement.log")),
                    "changed measurement")
            digest = info["files"]["trials.csv"]
            if name == "slices":
                require(info["exit"] == 0, "failed distribution run")
                report = mixes.summarize(folder, samples, seen=seen, expected_sha256=digest, blocks=clocks)
                results.update(report)
            else:
                report = check_timing(folder, info)
                pairs = paired_stats.read_blocks(folder / "trials.csv", samples, seen=seen,
                                                  expected_sha256=digest)["chain"]
                clocks[label] = pairs
                results[label] = {"wall": adaptive_checks.chain_stats([row[:2] for row in pairs]),
                                  "cpu": adaptive_checks.chain_stats([row[2:] for row in pairs])}
            expected = (json.dumps(report, indent=2, allow_nan=False) + "\n").encode()
            require((folder / "report.json").read_bytes() == expected, "changed report")
        missed = [name for name, r in results.items() if r["wall"]["wins"] <= samples // 2
                  or r["wall"]["paired_median"] >= 1]
        reports[run] = {"missed": missed, "tests": results}
        checked.update({(run, name): block for name, block in clocks.items()})
    count = len(seen) - initial
    require(count == len(checked) == 18, "incomplete matched comparison")
    if blocks is not None:
        blocks.update(checked)
    return dict(batch=build.batch, rust_source=MATCHED, rust_loops=build.rust, images=images,
                samples=samples, unique_blocks=count,
                wall_passes=count - sum(len(r["missed"]) for r in reports.values()),
                checks=checks, runs=reports)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", type=Path, required=True)
    args = parser.parse_args()
    print(json.dumps(replay(args.replay), indent=2))


if __name__ == "__main__":
    main()
