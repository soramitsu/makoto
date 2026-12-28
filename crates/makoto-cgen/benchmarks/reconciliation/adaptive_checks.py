#!/usr/bin/env python3
"""Check the kind selector and replay the two compiled adaptive loops on Apple ARM64."""
import argparse
from dataclasses import replace
from hashlib import sha256
import json
from pathlib import Path
from statistics import median
import subprocess

import adaptive
import delta
import delta_checks
import delta_runs
import grouped_runs
import local_ref
import mixes
import paired_stats
import room_chain
import room_controls
from run import check_timing
import verify

require = mixes.require
ORIGINAL = mixes.Fixture(
    "b0d79d7edddc0381530670f2cb4e07c90fc25eda1e48df341ae270665620f1af",
    "425008e7eef01b44a960eae0d545f7a505116dd49c0d6543f5fe863bcea687be",
    "b2d62bfa628084d23e615bc08874a09f99018aab9abc3c8a5853b52ab8f99426",
    "7690da7957b79fb8fb9c0358e976257738b82c6fe8764b34af443ab681ecfe71",
)
GUARDED = replace(ORIGINAL,
    source="1977f816b0b0f93f99d4c1e0899483ab567b64e3688f2b44d26079c0078b4468",
    obj="714ec264e2ae60fb3a712f49dd7382d878cbe57a965378100971edafa3269bd4",
    body="11f2ab8bf5d8b3e06aee609b7ccefc01f9f9307f8c274ab1b715f56f5a94c8bc",
)
# The reference contains eight calls to Rust's slice_index_fail. Link offsets
# depend on the size of the preceding batch. Pin the full words for each link.
CONTROLS = {
    ORIGINAL.body: ("bd4c60dc2a6704c4ecae710d03cbb4b98ea4de311dd3e9730d8a2064651a77ea",
                    "047a32ad9a481d5b259f9a7922d4fabeeeb3b4c5bbc62727203cb1dac1259bf5"),
    GUARDED.body: ("47f8f5a677070000b38b7ca82bf4df54f617d5f613d7c54e3768a98cf38b074a",
                   "4e4fd070af67c9b71e6fdc50f3cbbdf1acab5d13e651edac1f0a2b9a03ee717d"),
    "61b09af387cde41e7e63abfae5aa5bdc12e86409abc4313c2f09a13fead815c2":
        (delta_runs.MIX_CODE["delta"], delta_runs.CHAIN_CODE["delta"]),
}
EXPECTED = b"1960 batches, 8347920 accepted rows, outcomes 0..6 [680, 640, 164, 156, 0, 0, 320]\n"


def primary(base):
    for name, digest in adaptive.SOURCES.items():
        require(mixes.digest(base / "package" / name) == digest, "different release source " + name)
    fixture = replace(ORIGINAL, image=mixes.digest(base / "measure"))
    mixes.check_inputs(base, fixture)
    check_timing(base, grouped_runs.load(base))
    return fixture


def check_frames(path, size):
    """Require a whole-image match, even when the stack instructions are intact."""
    raw = mixes.arm.linked(path)
    require(mixes.arm.batch_frame(raw) == size, "unexpected private stack bound")
    for i in range(0, len(raw), 4):
        changed = bytearray(raw)
        changed[i] ^= 1
        try:
            mixes.arm.batch_frame(changed)
        except ValueError:
            continue
        raise ValueError(f"accepted changed adaptive instruction {i // 4}")
    return len(raw) // 4


def selector(base, out, kernel):
    """Rebuild the edge harness with a pinned C input, never run archived binaries."""
    primary(base)
    fixture = ORIGINAL if kernel is None else GUARDED
    raw = (kernel or base / "kernel.c").read_bytes()
    require(sha256(raw).hexdigest() == fixture.source, "unexpected C input")
    shared, marker, _ = room_controls.driver(base).partition("    // Every row increments")
    require(marker, "changed shared boundary driver")
    out.mkdir()
    (out / "kernel.c").write_bytes(raw)
    (out / "main.rs").write_text(shared + (mixes.HERE / "adaptive_checks.rs.in").read_text() + "\n")
    (out / "selfcheck.rs").write_bytes(mixes.matching_reference(base, local_ref.DELTA))
    for name in ("timing.rs", "oracles.rs"):
        (out / name).write_bytes((base / name).read_bytes())
    cc, rustc = mixes.compile_commands(True)
    subprocess.run(cc, cwd=out, check=True)
    require(mixes.digest(out / "kernel.o") == fixture.obj, "changed batch object")
    subprocess.run(rustc, cwd=out, check=True)
    require(sha256(mixes.arm.linked(out / "measure")).hexdigest() == fixture.body,
            "different linked batch")
    transcript = subprocess.check_output(["./measure"], cwd=out)
    require(transcript == EXPECTED, "selector coverage changed")
    (out / "checks.log").write_bytes(transcript)
    print(transcript.decode(), end="")


def chain_stats(pairs):
    # Each chain cycle rotates three arms through six positions. The two-arm
    # slice schedule would associate samples with the wrong execution order.
    orders = paired_stats.CHAIN
    require(pairs and len(pairs) % len(orders) == 0, "incomplete chain cycle")
    report = mixes.stats(pairs)
    report["by_order"] = {
        order: median(m / r for m, r in pairs[index::len(orders)])
        for index, order in enumerate(orders)
    }
    return report


def replay(base, slices, chain, fixture, seen):
    """Read all nine tests. Keep the wall-time majority rule for each input."""
    control = replace(fixture, reference=local_ref.DELTA)
    for folder, source, expected in zip((slices, chain), ("mixes.rs", "main.rs"),
                                        CONTROLS[fixture.body], strict=True):
        image = folder / "measure"
        inputs = {**control.inputs, "main.rs": mixes.digest(mixes.HERE / source)}
        require(room_chain.files(folder, inputs) == inputs, "changed build inputs")
        require(grouped_runs.rust_body(image) == expected, "changed Rust loop")
        require(sha256(mixes.arm.linked(image)).hexdigest() == fixture.body, "changed batch")
    require(room_chain.harness(chain / "measure") == room_chain.harness(base / "measure"),
            "different adapter or timing calls")
    if fixture.body == ORIGINAL.body:
        mixes.replay(slices, mixes.arm.linked(base / "measure"), control)
        room_chain.check(base, chain, fixture=control)
    else:
        info = grouped_runs.load(slices)
        require(info["image"] == mixes.digest(slices / "measure") and info["exit"] == 0
                and info["samples"] == 120 and info["thread_cpu"] is True
                and info["files"] == room_chain.files(slices, ("trials.csv", "measurement.log")),
                "changed slice run")
    summary = mixes.summarize(slices, 120)
    require(json.loads((slices / "report.json").read_bytes()) == summary, "changed slice report")
    reports = {}
    for folder in (slices, chain / "first", chain / "repeat"):
        if folder != slices:
            info = grouped_runs.load(folder)
            require(info["image"] == mixes.digest(chain / "measure") and info["thread_cpu"] is True,
                    "different timing executable")
            check_timing(folder, info)
        blocks = paired_stats.read_blocks(folder / "trials.csv", 120, seen=seen)
        for name, block in blocks.items():
            label = folder.name if name == "chain" else name
            summarize = chain_stats if name == "chain" else mixes.stats
            reports[label] = {"wall": summarize([row[:2] for row in block]),
                              "cpu": summarize([row[2:] for row in block])}
    missed = [k for k, v in reports.items() if v["wall"]["wins"] <= 60
              or v["wall"]["paired_median"] >= 1]
    return {"missed": missed, "tests": reports}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("base", type=Path, help="adaptive primary archive")
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--selector", type=Path, help="new directory for boundary checks")
    mode.add_argument("--replay", type=Path, help="root of the two comparison archives")
    p.add_argument("--guarded-c", type=Path, help="test guarded code instead of frozen C")
    args = p.parse_args()
    if args.selector:
        selector(args.base, args.selector, args.guarded_c)
        return
    if args.guarded_c:
        p.error("--guarded-c requires --selector")
    root = args.replay
    fixture = primary(args.base)
    for folder, expected, digest in [
        (args.base, 1959, "fc071266e974efbaa63b8dd5e99bf826fc81d92418d118a7b2dd68c98601cee5"),
        (root / "base", 1796, "e0676329e6faa0ad46b6b46fbca14def0bcfb84dfa90a65da9e36da843bf061d"),
    ]:
        require(mixes.digest(folder / "manifest.json") == digest, "different primary archive")
        verify.inputs(folder, root / "tools", expected_obligations=expected)
    seen = set()
    paired_stats.read_blocks(args.base / "trials.csv", 120, seen=seen)
    paired_stats.read_blocks(root / "base/trials.csv", 120, seen=seen)
    frozen = root / "adaptive-matched"
    current = replace(delta.fixture(root / "base"),
                      source="496311317c01b8d2b1334aad373404b3e76915a9511a3a86f8133e468d1401b0")
    report = {
        "delta": replay(root / "base", root / "delta-current-slices", root / "delta-current-chain",
                        current, seen),
        "before": replay(args.base, frozen / "slices", frozen / "chain", fixture, seen),
        "guarded": replay(args.base, root / "faster-slices", root / "faster-chain", GUARDED, seen),
        "rejected_frame_changes": [check_frames(args.base / "measure", 672),
                                   check_frames(root / "faster-chain/measure", 560)],
        "threshold": delta_checks.replay(args.base, fixture, root / "adaptive-threshold"),
    }
    for name, kernel in (("faster", GUARDED), ("delta-current", current)):
        folder = root / (name + "-threshold")
        require(sha256(mixes.arm.linked(folder / "measure")).hexdigest() == kernel.body
                and mixes.digest(folder / "kernel.o") == kernel.obj, "changed snapshot kernel")
        require((root / "adaptive-threshold/snapshots.csv").read_bytes()
                == (folder / "snapshots.csv").read_bytes(), "changed guarded snapshots")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
