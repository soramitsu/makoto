#!/usr/bin/env python3
"""Compare the grouped release with three successively matched Rust controls.

The primary archive is always built with the original independent oracle.
The Rust controls add the payment and capacity shortcuts, one writeback
per call, then the same subtraction-based conservation check. Each gets
a fresh boundary corpus, two distribution runs and two chained trials.
"""
import argparse
from dataclasses import replace
from hashlib import sha256
import json
from pathlib import Path

import local_ref
import mixes
import paired_stats
import room_chain
import room_controls
import driver
from run import check_timing

digest, require = mixes.digest, mixes.require
REFERENCES = {"headroom": mixes.HEADROOM, "local": local_ref.LOCAL,
              "difference": local_ref.DIFFERENCE}
# The references contain PC-relative branches. Keep separate pins for
# each linked harness even though the same Rust sources are used.
MIX_CODE = {
    "headroom": "69ad8d457ecf3f944f48fad66989570194571e6009d98cc797c576618e691a5a",
    "local": "c182392f5868af4db6a8fb21e91f6ef6da2b48b1d8fd89143151b0ba5d66d0dc",
    "difference": "c222f666953e0fc3086ea131c70b8528a0afb5bd7b31ace8589e3edf9a8e25b5",
}
CHAIN_CODE = {
    "headroom": "21b583deebea0b03dcd55571ed6679028a749aaecefcf97ead7c0fe104f3e746",
    "local": "cdcc9759a42a11b2c43fa5061519b49a6d984306f2c887d6a7ec3df07deb08b3",
    "difference": "62b8a16f3abf1e3a37fd6057e3c8a8ec51964e18cb207017fc1daf026895ed64",
    "original": "b919ab7a9690a8b2c6ec92021346835570839aa3378a3e300bb9321813117460",
}


def rust_body(path):
    image = mixes.arm.Image(path)
    start, raw = driver.unique(image, "_4main6corpus10ref_record")
    require(raw and len(raw) % 4 == 0 and
            not any(start - 8 < p < start + len(raw) for p in image.patches),
            "invalid Rust control body")
    return sha256(raw).hexdigest()


def load(folder):
    return json.loads((folder / "manifest.json").read_bytes())


def boundaries(base, folder, fixture, meta):
    info = load(folder)
    expected = {
        "main.rs": sha256(room_controls.driver(base).encode()).hexdigest(),
        "kernel.o": fixture.obj, "selfcheck.rs": fixture.reference,
        "oracles.rs": fixture.inputs["oracles.rs"], "timing.rs": fixture.inputs["timing.rs"],
        "results.log": sha256(room_controls.EXPECTED.encode()).hexdigest(),
        "measure": digest(folder / "measure"),
    }
    require(room_chain.files(folder, expected) == expected and info == {
        "files": expected, "baseline": fixture.image, "linked_sha256": fixture.body,
        "reference": mixes.SOURCES["selfcheck.rs"], "headroom": fixture.reference,
        "compiler": meta["versions"]["rustc"], "command": mixes.compile_commands(True)[1],
    }, "wrong boundary comparison")
    require(mixes.arm.linked(folder / "measure") == mixes.arm.linked(base / "measure"),
            "different boundary implementation")
    return digest(folder / "manifest.json")


def measure(base, folder):
    meta = load(base)
    fixture = mixes.grouped_fixture(base)
    body = mixes.check_inputs(base, fixture)
    check_timing(base, meta)
    folder.mkdir()
    root = folder / "comparisons"
    root.mkdir()
    (folder / "edges").mkdir()
    for name, control in REFERENCES.items():
        (root / name).mkdir()
        out = folder / "edges" / name
        out.mkdir()
        room_controls.run(base, fixture, out, reference=control)
    for trial in ("first", "repeat"):
        for name in REFERENCES if trial == "first" else reversed(REFERENCES):
            option = replace(fixture, reference=REFERENCES[name])
            mixes.measure(base, root / name / trial, meta["samples"], body, option)
    for name, control in REFERENCES.items():
        room_chain.check(base, root / name / "chain", True, fixture=replace(fixture, reference=control))


def check(base, folder, *, fixture=None, references=REFERENCES,
          mix_code=MIX_CODE, chain_code=CHAIN_CODE):
    meta = load(base)
    if fixture is None:
        fixture = mixes.grouped_fixture(base)
    body = mixes.check_inputs(base, fixture)
    primary = check_timing(base, meta)
    require(meta["thread_cpu"] is True and meta["samples"] % 4 == 0, "need both clocks and complete cycles")
    require(rust_body(base / "measure") == chain_code["original"], "changed primary Rust loop")
    missed = [] if primary["faster"] else ["primary"]
    seen = set()
    blocks = set()
    cpus = set()
    results = {}

    def register(path):
        value = digest(path / "trials.csv")
        require(value not in seen, "duplicate trial stream")
        seen.add(value)
        return value

    register(base)
    paired_stats.read_blocks(base / "trials.csv", meta["samples"], seen=blocks)
    for name, control in references.items():
        root = folder / "comparisons" / name
        candidate = replace(fixture, reference=control)
        mixes.check_inputs(base, candidate)
        boundary = boundaries(base, folder / "edges" / name, candidate, meta)
        comparisons = {}
        for trial in room_chain.RUNS:
            path = root / trial
            ratios, samples = mixes.replay(path, body, candidate, seen=blocks)
            spec = load(path)
            require(samples == meta["samples"] and spec["versions"] == meta["versions"]
                    and spec["platform"] == meta["platform"], "different timing environment")
            require(rust_body(path / "measure") == mix_code[name], "different Rust distribution loop")
            cpus.add(spec["cpu"])
            losses = mixes.slower_profiles(ratios, samples)
            missed.extend(f"{name}/{trial}/{mix}" for mix in losses)
            comparisons[trial] = {
                "manifest": digest(path / "manifest.json"), "trials": register(path),
                "load": [spec["load_before"][0], spec["load_after"][0]],
                "missed": losses, "ratios": ratios,
            }
        chain = root / "chain"
        chained = room_chain.check(base, chain, fixture=candidate, seen=blocks)
        cpus.add(chained["cpu"])
        require(rust_body(chain / "measure") == chain_code[name], "different Rust chain loop")
        for trial, row in chained["trials"].items():
            register(chain / trial)
            if not row["faster"]:
                missed.append(f"{name}/chain/{trial}")
        results[name] = {
            "reference": control, "boundaries": boundary, "distribution": comparisons,
            "rust_mix_body": mix_code[name], "rust_chain_body": chain_code[name],
            "chain_manifest": digest(chain / "manifest.json"), "chain": chained,
        }
    require(len(cpus) == 1, "inconsistent CPU model")
    return {"primary_manifest": digest(base / "manifest.json"), "batch_sha256": fixture.body,
            "cpu": cpus.pop(), "samples": meta["samples"], "primary": primary, "controls": results,
            "unique_streams": len(seen), "missed": missed, "faster": not missed}


def markdown(result, *, title="Grouped reconciliation results", references=REFERENCES):
    rows = [
        "# " + title,
        "",
        f"{result['cpu']} · {result['samples']} pairs per trial · "
        f"{result['unique_streams']} distinct trial files",
        "",
        "## One million rows in 16 chained calls",
        "",
        "Each entry gives the median paired Rust/Makoto speedup and the number of "
        "Makoto wins. Values **above 1** favor Makoto.",
        "",
        "| Rust control | Run | Elapsed | Thread CPU |",
        "| --- | --- | ---: | ---: |",
    ]

    def chain(name, run, data):
        def speed(clock):
            r = data[clock]["rust_columns"]
            return f"{r['median_paired_speedup']:.4f}× ({r['wins']})"
        rows.append(f"| {name} | {run} | {speed('wall')} | {speed('thread_cpu')} |")

    chain("original", "primary", result["primary"])
    for name in references:
        control = result["controls"][name]
        for run, data in control["chain"]["trials"].items():
            chain(name, run, data)

    rows.extend([
        "",
        "## Independent slices",
        "",
        "These entries give the median paired **time ratio** (Makoto/Rust) and wins. "
        "Values **below 1** favor Makoto. Each row resets the accumulator before each slice. "
        "MR and RM separate the elapsed medians according to which implementation ran first.",
        "",
    ])
    for name in references:
        control = result["controls"][name]
        rows.extend([
            "### " + name,
            "",
            "| Distribution | Run | Elapsed | Thread CPU | MR | RM |",
            "| --- | --- | ---: | ---: | ---: | ---: |",
        ])
        for label in mixes.MIXES:
            for trial, data in control["distribution"].items():
                ratios = data["ratios"][label]
                wall, cpu = ratios["wall"], ratios["cpu"]
                orders = wall["by_order"]
                rows.append(f"| {label} | {trial} | {wall['paired_median']:.4f} ({wall['wins']}) "
                            f"| {cpu['paired_median']:.4f} ({cpu['wins']}) "
                            f"| {orders['MR']:.4f} | {orders['RM']:.4f} |")
        rows.append("")
        for run, data in control["distribution"].items():
            before, after = data["load"]
            rows.append(f"- The {run} run began at a one-minute load average of {before:.1f} "
                        f"and finished at {after:.1f}.")
        rows.append("")
    rows.append("## Elapsed comparisons that missed the gate")
    rows.append("")
    rows.extend("- " + loss for loss in result["missed"])
    if not result["missed"]:
        rows.append("All comparisons passed.")
    return "\n".join(rows) + "\n"


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("primary", type=Path)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out", type=Path, help="measure in a new directory on Apple ARM64")
    mode.add_argument("--replay", type=Path, help="read data only, without executing the archive")
    p.add_argument("--require-faster", action="store_true")
    p.add_argument("--markdown", action="store_true", help="print paired results by run and order")
    args = p.parse_args()
    if args.out:
        measure(args.primary, args.out)
    summary = check(args.primary, args.out or args.replay)
    if args.markdown:
        print(markdown(summary), end="")
    else:
        print(json.dumps(summary, indent=2, sort_keys=True, allow_nan=False))
    if args.require_faster and not summary["faster"]:
        raise SystemExit(2)
