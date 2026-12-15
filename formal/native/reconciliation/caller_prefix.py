#!/usr/bin/env python3
"""Check a fixed prefix of the third deferred-maintenance campaign as data.

Use --previous for the verified 7f2d9dfc-delta-arm archive. A prefix ends
after one complete harness stage and must contain every preceding stage.
Its declared scope is mandatory. No gate is imputed for an absent case.
"""
import argparse
from dataclasses import replace
import json
from math import isfinite
from pathlib import Path

if __package__:
    from . import deferred_timing as timing
else:
    import deferred_timing as timing

require, digest = timing.require, timing.mixes.digest
runs = timing.delta_runs
PRIOR = "a22e9c974ddf4d2d635b73d3ed9b866c43c434b800a91c06c02d8055a691b334"
# delta_runs.measure alternates the control order on the second pass.
STAGES = {
    "matched-first": ("delta", "first"),
    "per-row-first": ("difference", "first"),
    "per-row-repeat": ("difference", "repeat"),
    "slices": ("delta", "repeat"),
    "matched-chain": ("delta", "chain"),
    "chains": ("difference", "chain"),
}


def stages(scope):
    require(scope in STAGES, "unknown timing scope")
    return list(STAGES.values())[:list(STAGES).index(scope) + 1]


def folders(scope):
    return ["study/edges/" + key for key in runs.REFERENCES] + [
        f"study/comparisons/{key}/{step}" for key, step in stages(scope)
    ]


def declaration(scope):
    return (json.dumps({"version": 1, "scope": scope, "folders": folders(scope)}, indent=2) + "\n").encode()


def _inventory(root, scope):
    expected = {"host-before.log", "scope.json"}
    if scope == "chains":
        expected.update(("host-after.log", "study.json", "study.md"))
    for folder in folders(scope):
        if folder.startswith("study/edges/"):
            names = "kernel.o main.rs measure oracles.rs results.log selfcheck.rs timing.rs".split()
        elif folder.endswith("/chain"):
            names = ["kernel.o", "main.rs", "measure", *timing.mixes.SOURCES]
            names += [f"{label}/{filename}" for label in runs.room_chain.RUNS
                      for filename in ("manifest.json", "measurement.log", "trials.csv")]
        else:
            names = timing.mixes.FILES
        expected.update(folder + "/" + name for name in [*names, "manifest.json"])
    dirs = {parent.as_posix() for item in expected for parent in Path(item).parents if parent != Path(".")}
    require(root.is_dir() and not root.is_symlink(), "indirect campaign")
    actual, found = set(), set()
    for path in root.rglob("*"):
        require(not path.is_symlink() and (path.is_file() or path.is_dir()), "indirect timing input")
        (found if path.is_dir() else actual).add(path.relative_to(root).as_posix())
    require(actual == expected and found == dirs, "timing files disagree with declared scope")
    require((root / "scope.json").read_bytes() == declaration(scope), "changed timing declaration")
    for filename in expected:
        if filename.endswith("/manifest.json"):
            raw = (root / filename).read_bytes()
            require(raw == (json.dumps(json.loads(raw), indent=2, allow_nan=False) + "\n").encode(),
                    "noncanonical manifest " + filename)


def _history(previous, seen):
    path = previous / "comparison.json"
    require(digest(path) == PRIOR, "changed previous comparison")
    earlier = json.loads(path.read_bytes())
    require(earlier["previous"]["cpu"] == earlier["campaign"]["cpu"], "different processors")
    for root, tag in (("validation", "previous"), ("retest", "campaign")):
        for key, expected in earlier[tag]["streams"].items():
            if key.startswith("hold-"):
                folder = previous / root / key
            else:
                control, trial, kind = key.split("/")
                folder = previous / root / "study/comparisons" / control
                if kind == "chain":
                    folder /= "chain"
                folder /= trial
            require(digest(folder / "trials.csv") == expected, "changed previous clocks")
            timing._trials(folder, seen)
    require(len(seen) == 125, "incomplete previous comparison")
    return earlier["campaign"]["cpu"]


def check(previous: Path, campaign: Path, scope: str) -> dict:
    _inventory(campaign, scope)
    base = previous / "validation/delta-run"
    manifest = digest(base / "manifest.json")
    require(manifest == timing.delta_verify.MANIFESTS["delta-run"], "changed primary manifest")
    meta = runs.grouped_runs.load(base)
    runs.timing.check(base, meta)
    require(meta["thread_cpu"] is True and meta["samples"] == timing.PAIRS, "changed primary samples")
    seen = set()
    require(list(timing._trials(base, seen)) == [("chain", None)], "different primary trials")
    cpu = _history(previous, seen)
    fixture = timing.delta.fixture(base)
    body = timing.mixes.check_inputs(base, fixture)
    edges, streams, loads, cases = {}, {}, {}, {key: {} for key in runs.REFERENCES}
    for key, ref in runs.REFERENCES.items():
        option = replace(fixture, reference=ref)
        timing.mixes.check_inputs(base, option)
        edges[key] = runs.grouped_runs.boundaries(base, campaign / "study/edges" / key, option, meta)
    for key, step in stages(scope):
        option = replace(fixture, reference=runs.REFERENCES[key])
        folder = campaign / "study/comparisons" / key / step
        chain = step == "chain"
        if chain:
            result = runs.room_chain.check(base, folder, fixture=option)
            require(result["cpu"] == cpu, "different chain processor")
        else:
            data = runs.grouped_runs.load(folder)
            ratios, samples = timing.mixes.replay(folder, body, option)
            require(samples == timing.PAIRS and data["cpu"] == cpu and data["versions"] == meta["versions"]
                    and data["platform"] == meta["platform"], "different slice environment")
            missed = timing.mixes.slower_profiles(ratios, samples)
        target = runs.CHAIN_CODE if chain else runs.MIX_CODE
        require(runs.grouped_runs.rust_body(folder / "measure") == target[key], "different Rust control")
        for label in (runs.room_chain.RUNS if chain else (step,)):
            path = folder / label if chain else folder
            slug = f"{key}/{label}/" + ("chain" if chain else "slices")
            loads[slug] = (result["trials"][label]["load"] if chain
                           else [data["load_before"][0], data["load_after"][0]])
            streams[slug] = digest(path / "trials.csv")
            observed = timing._trials(path, seen)
            for mix, detail in runs.paired_stats.analyze(path / "trials.csv", timing.PAIRS).items():
                case = timing._case(observed.pop((mix, None)), detail)
                gate = result["trials"][label]["faster"] if chain else mix not in missed
                require(case["wall"]["passed"] == gate, "timing gate mismatch")
                cases[key][f"{label}/{mix}"] = case
            require(not observed, "unexpected clocks")
    if scope == "chains":
        timing._tables(campaign, "study", runs.check(base, campaign / "study"), runs.markdown)
    expected = sum(2 if stage == "chain" else 7 for _, stage in stages(scope))
    require(len(seen) == 125 + expected and sum(map(len, cases.values())) == expected,
            "incomplete clock blocks")
    readings = [v for pair in loads.values() for v in pair]
    require(all(type(v) in (float, int) and isfinite(v) and v >= 0 for v in readings), "bad host load")
    summary = {}
    for key, batch in cases.items():
        if not batch:
            continue
        info = {"pairs": len(batch) * timing.PAIRS, "cases": len(batch),
                "over_twice_cpu": sum(r["over_twice_cpu"] for r in batch.values())}
        for clock in ("wall", "cpu"):
            failed = sorted(name for name, r in batch.items() if not r[clock]["passed"])
            info[clock] = {"passed": len(batch) - len(failed), "missed": failed,
                           "interval_above_one": sum(r[clock]["interval95"][0] > 1 for r in batch.values())}
        summary[key] = info
    return {"scope": scope, "complete_campaign": False, "primary_manifest": manifest,
            "cpu": cpu, "load_range": [min(readings), max(readings)], "loads": loads,
            "streams": streams, "boundaries": edges, "controls": summary, "cases": cases,
            "new_pairs": expected * timing.PAIRS, "pairs_including_previous": len(seen) * timing.PAIRS}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--previous", type=Path, required=True)
    parser.add_argument("--campaign", type=Path, required=True)
    parser.add_argument("--scope", choices=STAGES, required=True)
    args = parser.parse_args()
    print(json.dumps(check(args.previous, args.campaign, args.scope), sort_keys=True, indent=2, allow_nan=False))
