#!/usr/bin/env python3
"""Check a fixed prefix of the third deferred-maintenance campaign as data.

Use --previous for the verified 7f2d9dfc-delta-arm archive. A prefix ends
after one complete harness stage and must contain every preceding stage.
Its declared scope is mandatory. No gate is imputed for an absent case.
"""
import argparse
from dataclasses import replace
from functools import lru_cache
import json
from math import isfinite
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

if __package__:
    from . import deferred_timing as timing, verify, trajectory
else:
    import deferred_timing as timing
    import verify
    import trajectory

require, digest, rejects = timing.require, timing.mixes.digest, timing.rejects
runs = timing.delta_runs
PRIOR = "a22e9c974ddf4d2d635b73d3ed9b866c43c434b800a91c06c02d8055a691b334"
CHECKER = "reconciliation/caller_checks"
STAGES = ("matched-first", "per-row-first", "per-row-repeat", "slices", "matched-chain", "chains")


def repeatability(root):
    """Read the three studies with the independent integer-clock checker."""
    args = ["--archive", root]
    return json.loads(trajectory.run_checker("reconciliation/caller_consistency", args, ()))


def clocks(path, chain):
    mode = "--chain" if chain else "--slices"
    data = trajectory.run_checker("reconciliation/caller_consistency", [mode, path], ())
    return {name: tuple(map(tuple, rows)) for name, rows in json.loads(data).items()}


def summary(block):
    return json.loads(trajectory.run_checker(
        "reconciliation/caller_consistency", ["--summary"], [trajectory.canonical(block)]))


@lru_cache(maxsize=len(STAGES))
def _scope(scope):
    harness = {"references": list(runs.REFERENCES), "sources": list(timing.mixes.SOURCES),
               "files": timing.mixes.FILES, "runs": runs.room_chain.RUNS}
    return json.loads(trajectory.run_checker(CHECKER, ["scope", scope], [trajectory.encoded(harness)]))


def stages(scope):
    return list(map(tuple, _scope(scope)["stages"]))


def folders(scope):
    return list(_scope(scope)["folders"])


def declaration(scope):
    return _scope(scope)["declaration"].encode()


def _inventory(root, scope):
    expected = set(_scope(scope)["files"])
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
    runs.check_timing(base, meta)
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


def controls(previous, campaign, scope):
    """Exercise the campaign reader on a private copy, including path checks."""
    _inventory(campaign, scope)
    tested = []
    with TemporaryDirectory(prefix="caller-clock-") as scratch:
        root = shutil.copytree(campaign, Path(scratch) / "copy")
        stage = root / "study/comparisons/delta/first"
        manifest, trial = stage / "manifest.json", stage / "trials.csv"
        changed, short = json.loads(trajectory.run_checker(CHECKER, ["prefix", manifest, trial], ()))
        other = "slices" if scope != "slices" else "matched-first"
        with rejects(tested, "wrong scope", "timing files disagree"):
            _inventory(root, other)
        with rejects(tested, "unknown scope", "unknown timing scope"):
            _inventory(root, "custom")
        with verify.edited(root / "scope.json", declaration(other)), rejects(tested, "relabeled", "changed timing"):
            _inventory(root, scope)
        with verify.edited(manifest, changed.encode()), rejects(tested, "manifest", "noncanonical"):
            _inventory(root, scope)
        extra = root / "extra.csv"
        extra.write_bytes(trial.read_bytes())
        with rejects(tested, "undeclared", "timing files disagree"):
            _inventory(root, scope)
        extra.unlink()
        extra.symlink_to(trial)
        with rejects(tested, "indirect", "indirect timing input"):
            _inventory(root, scope)
        extra.unlink()
        with verify.edited(trial, short.encode()), rejects(tested, "short", "incomplete or repeated clocks"):
            timing._trials(stage, set())
        seen = set()
        timing._trials(previous / "validation/delta-run", seen)
        _history(previous, seen)
        repeat = previous / "retest/study/comparisons/delta/first/trials.csv"
        with verify.edited(trial, repeat.read_bytes()), rejects(tested, "prior clocks", "incomplete or repeated clocks"):
            timing._trials(stage, seen)
        trial.unlink()
        with rejects(tested, "omitted", "timing files disagree"):
            _inventory(root, scope)
    return tested


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--previous", type=Path, required=True)
    parser.add_argument("--campaign", type=Path, required=True)
    parser.add_argument("--scope", choices=STAGES, required=True)
    parser.add_argument("--controls", action="store_true", help="run timing mutation checks")
    args = parser.parse_args()
    run = controls if args.controls else check
    print(json.dumps(run(args.previous, args.campaign, args.scope), sort_keys=True, indent=2, allow_nan=False))
