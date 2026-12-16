#!/usr/bin/env python3
"""Compare all four deferred studies from raw clocks, without executing artifacts.

--previous is the verified 7f2d9dfc-delta-caller directory. --campaign is
a new full study. The common and full summaries overlap. The third study
did not measure the 15 extra seed workloads per control.
"""
import argparse
import json
from pathlib import Path

if __package__:
    from . import caller_consistency as exact, caller_prefix as prefix
else:
    import caller_consistency as exact
    import caller_prefix as prefix

timing = prefix.timing
require, digest = timing.require, timing.mixes.digest
THIRD = "efa87a117b75a556be37597fd7648963670791d14f33f25422e2ae845ea0ca7a"
STUDIES = (*exact.STUDIES, "full")
FULL = tuple(name for name in STUDIES if name != "chains")
CONTROLS = ("delta", "difference")
COMMON = tuple(label + "/" + mix for label in ("first", "repeat") for mix in (*exact.MIXES, "chain"))


def _pinned(path, expected):
    require(path.is_file() and not path.is_symlink() and digest(path) == expected,
            "changed timing evidence " + path.name)
    return json.loads(path.read_bytes())


def _inventory(campaign):
    expected = {"host-before.log", "host-after.log"}
    for folder in ("study", "hold-delta", "hold-difference"):
        expected.update((folder, folder + ".json", folder + ".md"))
    require(campaign.is_dir() and not campaign.is_symlink(), "indirect campaign")
    require({p.name for p in campaign.iterdir()} == expected, "unexpected full study inventory")
    for path in campaign.rglob("*"):
        require(not path.is_symlink() and (path.is_dir() or path.is_file()), "indirect timing input")
    for key in ("before", "after"):
        require((campaign / f"host-{key}.log").is_file(), "missing host log")


def _case(block, chain):
    """Exact gate and wins, with the benchmark's position-adjusted diagnostics."""
    require(len(block) == exact.SAMPLES and all(min(row) > 0 for row in block), "bad timing block")
    result = exact.summary(block)
    order = list(exact.CHAIN if chain else exact.SLICES)
    for i, clock in ((0, "wall"), (2, "cpu")):
        estimate = prefix.runs.paired_stats.estimate([r[i + 1] / r[i] for r in block], order)
        result[clock].update(order_adjusted=estimate["balanced"], interval95=estimate["interval95"])
    return result


def _read(root, complete, seen):
    """Reconstruct each case from clock tuples with its measured name and seed."""
    streams = {}
    cases = {}
    for key in CONTROLS:
        folder = root / "study/comparisons" / key
        results = {}
        for label in ("first", "repeat"):
            for chain in (False, True):
                path = (folder / "chain" if chain else folder) / label / "trials.csv"
                require(not path.is_symlink(), "indirect trial file")
                streams[key + "/" + label + ("/chain" if chain else "/slices")] = digest(path)
                for mix, block in exact.clocks(path, chain).items():
                    # Compare the integer clock tuples without any distribution,
                    # seed or arm labels. Repackaging an old block still fails.
                    require(block not in seen, "repeated timing block")
                    seen.add(block)
                    results[label + "/" + mix] = _case(block, chain)
        if complete:
            name = "hold-" + key
            path = root / name / "trials.csv"
            require(not path.is_symlink(), "indirect trial file")
            streams[name] = digest(path)
            groups = timing._trials(root / name, seen)
            require(list(groups) == [(mix, str(seed)) for mix, _, seed in timing.seed_timing.cases()],
                    "wrong holdout seeds")
            for (mix, seed), block in groups.items():
                results[f"seed-{seed}/{mix}"] = _case(block, False)
        require(len(results) == (31 if complete else 16), "incomplete workload list")
        cases[key] = results
    return cases, streams


def _validated(root, report, complete, seen):
    cases, streams = _read(root, complete, seen)
    require(streams == report["streams"], "changed clock files")
    for key in CONTROLS:
        require(_summary(cases[key]) == report["controls"][key], "inconsistent " + key + " timing summary")
    return cases


def _summary(cases):
    result = {"pairs": exact.SAMPLES * len(cases), "cases": len(cases),
              "over_twice_cpu": sum(case["over_twice_cpu"] for case in cases.values())}
    for clock in ("wall", "cpu"):
        missed = sorted(k for k, case in cases.items() if not case[clock]["passed"])
        result[clock] = {"missed": missed, "passed": len(cases) - len(missed),
                         "interval_above_one": sum(case[clock]["interval95"][0] > 1
                                                   for case in cases.values())}
    return result


def _compare(cases, studies, names):
    reports = {label: _summary({k: cases[k][label] for k in names}) for label in studies}
    result = {"cases": len(names), "pairs": exact.SAMPLES * len(names) * len(studies), "studies": reports}
    for clock in ("wall", "cpu"):
        missed = sorted({key for r in reports.values() for key in r[clock]["missed"]})
        result[clock] = {"passed_every_time": len(names) - len(missed), "missed_at_least_once": missed}
    return result


def _history(previous):
    arm = _pinned(previous / "arm/comparison.json", prefix.PRIOR)
    third = _pinned(previous / "comparison.json", THIRD)
    base = previous / "arm/validation/delta-run"
    manifest = timing.delta_verify.MANIFESTS["delta-run"]
    meta = _pinned(base / "manifest.json", manifest)
    require(arm["primary_manifest"] == third["primary_manifest"] == manifest, "different primary")
    require(digest(base / "trials.csv") == meta["files"]["trials.csv"], "changed primary clocks")
    seen = {exact.clocks(base / "trials.csv", True)["chain"]}
    reports = {"arm/validation": arm["previous"], "arm/retest": arm["campaign"],
               "chains": {k: third[k] for k in ("cpu", "controls", "streams", "load_range", "loads")}}
    raw = {label: _validated(previous / label, report, label in FULL, seen) for label, report in reports.items()}
    require(len(seen) == 157, "wrong number of previous timing blocks")
    return base, reports, raw, seen


def check(previous: Path, campaign: Path) -> dict:
    _inventory(campaign)
    base, studies, raw, seen = _history(previous)
    # The existing campaign reader also replays both Rust controls, the
    # boundary tests, linked artifacts, holdout transcripts and reports.
    studies["full"], _ = timing._campaign(base, campaign, set())
    raw["full"] = _validated(campaign, studies["full"], True, seen)
    require(len({study["cpu"] for study in studies.values()}) == 1, "different processors")
    streams = {digest(base / "trials.csv")}
    for study in studies.values():
        streams.update(study["streams"].values())
    require(len(streams) == 39 and len(seen) == 219, "missing or repeated streams")
    cases, common, full = {}, {}, {}
    for key in CONTROLS:
        by_name = {}
        for label in STUDIES:
            for name, case in raw[label][key].items():
                by_name.setdefault(name, {})[label] = case
        require(len(by_name) == 31 and all(tuple(batch) == (STUDIES if name in COMMON else FULL)
                                           for name, batch in by_name.items()), "different trial coverage")
        cases[key] = by_name
        common[key] = _compare(by_name, STUDIES, COMMON)
        full[key] = _compare(by_name, FULL, by_name.keys())
    return {"primary_manifest": timing.delta_verify.MANIFESTS["delta-run"], "cpu": studies["full"]["cpu"],
            "shared_primary_pairs": exact.SAMPLES, "comparison_pairs": (len(seen) - 1) * exact.SAMPLES,
            "new_pairs": sum(r["pairs"] for r in studies["full"]["controls"].values()),
            "pairs": len(seen) * exact.SAMPLES, "streams": len(streams), "blocks": len(seen),
            "studies": studies, "common": common, "full": full, "cases": cases}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--previous", type=Path, required=True)
    parser.add_argument("--campaign", type=Path, required=True)
    args = parser.parse_args()
    print(json.dumps(check(args.previous, args.campaign), sort_keys=True, indent=2, allow_nan=False))
