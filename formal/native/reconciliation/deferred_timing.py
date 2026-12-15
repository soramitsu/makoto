#!/usr/bin/env python3
"""Compare the two deferred maintenance campaigns using retained data only.

Run from trusted source with --previous ORIGINAL --campaign REPEAT.
Elapsed gates use the original criteria. CPU results and order-adjusted
intervals are diagnostics, with an interval for each case separately.
"""
import argparse
import csv
from dataclasses import replace
import json
from math import isfinite
from pathlib import Path
from statistics import median

if __package__:
    from . import delta_verify
else:
    import delta_verify

import delta
import delta_runs
import mixes
import seed_timing

require = mixes.require
PAIRS = 120


def _tables(root, name, result, markdown):
    for suffix, text in (("json", json.dumps(result, sort_keys=True, indent=2, allow_nan=False) + "\n"),
                         ("md", markdown(result))):
        path = root / f"{name}.{suffix}"
        require(not path.is_symlink() and path.read_bytes() == text.encode(), "changed " + path.name)


def _trials(folder, seen):
    # Existing readers check the schedules, individual manifests and linked
    # bodies. Reject a copied 120-pair block even if its CSV label changed.
    path = folder / "trials.csv"
    with path.open(newline="", encoding="ascii") as f:
        data = csv.DictReader(f, strict=True)
        require(data.fieldnames, "missing trial header")
        rust = "rust_columns" if "rust_columns_ns" in data.fieldnames else "rust"
        groups = {}
        for row in data:
            key = row.get("mix", "chain"), row.get("seed")
            clocks = tuple(int(row[arm + suffix]) for suffix in ("_ns", "_cpu_ns")
                           for arm in ("makoto", rust))
            groups.setdefault(key, []).append(clocks)
    for block in groups.values():
        values = tuple(block)
        require(len(block) == PAIRS and values not in seen, "incomplete or repeated clocks in " + str(path))
        seen.add(values)
    return groups


def _case(rows, diagnostic):
    delayed = sum(m > 2 * mc or r > 2 * rc for m, r, mc, rc in rows)
    require(delayed == diagnostic["over_twice_cpu"], "changed delayed-pair count")
    case = {"over_twice_cpu": delayed}
    for i, clock in ((0, "wall"), (2, "cpu")):
        wins = sum(row[i] < row[i + 1] for row in rows)
        speedup = median(row[i + 1] / row[i] for row in rows)
        d = diagnostic[clock]
        require(speedup == d["pooled"], "changed paired median")
        case[clock] = {"rust_over_makoto": speedup, "wins": wins,
                       "passed": speedup > 1 and 2 * wins > PAIRS,
                       "order_adjusted": d["balanced"], "interval95": d["interval95"]}
    return case


def _summary(cases):
    require(len(cases) == 31, "expected 14 slices, two chains and 15 holdouts")
    summary = {"pairs": PAIRS * len(cases), "cases": len(cases),
               "over_twice_cpu": sum(r["over_twice_cpu"] for r in cases.values())}
    for clock in ("wall", "cpu"):
        missed = sorted(k for k, r in cases.items() if not r[clock]["passed"])
        summary[clock] = {"passed": len(cases) - len(missed), "missed": missed,
                          "interval_above_one": sum(r[clock]["interval95"][0] > 1
                                                    for r in cases.values())}
    return summary


def _inventory(root):
    # All benchmark inputs must belong to one of the runs below. Only read
    # paths fixed by the harness. Manifest entries are compared as strings.
    for name in ("study", "hold-delta", "hold-difference"):
        path = root / name
        require(not path.is_symlink() and not any(f.is_symlink() for f in path.rglob("*")),
                "indirect timing data in " + name)
    study = root / "study"
    expected = set()
    for key in delta_runs.REFERENCES:
        folders = [f"edges/{key}", *(f"comparisons/{key}/{leaf}" for leaf in
                                    ("first", "repeat", "chain", "chain/first", "chain/repeat"))]
        for folder in folders:
            file = folder + "/manifest.json"
            expected.add(file)
            raw = (study / file).read_bytes()
            record = json.loads(raw)
            require(raw == (json.dumps(record, indent=2, allow_nan=False) + "\n").encode(),
                    "noncanonical timing manifest " + file)
            expected.update(folder + "/" + name for name in record["files"])
    actual = {p.relative_to(study).as_posix() for p in study.rglob("*") if not p.is_dir()}
    require(actual == expected, "missing or extra study files")


def _campaign(base, root, seen):
    _inventory(root)
    study = delta_runs.check(base, root / "study")
    _tables(root, "study", study, delta_runs.markdown)
    require(study["samples"] == PAIRS, "different samples")
    results, loads, streams = {}, {}, {}
    for key, reference in delta_runs.REFERENCES.items():
        data = study["controls"][key]
        cases = {}
        folder = root / "study/comparisons" / key
        for label in ("first", "repeat"):
            for kind, path, load in (
                ("slices", folder / label, data["distribution"][label]["load"]),
                ("chain", folder / "chain" / label, data["chain"]["trials"][label]["load"]),
            ):
                slug = f"{key}/{label}/{kind}"
                loads[slug] = load
                streams[slug] = mixes.digest(path / "trials.csv")
                observed = _trials(path, seen)
                for mix, diagnostic in study["paired"][slug].items():
                    case = _case(observed.pop((mix, None)), diagnostic)
                    cases[f"{label}/{mix}"] = case
                    gate = (data["chain"]["trials"][label]["faster"] if kind == "chain"
                            else mix not in data["distribution"][label]["missed"])
                    require(gate == case["wall"]["passed"], "inconsistent elapsed gate " + slug)
                require(not observed, "unexpected clocks in " + slug)
        name = "hold-" + key
        path = root / name
        fixture = replace(delta.fixture(base), reference=reference)
        hold = seed_timing.replay(base, fixture, path)
        _tables(root, name, hold, seed_timing.markdown)
        require(hold["cpu"] == study["cpu"] and hold["samples"] == PAIRS, "changed holdout context")
        loads[name] = [sample[0] for sample in hold["loads"]]
        streams[name] = hold["trials_sha256"]
        observed = _trials(path, seen)
        for row in hold["runs"]:
            # Use the actual seed rather than the position of the row in the table.
            mix, seed = row["mix"], str(row["seed"])
            case = _case(observed.pop((mix, seed)), row)
            require(case["wall"]["passed"] == row["faster"], "inconsistent holdout gate")
            cases[f"seed-{seed}/{mix}"] = case
        require(not observed, "unexpected holdout clocks")
        results[key] = cases
    readings = [v for bounds in loads.values() for v in bounds]
    require(all(type(v) in (float, int) and isfinite(v) and v >= 0 for v in readings), "invalid load")
    summary = {"cpu": study["cpu"], "load_range": [min(readings), max(readings)],
               "loads": loads, "streams": streams,
               "controls": {k: _summary(cases) for k, cases in results.items()}}
    return summary, results


def check(previous: Path, campaign: Path) -> dict:
    """Replay both campaigns and compare like-for-like cases by name and seed.

    The original primary contributes 120 pairs once. Each run contributes
    7,440 additional pairs split evenly between the two Rust controls.
    """
    base = previous / "delta-run"
    manifest = mixes.digest(base / "manifest.json")
    require(manifest == delta_verify.MANIFESTS["delta-run"], "different primary manifest")
    seen = set()
    require(list(_trials(base, seen)) == [("chain", None)], "unexpected primary trial stream")
    old, a = _campaign(base, previous, seen)
    new, b = _campaign(base, campaign, seen)
    require(old["cpu"] == new["cpu"], "different processors")
    streams = {mixes.digest(base / "trials.csv"), *old["streams"].values(), *new["streams"].values()}
    require(len(streams) == 21 and len(seen) == 125, "incomplete or repeated campaign")
    changes = {}
    for ref in delta_runs.REFERENCES:
        require(a[ref].keys() == b[ref].keys(), "different cases for " + ref)
        changes[ref] = {}
        for clock in ("wall", "cpu"):
            before = {k for k, r in a[ref].items() if r[clock]["passed"]}
            after = {k for k, r in b[ref].items() if r[clock]["passed"]}
            changes[ref][clock] = {"passed_both": len(before & after),
                                   "failed_both": sorted(a[ref].keys() - before - after),
                                   "new_pass": sorted(after - before), "new_miss": sorted(before - after)}
    selected = {}
    for name in sorted(a["delta"]):
        if name.endswith(("/chain", "/retail", "/maintenance95")):
            selected[name] = {"previous": a["delta"][name], "campaign": b["delta"][name]}
    return {"previous": old, "campaign": new, "changes": changes, "matched_cases": selected,
            "primary_manifest": manifest, "shared_primary_pairs": PAIRS, "streams": len(streams),
            "comparison_pairs": (len(seen) - 1) * PAIRS, "pairs": len(seen) * PAIRS}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--previous", type=Path, required=True)
    p.add_argument("--campaign", type=Path, required=True)
    args = p.parse_args()
    print(json.dumps(check(args.previous, args.campaign), sort_keys=True, indent=2, allow_nan=False))
