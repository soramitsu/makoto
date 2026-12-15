#!/usr/bin/env python3
"""Recreate and verify the grouped maintenance release against its predecessors."""
import argparse
from collections import Counter
import json
from pathlib import Path
import shutil
import tempfile

if __package__:
    from . import grouped_core, room_run
else:
    import grouped_core
    import room_run

import grouped
import mixes

carry_run, verify, source = room_run.carry_run, room_run.verify, room_run.source
expect = source.expect
CORE = grouped_core.CORE
TREE = "sha256:918fd598e26521abcde1387fb06d2e70e9ddc432c321977502bb8fbf2ec737f8"
RECEIPT = "979500144f170a569aade49f0324b19d3daf5819762c7a9b4e173674def82b68"
TOTAL = 1633
GOALS = {**room_run.GOALS, "record_one": 511, "record_room": 287}


def compare_goals(before, after):
    """Distinguish a changed proof from a changed proposition with a stable ID."""
    expect("capacity receipt", verify.digest(source.canonical(before)), room_run.RECEIPT)
    expect("grouped receipt", verify.digest(source.canonical(after)), RECEIPT)
    old, new = [{p["id"]: p for p in r["obligations"]} for r in (before, after)]
    removed, added = sorted(old.keys() - new.keys()), sorted(new.keys() - old.keys())
    unchanged, changed = [], []
    for key in sorted(new.keys() & old.keys()):
        differing = {k for k, v in old[key].items() if v != new[key][k]}
        verify.require(differing in ({"evidence"}, {"evidence", "goal"}),
                       "unexpected obligation change " + key)
        (changed if "goal" in differing else unchanged).append(key)
    expect("same proposition, new proof", len(unchanged), 857)
    for label, keys, one, room in [("retired", removed, 467, 253), ("new", added, 466, 252),
                                   ("changed proposition", changed, 34, 24)]:
        expect(label, dict(Counter(k.split("#")[0] for k in keys)),
               {"reconciliation::record_one": one, "reconciliation::record_room": room})
    return {"before_sha256": room_run.RECEIPT, "unchanged": unchanged, "changed": changed,
            "removed": removed, "added": added}


def check_source(package, base, expected, capacity):
    previous = capacity / "package/target/release" / (source.PACKAGE + ".ofuda")

    def compare(_, current):
        return compare_goals(json.loads(previous.read_bytes()), current)

    return carry_run.project(package, base, expected, grouped.prepare, "grouped",
                             CORE, TREE, TOTAL, GOALS, compare)


def check(bundle, tools, work):
    work = work.absolute()

    def project(package, base, expected):
        previous = shutil.copytree(bundle / "room-run", work / "capacity", symlinks=True)
        verify.inputs(previous, work / "tools", expected_obligations=room_run.TOTAL)
        mixes.check_inputs(previous, mixes.room_fixture(previous))
        mixes.check_inputs(package.parent, mixes.grouped_fixture(package.parent))
        return check_source(package, base, expected, previous)

    report = carry_run.check(bundle / "grouped-run", bundle / "run", tools, work,
                             expected_obligations=TOTAL, project_source=project)
    expect("rebuilt linked body", report["rebuild"]["function_sha256"],
           mixes.grouped_fixture(bundle / "grouped-run").body)
    report["capacity_manifest_sha256"] = mixes.digest(work / "capacity/manifest.json")
    return report


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("archive", "tools", "output"):
        p.add_argument("--" + name, required=True, type=Path)
    args = p.parse_args()
    with tempfile.TemporaryDirectory(prefix="grouped-replay-") as tmp:
        result = check(args.archive, args.tools, Path(tmp))
    with args.output.open("x") as out:
        json.dump(result, out, indent=2, sort_keys=True)
        out.write("\n")
    print("Verified", result["source"]["summary"], "and", result["source"]["locked_files"],
          "locked files. Linked batch SHA-256", result["rebuild"]["function_sha256"])
