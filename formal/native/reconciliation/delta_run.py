#!/usr/bin/env python3
"""Regenerate, independently verify and cleanly rebuild maintenance deltas."""
import argparse
from collections import Counter
import json
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

if __package__:
    from . import count_run as count, carry_run as common
else:
    import count_run as count
    import carry_run as common

import delta
import mixes

verify, source, expect = count.verify, count.source, count.expect
CORE = "sha256:22057d9b6fd941ca33830f4387c0885f78b795d2df7fb15e63a1fae5f154bb0e"
TREE = "sha256:f03f7cf6e229961c744f32287f3a2fc2cd97280885f3ea4e40b26c66f995bcd9"
RECEIPT = "b921dc98040b4ca8669121072a927b990c4d2afc755ba9b35a279180565401e1"
TOTAL = 1796
GOALS = {"record_batch": 576, "record_one": 511, "record_room": 373, "has_room": 34,
         "add_wide": 14, "add_room": 14, "merge_room": 4}


def compare(before, after):
    expect("count-first receipt", verify.digest(source.canonical(before)), count.RECEIPT)
    expect("maintenance delta receipt", verify.digest(source.canonical(after)), RECEIPT)
    old, new = ({entry["id"]: entry for entry in x["obligations"]} for x in (before, after))
    result = {"before_sha256": count.RECEIPT, "unchanged": [], "changed": [],
              "removed": sorted(old.keys() - new.keys()), "added": sorted(new.keys() - old.keys())}
    for key in sorted(old.keys() & new.keys()):
        a, b = old[key], new[key]
        verify.require(a.keys() == b.keys(), "different obligation schema")
        diff = {field for field in a if a[field] != b[field]}
        verify.require(diff <= {"goal", "evidence", "span"}, "changed obligation metadata " + key)
        result["changed" if "goal" in diff else "unchanged"].append(key)
    expect("identical propositions", len(result["unchanged"]), 1059)
    for column, expected in (
        ("removed", {"record_batch": 313, "record_room": 53}),
        ("added", {"record_batch": 362, "record_room": 139, "has_room": 24, "merge_room": 4}),
        ("changed", {"record_batch": 2, "record_room": 199, "has_room": 7}),
    ):
        expect(column, dict(Counter(k.split("#")[0] for k in result[column])),
               {"reconciliation::" + name: n for name, n in expected.items()})
    return result


def project(package, base, expected, previous):
    def compare_previous(_, current):
        receipt = previous / "package/target/release" / (source.PACKAGE + ".ofuda")
        return compare(json.loads(receipt.read_bytes()), current)

    return common.project(package, base, expected, delta.prepare, "delta", CORE, TREE,
                          TOTAL, GOALS, compare_previous)


def check(bundle, tools, work):
    work = work.absolute()

    def prepare(package, base, expected):
        previous = shutil.copytree(bundle / "count-run", work / "previous", symlinks=True)
        verify.inputs(previous, work / "tools", expected_obligations=count.TOTAL)
        mixes.check_inputs(previous, mixes.count_fixture(previous))
        mixes.check_inputs(package.parent, delta.fixture(package.parent))
        return project(package, base, expected, previous)

    current = bundle / "delta-run"
    result = common.check(current, bundle / "run", tools, work, expected_obligations=TOTAL,
                          project_source=prepare)
    expect("rebuilt batch", result["rebuild"]["function_sha256"], delta.fixture(current).body)
    result["count_manifest_sha256"] = mixes.digest(work / "previous/manifest.json")
    return result


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("archive", "tools", "output"):
        p.add_argument("--" + name, type=Path, required=True)
    args = p.parse_args()
    if args.output.exists():
        p.error("supply a fresh output path")
    with TemporaryDirectory(prefix="delta-replay-") as folder:
        report = check(args.archive, args.tools, Path(folder))
    with args.output.open("x") as out:
        json.dump(report, out, indent=2, sort_keys=True, allow_nan=False)
        out.write("\n")
    print("Verified", report["source"]["summary"], report["source"]["locked_files"], "locked files")
    print("Linked batch SHA-256", report["rebuild"]["function_sha256"])
