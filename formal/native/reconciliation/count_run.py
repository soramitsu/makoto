#!/usr/bin/env python3
"""Verify one count-first release against both the original and grouped inputs."""
import argparse
from collections import Counter
import json
from pathlib import Path
import shutil
import tempfile

if __package__:
    from . import grouped_run as old
else:
    import grouped_run as old

import count_first
import mixes

verify, source, expect = old.verify, old.source, old.expect
CORE = "sha256:4e2eaf72b018f3a10435b42e9caedf1e75e3f79d119817d746718cc2cc7fcf94"
TREE = "sha256:ff7b0ad9139e88332241b267e10d5109a83cf3115cbd0f189ee9a7e5c889cffb"
RECEIPT = "50ef44856a637d74c999244b0d99d158b7bbbd580558483ddc1444a202d86fd3"
TOTAL = 1633


def compare(before, after):
    expect("grouped receipt", verify.digest(source.canonical(before)), old.RECEIPT)
    expect("count-first receipt", verify.digest(source.canonical(after)), RECEIPT)
    a, b = [{p["id"]: p for p in r["obligations"]} for r in (before, after)]
    same, changed = [], []
    for key in sorted(a.keys() & b.keys()):
        delta = {k for k in a[key] if a[key][k] != b[key][k]}
        verify.require(delta in ({"evidence"}, {"evidence", "goal"}), "unexpected change " + key)
        (changed if "goal" in delta else same).append(key)
    removed, added = sorted(a.keys() - b.keys()), sorted(b.keys() - a.keys())
    expect("identical propositions", len(same), 1250)
    for label, keys, counts in [("added", added, {"record_room": 152}),
                                ("removed", removed, {"record_room": 152}),
                                ("changed", changed, {"record_room": 124, "record_batch": 107})]:
        expect(label, dict(Counter(k.split("#")[0] for k in keys)),
               {"reconciliation::" + k: v for k, v in counts.items()})
    return {"before_sha256": old.RECEIPT, "unchanged": same, "changed": changed,
            "removed": removed, "added": added}


def check_source(package, base, expected, previous):
    def compare_previous(_, current):
        receipt = previous / "package/target/release" / (source.PACKAGE + ".ofuda")
        return compare(json.loads(receipt.read_bytes()), current)

    return old.carry_run.project(package, base, expected, count_first.prepare, "count",
                                 CORE, TREE, TOTAL, old.GOALS, compare_previous)


def check(bundle, tools, work):
    work = work.absolute()

    def project(package, base, expected):
        previous = shutil.copytree(bundle / "grouped-run", work / "grouped", symlinks=True)
        verify.inputs(previous, work / "tools", expected_obligations=old.TOTAL)
        mixes.check_inputs(previous, mixes.grouped_fixture(previous))
        mixes.check_inputs(package.parent, mixes.count_fixture(package.parent))
        return check_source(package, base, expected, previous)

    current = bundle / "count-run"
    report = old.carry_run.check(current, bundle / "run", tools, work, expected_obligations=TOTAL,
                                 project_source=project)
    expect("rebuilt batch", report["rebuild"]["function_sha256"], mixes.count_fixture(current).body)
    report["grouped_manifest_sha256"] = mixes.digest(work / "grouped/manifest.json")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("archive", "tools", "output"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="count-replay-") as scratch:
        report = check(args.archive, args.tools, Path(scratch))
    with args.output.open("x") as out:
        json.dump(report, out, indent=2, sort_keys=True)
        out.write("\n")
    print("Verified", report["source"]["summary"], report["source"]["locked_files"], "locked files")
    print("Linked batch SHA-256", report["rebuild"]["function_sha256"])
