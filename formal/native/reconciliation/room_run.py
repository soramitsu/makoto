#!/usr/bin/env python3
"""Verify the batch capacity release and reproduce its locked build and linked code."""
import argparse
from collections import Counter
import json
from pathlib import Path
import shutil
import tempfile

if __package__:
    from . import carry_run, pay_verify, source, verify
else:
    import carry_run
    import pay_verify
    import source
    import verify

import mixes
import room

CORE = "sha256:51faee5dd2e86795772e6fa5b5e3d203ab7f0248f112753b9e24d94483e31344"
TREE = "sha256:9a3f7fb07558fe3bed0ca2ca35727c8aa71baa560b8fa88b217f1093716dbbae"
RECEIPT = "10c529467e749d06141a36ceb30a289ae68707aed2fb6ef87ccdcad7cc72fcb9"
TOTAL = 1635
GOALS = {"has_room": 10, "add_room": 14, "record_room": 288,
         "record_batch": 527, "add_wide": 14, "record_one": 512}


def compare_goals(payment, after):
    """Adding the spec declaration changes goal digests even on untouched functions."""
    source.expect("payment receipt", verify.digest(source.canonical(payment)), pay_verify.RECEIPT)
    source.expect("capacity receipt", verify.digest(source.canonical(after)), RECEIPT)
    old, new = [{p["id"]: p for p in r["obligations"]} for r in (payment, after)]
    both = sorted(old.keys() & new.keys())
    removed, added = sorted(old.keys() - new.keys()), sorted(new.keys() - old.keys())

    def counts(keys):
        return dict(Counter(key.split("#")[0] for key in keys))

    source.expect("shared goals", len(both), 1052)
    source.expect("retired goals", counts(removed), {"reconciliation::record_batch": 110})
    source.expect("new goals", counts(added), {
        "reconciliation::record_batch": 271, "reconciliation::has_room": 10,
        "reconciliation::add_room": 14, "reconciliation::record_room": 288})
    for key in both:
        for field in ("class", "depends_on", "status", "axioms"):
            source.expect(key + " " + field, new[key][field], old[key][field])
        verify.require(all(old[key][field] != new[key][field] for field in ("goal", "evidence")),
                       "unexpected reuse of payment proof " + key)
    return {"before_sha256": pay_verify.RECEIPT, "changed": both, "added": added,
            "removed": removed, "unchanged": 0}


def check_source(package, base, expected, payment):
    # Regenerate both variants from the pinned original rather than taking
    # the archived package's specification or generated helper on trust.
    pay_verify.check_source(payment / "package", base, expected.with_name("expected-payment"))
    previous = payment / "package/target/release" / (source.PACKAGE + ".ofuda")

    def compare(_, current):
        return compare_goals(json.loads(previous.read_bytes()), current)

    return carry_run.project(package, base, expected, room.prepare, "capacity",
                             CORE, TREE, TOTAL, GOALS, compare)


def check(root, base, payment, tools, work):
    work = work.absolute()
    previous = work / "payment"
    body = None

    def project(package, original, expected):
        # carry_run invokes this only after freezing tools and checking the
        # base and candidate snapshots, including the no-symlink rule.
        nonlocal body
        shutil.copytree(payment, previous, symlinks=True)
        verify.inputs(previous, work / "tools", expected_obligations=pay_verify.TOTAL)
        mixes.check_inputs(previous, mixes.pay_fixture(previous))
        current = package.parent
        fixture = mixes.room_fixture(current)
        mixes.check_inputs(current, fixture)
        body = fixture.body
        return check_source(package, original, expected, previous)

    report = carry_run.check(root, base, tools, work, expected_obligations=TOTAL, project_source=project)
    source.expect("rebuilt linked body", report["rebuild"]["function_sha256"], body)
    report["payment_manifest_sha256"] = mixes.digest(previous / "manifest.json")
    return report


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("base", "payment", "archive", "tools", "output"):
        p.add_argument("--" + name, required=True, type=Path)
    args = p.parse_args()
    with tempfile.TemporaryDirectory(prefix="room-replay-") as tmp:
        result = check(args.archive, args.base, args.payment, args.tools, Path(tmp))
    with args.output.open("x") as out:
        json.dump(result, out, indent=2, sort_keys=True)
        out.write("\n")
    print("Verified", result["source"]["summary"], "and", result["source"]["locked_files"],
          "locked files. Linked batch SHA-256", result["rebuild"]["function_sha256"])
