"""Regenerate the expected trace and check that changed measurements are detected.

The oracle with known errors and the 9,437,184 validation decisions are Makoto
programs. driver/test.sh builds and runs both against one emitted kernel.
"""

import argparse
from dataclasses import replace
from pathlib import Path
import shutil
import tempfile

import mixes
import local_ref
from mixes_test import independent_bytes


def must_reject(reason, check, *args):
    try:
        check(*args)
    except ValueError as exc:
        if reason not in str(exc):
            raise
        print("rejected", exc)
        return
    raise AssertionError("accepted bad input, expected " + reason)


def check_tables(out, tmp, samples):
    for name in ("prefixes.csv", "measurement.log"):
        shutil.copyfile(out / name, tmp / name)
    table = (out / "trials.csv").read_text()
    header, first, rest = table.split("\n", 2)
    fields = first.split(",")
    for change, reason in [
        (header + "\n" + rest, "unexpected trial"),
        (table.replace(",MR,", ",RM,", 1), "unexpected trial"),
        (table + first + "\n", "extra trials"),
        (table.replace(first, ",".join([*fields[:3], "0", *fields[4:]]), 1), "bad clock"),
    ]:
        (tmp / "trials.csv").write_text(change)
        must_reject(reason, mixes.summarize, tmp, samples)
    (tmp / "trials.csv").write_text(table)
    (tmp / "prefixes.csv").write_text(
        (out / "prefixes.csv").read_text().replace(",65535,0,", ",65534,0,", 1))
    must_reject("unexpected accepted prefix", mixes.summarize, tmp, samples)


def check_gate():
    report = {k: {"wall": {"paired_median": 0.9, "wins": 3}} for k in mixes.MIXES}
    mixes.require(mixes.slower_profiles(report, 4) == [], "rejected clear wins")
    for ratio, wins in [(0.9, 2), (1.0, 3), (1.1, 1)]:
        report["carry"]["wall"] = {"paired_median": ratio, "wins": wins}
        mixes.require(mixes.slower_profiles(report, 4) == ["carry"],
                      "other fast workloads hid the carry result")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("out", type=Path)
    args, fixture = mixes.select_fixture(parser)
    check_gate()
    body = mixes.check_inputs(args.baseline, fixture)
    _, samples = mixes.replay(args.out, body, fixture)
    if args.pay or args.room or args.grouped or args.count or args.delta:
        for reference in (mixes.SOURCES["selfcheck.rs"], mixes.MATCHED, mixes.HEADROOM,
                          local_ref.LOCAL, local_ref.DIFFERENCE, local_ref.DELTA):
            if reference != fixture.reference:
                other = replace(fixture, reference=reference)
                must_reject("wrong benchmark input selfcheck.rs", mixes.replay, args.out, body, other)
    must_reject("different linked instructions", mixes.replay, args.out, body[:-4], fixture)
    with tempfile.TemporaryDirectory() as d:
        check_tables(args.out, Path(d), samples)
    mixes.require(independent_bytes() == (args.out / "prefixes.csv").read_bytes(),
                  "Python prefix oracle disagrees")
    print("independent Python sums match all 112 states")


if __name__ == "__main__":
    main()
