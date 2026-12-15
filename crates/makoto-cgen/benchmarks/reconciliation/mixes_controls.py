"""Regenerate the expected trace and check that measurement failures are detected."""

import argparse
from dataclasses import replace
from pathlib import Path
import shutil
import subprocess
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


def check_oracle(out, tmp, body):
    # Use the fixture's own deliberately incorrect crediting of maintenance waivers.
    for name in (*mixes.SOURCES, "kernel.o", "main.rs"):
        shutil.copyfile(out / name, tmp / name)
    _, cmd = mixes.compile_commands(True)
    subprocess.run([*cmd, "--cfg", "broken_oracle"], check=True, cwd=tmp)
    mixes.require(mixes.arm.linked(tmp / "measure") == body, "different control instructions")
    run = subprocess.run(["./measure", "4"], cwd=tmp, capture_output=True, text=True)
    mixes.require(run.returncode != 0 and "prefix mismatch for retail" in run.stderr,
                  "expected the wrong credit to fail on retail preflight")
    print("rejected broken_oracle on retail preflight, exit", run.returncode)


def check_reference(base, tmp, body, fixture):
    # Verify the changed reference independently, before relying on timings.
    before = (base / "selfcheck.rs").read_text()
    start = before.index("fn ref_code(")
    end = before.index("\n}\n", start) + 2
    original = before[start:end].replace("fn ref_code(", "fn original_code(")
    template = (mixes.HERE / "matched_checks.rs.in").read_text()
    (tmp / "main.rs").write_text(template.replace("@ORIGINAL@", original))
    (tmp / "selfcheck.rs").write_bytes(mixes.matching_reference(base, fixture.reference))
    for name in ("kernel.c", "timing.rs", "oracles.rs"):
        shutil.copyfile(base / name, tmp / name)
    for cmd in mixes.compile_commands(True):
        subprocess.run(cmd, cwd=tmp, check=True)
    mixes.require(mixes.digest(tmp / "kernel.o") == fixture.obj and
                  mixes.arm.linked(tmp / "measure") == body, "different batch implementation")
    actual = subprocess.check_output(["./measure"], cwd=tmp, text=True)
    mixes.require(actual.splitlines()[:-1] == (base / "measurement.log").read_text().splitlines()[:10],
                  "changed functional check result")
    mixes.require(actual.splitlines()[-1] ==
                  "9437184 matched validation decisions against the original Rust function",
                  "changed decision count")
    print(actual, end="")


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
    with tempfile.TemporaryDirectory() as d:
        check_oracle(args.out, Path(d), body)
    if fixture.reference != mixes.SOURCES["selfcheck.rs"]:
        with tempfile.TemporaryDirectory() as d:
            check_reference(args.baseline, Path(d), body, fixture)


if __name__ == "__main__":
    main()
