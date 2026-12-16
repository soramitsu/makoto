#!/usr/bin/env python3
"""Check the four-study comparison against edited clock blocks in a disposable copy."""
import argparse
from contextlib import contextmanager
import csv
import io
import json
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

if __package__:
    from . import stack_timing as reader
else:
    import stack_timing as reader


def _alter(source, change):
    rows = list(csv.DictReader(io.StringIO(source.decode("ascii"))))
    change(rows)
    text = io.StringIO()
    writer = csv.DictWriter(text, list(rows[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    return text.getvalue().encode("ascii")


def _copy_clocks(previous, *, source_chain=False, target_chain=False, start=0):
    """Keep labels, order and the independent third arm while recycling both paired clocks."""
    with previous.open(newline="", encoding="ascii") as handle:
        samples = list(csv.DictReader(handle))[:reader.exact.SAMPLES]

    def replace(rows):
        for old, new in zip(samples, rows[start:], strict=False):
            for suffix in ("_ns", "_cpu_ns"):
                new["makoto" + suffix] = old["makoto" + suffix]
                new[("rust_columns" if target_chain else "rust") + suffix] = old[
                    ("rust_columns" if source_chain else "rust") + suffix]
    return replace


def check(previous: Path, campaign: Path):
    reader._inventory(campaign)
    base, _, _, seen = reader._history(previous)
    cases, streams = reader._read(campaign, True, seen.copy())
    report = {"streams": streams, "controls": {k: reader._summary(v) for k, v in cases.items()}}
    tested = []

    @contextmanager
    def rejects(label, message):
        try:
            yield
        except ValueError as err:
            reader.require(message in str(err), f"unexpected rejection for {label}: {err}")
            tested.append(label)
        else:
            raise ValueError("accepted " + label)

    with TemporaryDirectory(prefix="stack-clocks-") as scratch:
        root = shutil.copytree(campaign, Path(scratch) / "copy")
        folder = root / "study/comparisons/delta"
        slices = folder / "first/trials.csv"
        chain = folder / "chain/first/trials.csv"
        hold = root / "hold-delta/trials.csv"
        partial = previous / "chains/study/comparisons/difference/repeat/trials.csv"
        prior = previous / "arm/retest/hold-difference/trials.csv"
        primary = base / "trials.csv"

        def scale(rows):
            for field in ("makoto_ns", "rust_ns", "makoto_cpu_ns", "rust_cpu_ns"):
                rows[0][field] = str(2 * int(rows[0][field]))

        for label, path, change, reason in (
            ("changed mix, same clocks", slices, _copy_clocks(slices, start=120), "repeated timing block"),
            ("third into fourth", slices, _copy_clocks(partial), "repeated timing block"),
            ("primary, changed Rust receipts", chain, _copy_clocks(primary, source_chain=True, target_chain=True),
             "repeated timing block"),
            ("holdout into chain", chain, _copy_clocks(prior, target_chain=True), "repeated timing block"),
            ("holdout into another seed", hold, _copy_clocks(prior, start=120), "repeated clocks"),
            ("wrong seed", hold, lambda rows: rows[0].update(seed="0"), "incomplete or repeated clocks"),
            ("renamed seed", hold, lambda rows: [r.update(seed="0") for r in rows[:120]], "wrong holdout seeds"),
            ("changed order", slices, lambda rows: rows[0].update(order="RM"), "wrong trial order"),
            ("wrong length", chain, lambda rows: rows[0].update(receipts="999999"), "wrong chained length"),
            ("missing pair", hold, lambda rows: rows.pop(), "incomplete or repeated clocks"),
            ("zero CPU", slices, lambda rows: rows[0].update(rust_cpu_ns="0"), "bad duration"),
            ("same ratios, different clocks", slices, scale, "changed clock files"),
        ):
            original = path.read_bytes()
            try:
                path.write_bytes(_alter(original, change))
                with rejects(label, reason):
                    reader._validated(root, report, True, seen.copy())
            finally:
                path.write_bytes(original)

        extra = root / "other.csv"
        extra.write_bytes(b"")
        with rejects("undeclared", "unexpected full study inventory"):
            reader._inventory(root)
        extra.unlink()
        hold.unlink()
        hold.symlink_to(chain)
        with rejects("indirect", "indirect timing input"):
            reader._inventory(root)

    return tested


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--previous", type=Path, required=True)
    p.add_argument("--campaign", type=Path, required=True)
    args = p.parse_args()
    print(json.dumps(check(args.previous, args.campaign), indent=2))
