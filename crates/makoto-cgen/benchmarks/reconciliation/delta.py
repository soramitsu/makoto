#!/usr/bin/env python3
"""Derive the opt-in maintenance delta package from pinned count-first sources."""
import argparse
from pathlib import Path

import count_first
import grouped
import mixes
import pay
import room

COUNT_SOURCE = "3b6b49891b729fcb272c8ee299a2b454b9fa9c1685a1285ac1608bb3edb8521f"
LIMIT = "18446744073709420543"


def fixture(base):
    return mixes.Fixture("8bd21e638c282d3d24c594aca5689c491825eb88d92691ae94df3b6423877a74",
                         "38613d42f51d0e580991e90767e88dff228555a3baa177b65b7fdab1bf71330b",
                         "61b09af387cde41e7e63abfae5aa5bdc12e86409abc4313c2f09a13fead815c2",
                         mixes.digest(base / "measure"))


def controls(driver):
    text = driver.read_text()
    for field in ("scheduled", "collected", "waived"):
        guard = f"if t.maintenance_{field}.hi > "
        text = grouped.once(text, guard + "limit", guard + LIMIT)
    changes = []

    def add(name, owner, before, after):
        changes.append(dict(name=name, what="incorrect maintenance delta for " + name,
                            file="src/reconciliation.mkt", function="reconciliation::" + owner,
                            old=before, new=after))

    add("merge-high", "merge_room", "low.hi + d.hi", "low.hi + 0")
    add("merge-carry", "merge_room", "low.hi + d.hi", "x.hi + d.hi")
    add("merge-low", "merge_room", "let low = add_room(x, d.lo);", "let low = add_room(x, d.hi);")
    add("delta-waiver", "record_room", "add_room(t.maintenance_waived, w)",
        "add_room(t.maintenance_waived, c)")
    add("delta-initial", "record_batch", "let initial_w = acc.maintenance_waived;",
        "let initial_w = acc.maintenance_collected;")
    for path, pad in (("refusal", " " * 16), ("success", " " * 8)):
        # Include the preceding newline so the two publications remain distinct.
        for label, line, term, wrong in [
            ("count", "t.maintenance_receipts = acc.maintenance_receipts + ((i as u64) - "
             "(acc.payment_receipts - start));", "acc.payment_receipts - start", "start - start"),
            ("sum", "let delta = merge_room(acc.maintenance_collected, acc.maintenance_waived);",
             "acc.maintenance_waived", "acc.maintenance_collected"),
            ("opening", "t.maintenance_waived = merge_room(initial_w, acc.maintenance_waived);",
             "initial_w", "initial_c"),
        ]:
            add(path + "-" + label, "record_batch", "\n" + pad + line,
                "\n" + pad + line.replace(term, wrong))
    rows = "".join("    " + repr(change) + ",\n" for change in changes)
    driver.write_text(grouped.once(text, "MUTANTS = [", "MUTANTS = [\n" + rows))


def specialize(out, mutants):
    path = out / "src/reconciliation.mkt"
    mixes.require(mixes.digest(path) == COUNT_SOURCE, "unexpected count-first package")
    source = path.read_text()
    begin = source.index("fn has_room(")
    end = source.index("\n    while i < len", begin) + 1
    path.write_text(source[:begin] + Path(__file__).with_suffix(".mkt").read_text() + source[end:])
    if mutants:
        controls(out / "rejection/mutants.py")


def prepare(base, out, mutants=None):
    count_first.prepare(base, out, mutants)
    specialize(out, mutants is not None)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("base", type=Path)
    p.add_argument("out", type=Path)
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--mutants", type=Path)
    mode.add_argument("--checkout", action="store_true")
    args = p.parse_args()
    if args.checkout:
        pay.from_checkout(args.base, args.out)
        room.specialize(args.out, True)
        grouped.specialize(args.out, True)
        count_first.specialize(args.out)
        specialize(args.out, True)
    else:
        prepare(args.base, args.out, args.mutants)
