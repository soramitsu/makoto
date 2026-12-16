#!/usr/bin/env python3
"""Generate a maintenance variant of the verified capacity package."""
import argparse
from pathlib import Path

import mixes
import pay
import room


def once(text, before, after):
    mixes.require(before != after and text.count(before) == 1, "unexpected input: " + before[:80])
    return text.replace(before, after)


def controls(driver):
    text = driver.read_text()
    line = next(line for line in text.splitlines() if "'name': 'maintenance-conservation'" in line)
    revised = line.replace("c + w != s", "s - c != w").replace("c + w > s", "s - c > w")
    text = once(text, line, revised)
    # Distinguish the same guard in the two implementations.
    text = once(text, '    text = original[start:end]',
                '    if m["function"] == "reconciliation::record_room":\n'
                '        start = original.index("fn record_room(")\n'
                '    text = original[start:end]')
    edits = []

    def change(name, fn, before, after):
        edits.append(dict(name=name, what="incorrect maintenance update for " + name,
                          file="src/reconciliation.mkt", function="reconciliation::" + fn,
                          old=before, new=after))

    for fn in ("record_one", "record_room"):
        change(fn + "-borrow", fn, "        if c > s {", "        if c < s {")
    change("room-conservation", "record_room", "        if s - c != w {", "        if s - c > w {")
    change("misdirect-waiver", "record_one",
           "        let a3 = add_wide(t.maintenance_waived, w);",
           "        let a3 = add_wide(t.maintenance_waived, c);")
    change("partial-commit", "record_one", "        match a2 {",
           "        t.maintenance_scheduled = ns;\n        match a2 {")
    driver.write_text(once(text, "MUTANTS = [", "MUTANTS = [\n" + "".join(
        "    " + repr(m) + ",\n" for m in edits)))


def specialize(out, mutants):
    path = out / "src/reconciliation.mkt"
    text = path.read_text()
    # c <= s makes s - c an exact unsigned subtraction even at the limit.
    # Validate amounts before flags to preserve the first error.
    original = """        if c > 18446744073709551615 - w {
            return 1;
        }
        if c + w != s {"""
    revised = """        if c > s {
            return 1;
        }
        if s - c != w {"""
    mixes.require(text.count(original) == 2, "expected two maintenance branches")
    text = text.replace(original, revised)
    # Compute all three pure options before testing them. Publish nothing
    # until all have succeeded. The checked payment path stays sequential.
    first = "        let a1 = add_wide(t.maintenance_scheduled, s);\n"
    rest = ["        let a2 = add_wide(t.maintenance_collected, c);\n",
            "        let a3 = add_wide(t.maintenance_waived, w);\n"]
    for line in rest:
        text = once(text, line, "")
    path.write_text(once(text, first, first + "".join(rest)))
    if mutants:
        controls(out / "rejection/mutants.py")


def prepare(base, out, mutants=None):
    room.prepare(base, out, mutants)
    specialize(out, mutants is not None)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("base", type=Path)
    p.add_argument("out", type=Path)
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--mutants", type=Path, help="original rejection/mutants.py for the archived run")
    mode.add_argument("--checkout", action="store_true", help="start from the pinned NiuePay checkout")
    args = p.parse_args()
    if args.checkout:
        pay.from_checkout(args.base, args.out)
        room.specialize(args.out, True)
        specialize(args.out, True)
    else:
        prepare(args.base, args.out, args.mutants)
