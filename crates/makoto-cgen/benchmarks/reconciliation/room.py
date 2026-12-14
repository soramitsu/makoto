#!/usr/bin/env python3
"""Add a proved batch capacity check to the pinned 0.2 payment package."""
import argparse
from pathlib import Path
from textwrap import indent

import mixes
import pay

HERE = Path(__file__).resolve().parent
FIELDS = ("maintenance_receipts", "maintenance_scheduled.hi", "maintenance_collected.hi",
          "maintenance_waived.hi", "payment_receipts", "qualifying_payments.hi",
          "payment_collected.hi")


def rejection(driver, code):
    """Keep the original changes local to their functions. Add fast-loop controls."""
    text = driver.read_text()
    # Both add helpers and both row routines share some lines. Restrict the
    # original tests to the checked functions. Preserve the uniqueness check.
    before = '    text = target.read_text()\n'
    select = '''    original = target.read_text()
    start, end = 0, len(original)
    if m["function"] in ("reconciliation::record_one", "reconciliation::add_wide"):
        end = original.index("fn has_room(")
    if m["name"] == "reported-index-off-by-one":
        start = original.index("\\n    while i < len")
    text = original[start:end]
'''
    old = 'target.write_text(text.replace(m["old"], m["new"]))'
    new = 'target.write_text(original[:start] + text.replace(m["old"], m["new"]) + original[end:])'
    mixes.require(text.count(before) == text.count(old) == 1, "unexpected mutation driver")
    text = text.replace(before, select).replace(old, new)
    extra = []

    def case(name, function, anchor, replacement):
        mixes.require(code.count(anchor) == 1 and replacement != anchor, "changed control " + name)
        extra.append(dict(name=name, what="incorrect batch optimization for " + name,
                          file="src/reconciliation.mkt", function="reconciliation::" + function,
                          old=anchor, new=replacement))

    for field in FIELDS:
        case("ignore-" + field.replace(".", "-"), "has_room",
             f"    if t.{field} > limit {{\n        return false;\n    }}\n", "")
    case("drop-high-carry", "add_room", "    let nh = h + c;", "    let nh = h;")
    case("room-credit", "record_room", "add_room(t.maintenance_collected, c)",
         "add_room(t.maintenance_collected, s)")
    case("room-assessment", "record_room",
         "        if af != c {\n            return 3;\n        }\n"
         "        t.payment_receipts = t.payment_receipts + 1;",
         "        t.payment_receipts = t.payment_receipts + 1;")
    case("room-prefix", "record_batch", "                return Outcome { accepted: i as u64, code: code };",
         "                return Outcome { accepted: len as u64, code: code };")
    case("room-unguarded", "record_batch", "    if has_room(acc, len) {", "    if len > 0 {")
    case("room-last-write", "record_batch", "        t.payment_collected = acc.payment_collected;\n"
         "        return Outcome { accepted: len as u64, code: 0 };",
         "        return Outcome { accepted: len as u64, code: 0 };")
    driver.write_text(text.replace("MUTANTS = [", "MUTANTS = [\n" + "".join(
        "    " + repr(m) + ",\n" for m in extra)))


def specialize(out, mutants):
    path = out / "src/reconciliation.mkt"
    spec = out / "src/reconciliation.spec.mkt"
    text = path.read_text()
    start = text.index("pub fn record_batch(")
    head = text.index("    while i < len", start)
    end = text.index("\n}", head)
    # Derive both loops from one source. Reuse every accounting invariant,
    # prefix proof and writeback, changing just the row routine and its bound.
    fast = text[head:end]
    for old, new in [
        ("        decreases len - i",
         "        invariant enough(acc, len as int - i as int)\n        decreases len - i"),
        ("record_one(&mut acc,", "record_room(&mut acc,"),
        ("flags[i]);", "flags[i], len - i);"),
        ("    Outcome { accepted: len as u64, code: 0 }",
         "    return Outcome { accepted: len as u64, code: 0 };"),
    ]:
        mixes.require(fast.count(old) == 1, "changed checked loop " + old)
        fast = fast.replace(old, new)
    helpers = (HERE / "room.mkt").read_text()
    code = (text[:start] + helpers + "\n" + text[start:head]
            + "    if has_room(acc, len) {\n" + indent(fast, "    ") + "\n    }\n" + text[head:])
    path.write_text(code)
    spec.write_text(spec.read_text() + "\n" + (HERE / "room.spec.mkt").read_text())
    if mutants:
        rejection(out / "rejection/mutants.py", code)


def prepare(base, out, mutants=None):
    pay.prepare(base, out, mutants)
    specialize(out, mutants is not None)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    parser.add_argument("out", type=Path)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--mutants", type=Path, help="original rejection/mutants.py")
    group.add_argument("--checkout", action="store_true", help="read a pinned NiuePay source directory")
    args = parser.parse_args()
    if args.checkout:
        pay.from_checkout(args.base, args.out)
        specialize(args.out, True)
    else:
        prepare(args.base, args.out, args.mutants)
