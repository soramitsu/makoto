#!/usr/bin/env python3
"""Build an opt-in count-first fast path from the pinned NiuePay fixture."""
import argparse
from pathlib import Path

import grouped
import mixes
import pay
import room


def specialize(package):
    """Preserve the contract, the fallback row and error precedence."""
    source = package / "src/reconciliation.mkt"
    text = source.read_text()
    start = text.index("    if k == 0 {", text.index("fn record_room("))
    second = text.index("    if k == 1 {", start)
    other = text.index("    if c > 18446744073709551615 - w {", text.index("        return 0;", second))
    maintenance = text[start:second]
    payment = text[second:other]
    # Both count and flags errors return 2. Leave amount checks ahead
    # of both so a malformed amount still takes precedence.
    count = "        if n != 0 {\n            return 2;\n        }\n"
    flags = "        if b0 {"
    maintenance = grouped.once(grouped.once(maintenance, count, ""), flags, count + flags)
    text = text[:start] + payment + maintenance + text[other:]
    # These immutable reads are dominated by all eight shape checks
    # and i < len. The row arguments and proof assertions stay in order.
    first = "            let k = kind[i];\n"
    read = "            let n = count[i];\n"
    mixes.require(text.index(first) > text.index("    if has_room(acc, len) {"), "wrong loop")
    source.write_text(grouped.once(grouped.once(text, read, ""), first, read + first))


def prepare(base, out, mutants=None):
    grouped.prepare(base, out, mutants)
    specialize(out)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    parser.add_argument("out", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--mutants", type=Path, help="original rejection/mutants.py for the archived run")
    mode.add_argument("--checkout", action="store_true", help="start from the pinned NiuePay checkout")
    args = parser.parse_args()
    if args.checkout:
        pay.from_checkout(args.base, args.out)
        room.specialize(args.out, True)
        grouped.specialize(args.out, True)
        specialize(args.out)
    else:
        prepare(args.base, args.out, args.mutants)
