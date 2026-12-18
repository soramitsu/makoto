#!/usr/bin/env python3
"""Derive the opt-in valid-first experiment from the same delta archive as adaptive.py.

On the low-transition path each kind has one complete success condition.
Payment validity implies zero waiver, so conservation reduces to s == c.
After a failed condition, check conservation before reporting the kind or
flags error. No failed condition changes the totals.
"""
import argparse
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

import adaptive
import mixes

SOURCE = "src/reconciliation.mkt"
SOURCES = {
    **adaptive.SOURCES,
    SOURCE: "78ce45a29e47942fd7a2b771adcbd82fdbb9aa769f19f34f0d6c41ac92ee3be8",
}


def prepare(base, out):
    # The adaptive generator validates every input and pins the selector,
    # mixed path, public specification, proof helpers and benchmark drivers.
    with TemporaryDirectory() as tmp:
        pkg = Path(tmp) / "package"
        adaptive.prepare(base, pkg)
        path = pkg / SOURCE
        source = path.read_text()
        start = source.index("    let b0 =", source.index("fn record_room("))
        end = source.index("\n}", start)
        body = Path(__file__).with_suffix(".mkt").read_text().rstrip("\n")
        path.write_text(source[:start] + body + source[end:])
        mixes.require(mixes.digest(path) == SOURCES[SOURCE], "different valid-first source")
        shutil.copytree(pkg, out)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path, help="original delta archive")
    parser.add_argument("out", type=Path, help="new package directory")
    args = parser.parse_args()
    prepare(args.base, args.out)
