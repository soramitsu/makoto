#!/usr/bin/env python3
"""Materialize a disposable carry experiment from a pinned 0.2 benchmark run."""
import argparse
import json
from pathlib import Path
import shutil

import mixes

HERE = Path(__file__).resolve().parent


def check_original(package, *, source_only=False):
    folder = mixes.READERS / "baseline_checks"
    pins = json.loads((folder / "proofs.json").read_bytes())
    args = (["source-tree", package, pins["tree"]] if source_only else
            ["source", package, folder / "syntax.json", pins["tree"], pins["core"]])
    mixes.arm.run_checker("reconciliation/baseline_checks", args, ())


def prepare(base, out, mutants=None):
    mixes.check_inputs(base, mixes.rebuilt_fixture(base))
    package = base / "package"
    check_original(package)
    materialize(package, base, out, mutants)


def materialize(package, drivers, out, mutants):
    original = (package / "src/reconciliation.mkt").read_bytes()
    function = (HERE / "carry.mkt").read_bytes()
    start = original.index(b"fn add_wide(")
    end = original.index(b"\n}\n", start) + 3
    signature = original[start:original.index(b"\n{\n", start) + 3]
    mixes.require(function.startswith(signature) and function.endswith(b"\n}\n")
                  and function.count(b"\n}\n") == 1, "changed add_wide contract or extent")
    out.mkdir()
    shutil.copyfile(package / "Kamotsu.toml", out / "Kamotsu.toml")
    shutil.copytree(package / "src", out / "src")
    (out / "src/reconciliation.mkt").write_bytes(original[:start] + function + original[end:])
    (out / "selfcheck").mkdir()
    for name in ("selfcheck.rs", "oracles.rs", "timing.rs"):
        shutil.copyfile(drivers / name, out / "selfcheck" / name)

    if mutants:
        # Adapt just the changed carry expression. When c is one, nl is at
        # most 2^64 - 2 and the extra unit is observable without wrapping.
        mixes.require(mixes.digest(mutants) ==
                      "b7a9e7467995c6069262f5d57f54534a4e50c484cf161c212228856121fb3f0e",
                      "unexpected rejection driver")
        text = mutants.read_text(encoding="utf-8")
        for old, new in [
            ("let nl = l - (18446744073709551615 - v) - 1;", "let r = Wide { hi: nh, lo: nl };"),
            ("let nl = l - (18446744073709551615 - v);", "let r = Wide { hi: nh, lo: nl +% c };"),
        ]:
            mixes.require(text.count(old) == 1, "unexpected carry control")
            text = text.replace(old, new)
        (out / "rejection").mkdir()
        (out / "rejection/mutants.py").write_text(text, encoding="utf-8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--mutants", type=Path, help="original rejection/mutants.py for run.py --mutations")
    args = parser.parse_args()
    prepare(args.base, args.out, args.mutants)
