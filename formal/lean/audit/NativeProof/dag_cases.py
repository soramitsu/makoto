"""Reproduce direct, contextual and recursive lowering audits in disposable packages."""

import argparse
import subprocess
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True
import source_witness

AUDIT = Path(__file__).with_name("dag_witness.py")
GOAL = "balance::lower#d.lemma.1"

SPLIT = """pub lemma lower(x: int, y: int)
    requires (2 * x + y >= 0 || 3 * x + y >= 0) && x - y >= 0
    ensures x >= 0
{}
"""
CONTEXT = """pub lemma lower(x: int, y: int)
    requires scale(x) + y >= 0
    requires x - y >= 0
    ensures x >= 0
{}
"""
DIVISION = """pub lemma lower(x: int, y: int)
    requires 2 * (5 * (x / 5) + (x % 5)) + y >= 0
    requires x - y >= 0
    ensures x >= 0
{}
"""
EQUIVALENCE = """pub lemma lower(x: int, y: int, p: bool)
    requires p <==> 2 * x + y >= 0
    requires p
    requires x - y >= 0
    ensures x >= 0
{}
"""
TALLY = """pub spec fn tally(n: int) -> int
    decreases n
{ if n <= 0 { 0 } else { tally(n-1) + 1 } }
"""
STEP = """pub lemma lower(n: int, y: int)
    requires n > 0
    requires tally(n - 1) + y >= 0
    ensures tally(n) + y >= 1
{}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--harness", type=Path, help="prebuilt kamotsu unit-test executable")
    parser.add_argument("--runner", type=Path, help="prebuilt native_kernel_audit example")
    args = parser.parse_args()
    cases = [
        ("direct", "", SPLIT, ["--release", "--controls"]),
        (
            "contextual",
            "pub spec fn scale(x: int) -> int { 2 * x }\n",
            CONTEXT,
            ["--selector", "contextual"],
        ),
        ("division", "", DIVISION, ["--selector", "contextual"]),
        ("equivalence", "", EQUIVALENCE, ["--selector", "direct"]),
        ("recursive", TALLY, STEP, ["--selector", "recursive", "--controls"]),
    ]
    with tempfile.TemporaryDirectory(prefix="makoto-lowering-cases-") as tmp:
        for name, definitions, source, selection in cases:
            pkg = Path(tmp) / name
            source_witness.package(pkg, 2, "x >= 0")
            (pkg / "src/balance.proof.mkt").write_text(source)
            if definitions:
                (pkg / "src/balance.spec.mkt").write_text(definitions)
            command = [
                sys.executable,
                "-B",
                AUDIT,
                "--package",
                pkg,
                "--goal",
                GOAL,
                *selection,
            ]
            if args.runner:
                command += ["--runner", args.runner.resolve(strict=True)]
            if args.harness:
                command += ["--harness", args.harness.resolve(strict=True)]
            subprocess.run(command, check=True)


if __name__ == "__main__":
    main()
