"""Compare the two-level drop and replacement matrix with the Core validator."""
from itertools import product
import subprocess
import tempfile
from pathlib import Path

import production

MODULES = ["DropJoins", "DropActions", "DropFlow", "DropCases", "DropRounds", "DropFrames", "DropLinear"]
NAMES = ["Drops." + name for name in """
initialized merged root_join clear_iff collapsed live vacant no_ancestor
performed changed accounted joined single atom exit skip brk cont Checks.collapse
Checks.branch Checks.seq Checks.loop Checks.goals safe
Cases.pair_layout Cases.root_layout Cases.normalized Cases.steps_ok Cases.checked
Cases.execution Cases.controls Cases.leak Cases.overwrite
Fields.unreadable Fields.release Fields.install Fields.bytes Fields.survivor
Cases.replacement Cases.nested_checked Cases.nested_safe
Linear.compressed Linear.preserved Linear.blocked Linear.outstanding Linear.leak
Linear.overwrite Linear.controls Linear.nested Linear.consumed
""".split()]


def generate(directory: Path, release: bool):
    with tempfile.TemporaryDirectory(prefix="drop-validator-") as work:
        exe = production.observer(Path(work), Path(__file__).resolve().with_suffix(".rs"),
                                  release, execution=True)
        compare(directory, subprocess.check_output([exe], text=True))


def compare(directory: Path, text: str):
    code = ["import DropCases", "import DropLinear", "open Makoto.S1.Drops"]
    lines = text.splitlines()
    count = 0
    cases = product(("false", "true"), range(8), range(8), range(8))
    for (refill, yes, no, last), line in zip(cases, lines[:1024], strict=True):
        args = f"{refill} {yes} {no} {last}"
        # Require the exact expected verdict independently of the Lean model.
        closing = yes if refill == "true" else 7 ^ yes
        accepted = yes == no and last == closing
        result = str(accepted).lower()
        if line != f"{args} {result}":
            raise ValueError(f"expected {args} {result}, observed {line!r}")
        count += int(accepted)
        code.append(f"example : Cases.probe {args} = {result} := by decide +kernel")
    print(f"Validator accepted {count} and refused {1024 - count} owner plans", flush=True)
    # Independently require both arms to unpack, preserve a full borrow,
    # restore a dropped field under a surviving sibling, or move the envelope.
    linear = ((shape, yes, no, last)
              for shape, ends in enumerate((1, 3, 3, 4, 4, 2))
              for yes, no, last in product(range(4 if shape == 0 else 2),
                                           range(4 if shape == 0 else 2), range(ends)))
    count = 0
    for (shape, yes, no, last), line in zip(linear, lines[1024:], strict=True):
        args = f"{shape} {yes} {no} {last}"
        accepted = ((shape == 0 and yes == no == 2) or
                    (1 <= shape <= 4 and yes == no == last == 0) or
                    (shape == 2 and yes == no == last == 1) or
                    (shape == 5 and yes == no == 0 and last == 1))
        result = str(accepted).lower()
        if line != f"linear {args} {result}":
            raise ValueError(f"expected linear {args} {result}, observed {line!r}")
        count += int(accepted)
        code.append(f"example : Linear.probe {args} = {result} := by decide +kernel")
    print(f"Validator accepted {count} and refused {80 - count} linear wrapper plans", flush=True)
    (directory / "DropMatrix.lean").write_text("\n".join(code) + "\n", encoding="utf-8")
