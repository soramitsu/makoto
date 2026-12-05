"""Refute three changes to the linked conditional return and fatal Darwin call."""

import argparse
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from saniwa.guard_goals import generate
from release.acyclic_progress import compile_module


def check(image, core, out):
    out.mkdir(parents=True, exist_ok=True)
    controls = {}
    generate(image, core, controls=controls)
    source = ["import Lean"]
    for label, claim in controls.items():
        source += [f"theorem {label} : ¬ ({claim}) := by", "  intro h",
                   "  have bad := h (fun _ => 0) 0 (fun x => x)", "  contradiction"]
    compile_module(out.resolve(), "GuardCounterexamples", "\n".join(source)+"\n", [out.resolve()])
    return sorted(controls)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("image", "core", "out"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    print(check(args.image, args.core, args.out))
