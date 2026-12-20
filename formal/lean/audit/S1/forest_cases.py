"""Check complete printed and typed inventories for nested mixed calls."""

from chain_cases import generate_cases
from forest_inputs import CASES, SIZES


MODULES = [f"ObservedForest{name}" for name, *_ in CASES]
NAMES = [f"Forest.Cases.{case}.{name}" for case, *_ in CASES
         for name in ("source", "matched", "valid", "correct")]
CONTROLS = [f"Forest.Cases.{case}.{edit}.{name}" for case, _, _, _, edits in CASES
            for edit, *_ in edits for name in ("false_row", "rejected")]


def generate(directory, exe, work, controls, kamotsu):
    roots = {f"p{i}": n for i, n in enumerate(SIZES)}
    generate_cases(directory, exe, work, controls, kamotsu, "Forest", CASES, roots)
