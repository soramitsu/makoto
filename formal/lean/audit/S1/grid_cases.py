"""Check nested loop inventories, byte guards and both sets of slice arguments."""

from chain_cases import generate_cases, probes
from grid_inputs import BYTE, CASES, SIZES


MODULES = [f"ObservedGrid{name}" for name, *_ in CASES]
NAMES = [f"Grid.Cases.{case}.{name}" for case, *_ in CASES
         for name in ("source", "matched", "valid", "correct")]
CONTROLS = [".".join(filter(None, ("Grid.Cases", case, edit, scope, name)))
            for case, _, _, _, edits in CASES
            for edit, _, _, _, failed, values, *_ in edits
            for scope, _, _ in probes(failed, values)
            for name in ("false_row", "rejected")]


def generate(directory, exe, work, controls, kamotsu):
    roots = {f"p{i}": n for i, n in enumerate(SIZES)}
    generate_cases(directory, exe, work, controls, kamotsu, "Grid", CASES, roots, byte=BYTE)
