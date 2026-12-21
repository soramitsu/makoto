"""Replay nested sums and strict byte comparisons over the full production inventories."""

from chain_cases import generate_cases, probes
from nest_inputs import BYTE, BYTE_ROOTS, CASES, SIZES


MODULES = [f"ObservedNest{name}" for name, *_ in CASES]
NAMES = [f"Nest.Cases.{case}.{name}" for case, *_ in CASES
         for name in ("source", "matched", "valid", "correct")]
CONTROLS = [".".join(filter(None, ("Nest.Cases", case, edit, scope, name)))
            for case, _, _, _, edits in CASES
            for edit, _, _, _, failed, values, *_ in edits
            for scope, _, _ in probes(failed, values)
            for name in ("false_row", "rejected")]


def generate(directory, exe, work, controls, kamotsu):
    roots = {f"p{i}": n for i, n in enumerate(SIZES)}
    generate_cases(directory, exe, work, controls, kamotsu, "Nest", CASES, roots,
                   byte=BYTE, byte_roots=BYTE_ROOTS)
