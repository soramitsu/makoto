"""Replay mixed calls before, inside and after independently scaled loops."""

from chain_cases import generate_cases
from interleave_inputs import CASES, SIZES


MODULES = [f"ObservedInterleave{name}" for name, *_ in CASES]
NAMES = [f"Interleave.Cases.{case}.{name}" for case, *_ in CASES
         for name in ("source", "matched", "valid", "correct")]
CONTROLS = [f"Interleave.Cases.{case}.{edit}.{name}" for case, _, _, _, edits in CASES
            for edit, *_ in edits for name in ("false_row", "rejected")]


def generate(directory, exe, work, controls, kamotsu):
    roots = {f"p{i}": n for i, n in enumerate(SIZES)}
    generate_cases(directory, exe, work, controls, kamotsu, "Interleave", CASES, roots)
