"""Check live guard reads, nested branch arms and post-branch continuations."""

from chain_cases import generate_cases
from dispatch_inputs import BYTE, CASES, SIZES


MODULES = [f"ObservedDispatch{name}" for name, *_ in CASES]
NAMES = [f"Dispatch.Cases.{case}.{name}" for case, *_ in CASES
         for name in ("source", "matched", "valid", "correct")]
CONTROLS = [f"Dispatch.Cases.{case}.{edit}.{name}" for case, _, _, _, edits in CASES
            for edit, *_ in edits for name in ("false_row", "rejected")]


def generate(directory, exe, work, controls, kamotsu):
    roots = {f"p{i}": n for i, n in enumerate(SIZES)}
    generate_cases(directory, exe, work, controls, kamotsu, "Dispatch", CASES, roots, byte=BYTE)
