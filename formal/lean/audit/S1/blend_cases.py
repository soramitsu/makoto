"""Check signed accumulation across nested loops and correlated branch reads."""

from blend_inputs import ARRAYS, BYTE, CASES, GUARDED, SIZES
from chain_cases import generate_cases, probes


MODULES = [f"ObservedBlend{name}" for name, *_ in CASES]
NAMES = [f"Blend.Cases.{case}.{name}" for case, *_ in CASES
         for name in ("source", "matched", "valid", "correct")]
NAMES.extend(f"Blend.Cases.{case}.requires_history" for case in GUARDED)
CONTROLS = [".".join(filter(None, ("Blend.Cases", case, edit, scope, name)))
            for case, _, _, _, edits in CASES
            for edit, _, _, _, failed, values, *_ in edits
            for scope, _, _ in probes(failed, values)
            for name in ("false_row", "rejected")]


def generate(directory, exe, work, controls, kamotsu):
    roots = {f"p{i}": n for i, n in enumerate(SIZES)}
    generate_cases(directory, exe, work, controls, kamotsu, "Blend", CASES, roots,
                   byte=BYTE, signed=True, guarded=GUARDED, arrays=ARRAYS)
