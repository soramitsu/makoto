"""Extract Ukehi's invariant obligation order, loop guard polarities and rank direction."""

import argparse
import hashlib
from pathlib import Path

from source_mutations import check_mutations

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parents[3] / "crates/ukehi/src/symex.rs"
OUTPUT = HERE / "LoopGoalSource.lean"


def ordered_claim(state, category, description, label):
    raise_line = (f'self.raise(&{state}, key, Class::{category}, inv.span, '
                  f'format!("invariant {{}} {description}: `{{}}`", j + 1, self.desc(&inv.prop)), None, claim.clone());')
    fact_line = f'{state}.fact(claim, format!("invariant {{}} {label}", j + 1));'
    pad = "\n                "
    return (raise_line + pad + fact_line,
            fact_line.replace("(claim,", "(claim.clone(),") + pad + raise_line.replace("claim.clone()", "claim"))


CHOICES = [
    (*ordered_claim("e", "InvariantEntry", "holds on entry", "on entry"), "entryBefore"),
    (*ordered_claim("back", "InvariantPreserved", "is preserved", "re-established"), "backBefore"),
    ('t.fact(eq(ct.clone(), Term::BTrue), format!("s{site}: loop condition holds"))',
     't.fact(eq(ct.clone(), Term::BFalse), format!("s{site}: loop condition holds"))', "backTrue"),
    ('f.fact(eq(ct, Term::BFalse), format!("s{site}: loop condition fails"))',
     'f.fact(eq(ct, Term::BTrue), format!("s{site}: loop condition fails"))', "exitFalse"),
    ("descent_claim(&m1, &m0)", "descent_claim(&m0, &m1)", "newFirst"),
]


def extract(source):
    start = source.index("    fn while_(")
    body = source[start:source.index("\n    // -----", start)]
    choices = {}
    for original, changed, field in CHOICES:
        if body.count(original) + body.count(changed) != 1:
            raise ValueError(f"unsupported loop construction for {field}")
        choices[field] = original in body
        body = body.replace(changed, original)
    if hashlib.sha256(body.encode()).hexdigest() != "60f7f97e6e27c4eec63d2164aa5ffb1c5f1cb6372e95d2c91ef9c6a976f18b3e":
        raise ValueError("review the changed loop obligation construction")
    lines = ["-- Generated from Ukehi's while_ by loop_goals.py.", "namespace NativeProof.LoopGoal", ""]
    lines += [f"def {field} : Bool := {str(value).lower()}" for field, value in choices.items()]
    return "\n".join([*lines, "", "end NativeProof.LoopGoal", ""])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--mutations", action="store_true")
    args = parser.parse_args()
    source = SOURCE.read_text()
    result = extract(source)
    if args.write:
        OUTPUT.write_text(result)
    elif result != OUTPUT.read_text():
        raise ValueError("loop goal model differs from Ukehi")
    if args.mutations:
        check_mutations(source, extract, OUTPUT.name, ["LoopGoalSource", "LoopGoal"],
                        [(a, b, "LoopGoal") for a, b, _ in CHOICES])


if __name__ == "__main__":
    main()
