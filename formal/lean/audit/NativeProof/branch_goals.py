"""Read Ukehi's plain assertion, executable branch guards and guarded join rules."""

import argparse
import hashlib
from pathlib import Path

from source_mutations import check_mutations

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parents[3] / "crates/ukehi/src/symex.rs"
OUTPUT = HERE / "BranchGoalSource.lean"
BRANCH = "(eq(ct.clone(), Term::BTrue), then_block), (eq(ct, Term::BFalse), else_block)"
CONDITIONS = [
    (BRANCH, BRANCH.replace("BFalse", "BTrue"), "elseMatchesFalse"),
    ("imp(c.clone(), h.term.clone())", "and(c.clone(), h.term.clone())", "guardFacts"),
    ("imp(c.clone(), eq(v.clone(), vi))", "and(c.clone(), eq(v.clone(), vi))", "guardJoins"),
    ("out.fact(disj(s.iter().map", "out.fact(conj(s.iter().map", "someArm"),
]
RAISE = 'self.raise(st, key, Class::Assert, span, format!("assertion `{}`", self.desc(prop)), Some(hint.clone()), claim.clone());'
FACT = 'st.fact(claim, format!("s{s}: assertion"));'
PAD = "\n                "
ORIGINAL = RAISE + PAD + FACT
WRONG = FACT.replace("st.fact(claim,", "st.fact(claim.clone(),") + PAD + RAISE.replace("claim.clone()", "claim")
CONDITIONS.append((ORIGINAL, WRONG, "snapshotFirst"))

# These slices include the arm filtering, fact snapshot, scope, conditional
# polarity, order of local observations and successful successor assembly.
SECTIONS = [
    ("    fn join(", "\n    // ---", "68d51e4319b26c5ca714ded837adb31c8def7c10227fd4a55623a75eafe461e6"),
    ("            StmtKind::If { cond, then_block, else_block } => {", "            StmtKind::Switch",
     "e6bcc312b9aeecfe1dab56bef5df7fb01e52e48855c3656498cc1c426279d149"),
    ("    pub fn raise(", "    pub fn env(", "63d9c7b0bd893905206f5951e153ae11d8622a17ff7d77468341096f8f254358"),
    ("            GhostKind::Assert { prop, hint } => {", "            GhostKind::AssertBy",
     "28ced7431dbaff57367019a924b8004b37ea2d28783e8d64fa3848f86864f048"),
]


def extract(source):
    settings = {}
    for old, new, field in CONDITIONS:
        settings[field] = new not in source
        if not settings[field]:
            source = source.replace(new, old, 1)
    for start, stop, digest in SECTIONS:
        a = source.index(start)
        code = source[a:source.index(stop, a)]
        if hashlib.sha256(code.encode()).hexdigest() != digest:
            raise ValueError(f"unsupported Ukehi execution rule: {start.strip()}")
    lines = ["-- Generated from symex.rs by branch_goals.py.", "namespace NativeProof.BranchGoal", ""]
    lines += [f"def {name} : Bool := {str(value).lower()}" for name, value in settings.items()]
    return "\n".join([*lines, "", "end NativeProof.BranchGoal", ""])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--mutations", action="store_true")
    args = parser.parse_args()
    source = SOURCE.read_text()
    model = extract(source)
    if args.write:
        OUTPUT.write_text(model)
    elif model != OUTPUT.read_text():
        raise ValueError("source goal rules differ; regenerate and review")
    if args.mutations:
        check_mutations(source, extract, OUTPUT.name, ["BranchGoalSource", "BranchGoal"],
                        [(a, b, "BranchGoal") for a, b, _ in CONDITIONS])


if __name__ == "__main__":
    main()
