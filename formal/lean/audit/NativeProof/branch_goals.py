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
    ("if self.in_model() {\n            return;", "if !self.in_model() {\n            return;", "skipModelDrafts"),
    ("h.origin == SYMBOLIC_MODEL", "h.origin != SYMBOLIC_MODEL", "preserveModelOrigin"),
    ("observations: incoming.observations.clone()", "observations: s[0].2.observations.clone()", "incomingOnly"),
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
# The test-only case_bindings snapshot reads the pre-assertion state and
# does not mutate it. Nested model executions suppress duplicate drafts.
# A join propagates only dominating observations and must never turn a
# guarded model fact into an ordinary premise by decorating its origin.
SECTIONS = [
    ("    fn join(", "\n    // ---", "d59b6ab853dfe7d9e7d1f449b23c4103981da416e82721c71b7c7b7a29378818"),
    ("            StmtKind::If { cond, then_block, else_block } => {", "            StmtKind::Switch",
     "e6bcc312b9aeecfe1dab56bef5df7fb01e52e48855c3656498cc1c426279d149"),
    ("    pub fn raise(", "    pub fn env(", "4ca582b7863be15e6326e6092573e6657e6242d0ae27b3fb51d1a41c856d6c86"),
    ("            GhostKind::Assert { prop, hint } => {", "            GhostKind::AssertBy",
     "a962d32f9b6a41e08f955f4b8b89b08f62400994e2fd2749494c466d4b5e981f"),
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
