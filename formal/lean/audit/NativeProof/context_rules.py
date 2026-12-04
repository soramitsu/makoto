"""Lift the binding and comparison decisions used by the ordered context simplifier."""

import argparse
import re
from pathlib import Path

from source_mutations import check_mutations

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parents[3] / "crates/kamotsu/src/native_proof/context.rs"
OUTPUT = HERE / "ContextSource.lean"


def extract(source):
    compact = re.sub(r"\s+", "", re.sub(r"//[^\n]*", "", source))

    def single(pattern):
        matches = re.findall(pattern, compact)
        if len(matches) != 1:
            raise ValueError(f"expected one supported substitution rule matching {pattern}")
        return matches[0]

    negated = single(
        r"ifletTerm::Forall\(b,_,body\)=t\{if(!?)self.outer\.contains\(&b\.id\)\{"
        r"self.rewrite\(body,depth\+1\)\?;\}returnOk\(\(\)\);\}"
    )
    comparison = single(
        r"fnlearn\(&mutself,term:&Term\)\{ifletTerm::Infix\(Op::(Eq|Ne),lhs,rhs\)=term\{"
        r"ifletTerm::Var\(id\)=lhs.as_ref\(\)\{letmutavailable=MAX_VALUE;"
        r"ifself.outer.contains\(id\)&&self.size\(rhs,&mutavailable\)\{"
        r"self.values.entry\(\*id\).or_insert_with\(\|\|\(\(\*\*rhs\).clone\(\),MAX_VALUE-available\)\);\}\}\}\}"
    )
    decomposition = single(
        r"whileletSome\(mutterm\)=pending.pop\(\)\{ifletTerm::Infix\(Op::(And|Or),left,right\)=term"
        r"\{pending.push\(\*right\);pending.push\(\*left\);continue;\}ctx.rewrite\(&mutterm,0\)\?;"
        r"ifterm!=Term::True\{ctx.learn\(&term\);hyps.push\(Hyp\{term,origin:hyp.origin.clone\(\),\}\);\}\}"
        r"\}ctx.rewrite\(&mutgoal.claim,0\)\?;goal.hyps=hyps;"
    )
    return "\n".join([
        "/- Generated from the Rust context simplifier by context_rules.py. -/",
        "namespace NativeProof.ContextSubstitution", "",
        "def visitsQuantifier (isOuter : Bool) : Bool := " + ("!" if negated else "") + "isOuter",
        "def learnedRelation (l r : α) : Prop := " + ("l = r" if comparison == "Eq" else "l ≠ r"),
        "def splitRelation (p q : Prop) : Prop := " + ("p ∧ q" if decomposition == "And" else "p ∨ q"),
        "", "end NativeProof.ContextSubstitution", "",
    ])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--mutations", action="store_true")
    args = parser.parse_args()
    source = SOURCE.read_text()
    expected = extract(source)
    if args.write:
        OUTPUT.write_text(expected)
    elif OUTPUT.read_text() != expected:
        raise SystemExit("ContextSource.lean does not match Rust substitution rules")
    if args.mutations:
        cases = [
            ("if !self.outer.contains(&b.id)", "if self.outer.contains(&b.id)", "ContextSubstitution"),
            ("if let Term::Infix(Op::Eq, lhs, rhs)", "if let Term::Infix(Op::Ne, lhs, rhs)", "ContextSubstitution"),
            ("if let Term::Infix(Op::And, left, right)", "if let Term::Infix(Op::Or, left, right)", "ContextSubstitution"),
        ]
        check_mutations(source, extract, OUTPUT.name, ["ContextSource", "ContextSubstitution"], cases)


if __name__ == "__main__":
    main()
