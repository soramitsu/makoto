"""Check the full bounded implication-extension loop from Rust and its source-derived choices."""
import argparse
from pathlib import Path
import re
import subprocess
import tempfile

from source_mutations import check_mutations

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parents[3] / "crates/kamotsu/src/native_proof/context.rs"
OUTPUT = HERE / "ContextImplicationSource.lean"


def production(source):
    start = source.index("pub(super) fn apply_implications")
    end = source.index("\n}", start) + 2
    return source[start:end]


def extract(source):
    block = production(source).removeprefix("pub(super) fn apply_implications")
    compact = re.sub(r"\s+", "", re.sub(r"//[^\n]*", "", block))
    rule = re.fullmatch(
        r"\(goal:&mutGoal\)\{ifgoal.hyps.len\(\)>=(\d+)\{return;\}"
        r"letmutknown:HashSet<_>=goal.hyps.iter\(\).map\(\|h\|h.term.clone\(\)\).collect\(\);"
        r"letmutfacts=Vec::new\(\);forhin&goal.hyps\{"
        r"ifletTerm::Infix\(Op::(Imp|And|Or),condition,consequence\)=&h.term\{"
        r"if(!?)known.contains\((condition|consequence).as_ref\(\)\)&&"
        r"known.insert\(\(\*\*(condition|consequence)\).clone\(\)\)\{"
        r'facts.push\(Hyp\{term:\(\*\*(condition|consequence)\).clone\(\),origin:"implicationelimination".into\(\),\}\);'
        r"ifgoal.hyps.len\(\)\+facts.len\(\)>=(\d+)\{break;\}\}\}\}goal.hyps.extend\(facts\);\}", compact)
    if rule is None:
        raise ValueError("the implication extension loop no longer matches its checked source layout")
    entry, op, neg, guard, remember, append, cap = rule.groups()
    tag = {"Imp":"imp", "And":"conj", "Or":"disj"}[op]
    side = {"condition":"a", "consequence":"b"}
    used = {guard, remember, append}
    first = "a" if "condition" in used else "_"
    second = "b" if "consequence" in used else "_"
    check = f"{side[guard]} {'∉' if neg else '∈'} known"
    return f"""-- Generated from context::apply_implications by context_implications.py.
namespace NativeProof.ContextImplication

inductive Op where
  | imp | conj | disj
deriving DecidableEq

def extendStep [DecidableEq α] (parts : α → Option (Op × α × α))
    (known : List α) (h : α) : Option (α × α) :=
  match parts h with
  | some (.{tag}, {first}, {second}) =>
      if {check} ∧ {side[remember]} ∉ known then some ({side[remember]}, {side[append]}) else none
  | _ => none

def scan [DecidableEq α] (parts : α → Option (Op × α × α))
    (known : List α) (used : Nat) : List α → List α
  | [] => []
  | h :: hs =>
      match extendStep parts known h with
      | none => scan parts known used hs
      | some (added, fact) =>
          fact :: (if used + 1 ≥ {cap} then [] else scan parts (added :: known) (used + 1) hs)

def extend [DecidableEq α] (parts : α → Option (Op × α × α)) (hyps : List α) : List α :=
  if hyps.length ≥ {entry} then hyps else hyps ++ scan parts hyps hyps.length hyps

end NativeProof.ContextImplication
"""


def check_compiled(source):
    probe = (HERE / "context_implication_probe.rs").read_text()
    with tempfile.TemporaryDirectory(prefix="makoto-context-implications-") as tmp:
        work = Path(tmp)
        path = work / "probe.rs"
        path.write_text(probe.replace("/* PRODUCTION FUNCTION */", production(source)))
        subprocess.run(["rustc", "--edition=2021", "-Dwarnings", path, "-o", work / "probe"], check=True)
        subprocess.run([work / "probe"], check=True)
    print("Checked seven compiled Rust cases including two cap exits and an absent antecedent.")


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
        raise ValueError("ContextImplicationSource.lean differs from the Rust loop")
    check_compiled(source)
    if args.mutations:
        cases = [
            ("if let Term::Infix(Op::Imp, condition, consequence)",
             "if let Term::Infix(Op::Or, condition, consequence)"),
            ("known.contains(condition.as_ref())", "!known.contains(condition.as_ref())"),
            ("known.contains(condition.as_ref())", "known.contains(consequence.as_ref())"),
            ("known.insert((**consequence).clone())", "known.insert((**condition).clone())"),
            ("term: (**consequence).clone()", "term: (**condition).clone()"),
            ("goal.hyps.len() + facts.len() >= 128", "goal.hyps.len() + facts.len() >= 129"),
        ]
        check_mutations(source, extract, OUTPUT.name, ["ContextImplicationSource", "ContextImplication"],
                        [(a, b, "ContextImplication") for a, b in cases])


if __name__ == "__main__":
    main()
