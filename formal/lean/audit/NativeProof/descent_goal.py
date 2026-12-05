"""Read the integer tuple decrease built for Ukehi self-calls and loop back edges."""

import argparse
import re
from pathlib import Path

from source_mutations import check_mutations

HERE = Path(__file__).resolve().parent
UKEHI = HERE.parents[3] / "crates/ukehi/src"
OUTPUT = HERE / "MeasureSource.lean"


def compact(s):
    return re.sub(r"\s+", "", re.sub(r"//[^\n]*", "", s))


def extract(source):
    rust = compact(source)
    match = re.search(
        r"fndescent_claim\(new:&\[Term\],old:&\[Term\]\)->Term\{letmutdisjuncts=Vec::new\(\);"
        r"forjin0\.\.new.len\(\).min\(old.len\(\)\)\{letmutparts=Vec::new\(\);"
        r"forkin0\.\.(j|0)\{parts.push\(eq\(new\[k\].clone\(\),old\[k\].clone\(\)\)\);\}"
        r"parts.push\(le\(int\((-?\d+)\),old\[j\].clone\(\)\)\);"
        r"parts.push\((lt|le)\(new\[j\].clone\(\),old\[j\].clone\(\)\)\);"
        r"disjuncts.push\(conj_keep\(parts\)\);\}disj\(disjuncts\)\}", rust)
    if match is None:
        raise ValueError("unsupported decrease-claim construction")
    prefix, lower, op = match.groups()
    for name, tag in [("eq", "Eq"), ("lt", "Lt"), ("le", "Le"), ("and", "And")]:
        if f"pubfn{name}(a:Term,b:Term)->Term{{infix(Op::{tag},a,b)}}" not in rust:
            raise ValueError(f"changed term constructor {name}")
    combinators = {}
    for name, ident, comb in [("conj_keep", "True", "and(t,acc)"), ("disj", "False", "infix(Op::Or,t,acc)")]:
        m = re.search(r"pubfn" + name + r"\(parts:Vec<Term>\)->Term\{letmutit=parts.into_iter\(\).rev\(\);"
                      r"matchit.next\(\)\{None=>Term::(True|False),Some\(last\)=>it.fold\(last,\|acc,t\|"
                      + re.escape(comb) + r"\),\}\}", rust)
        if not m:
            raise ValueError(f"unsupported term fold {name}")
        combinators[name] = m[1]
    return f"""-- Generated from Ukehi's descent_claim, conj_keep and disj.
namespace NativeProof.Measure

def grouped (empty : Prop) (op : Prop → Prop → Prop) (parts : List Prop) : Prop :=
  match parts.reverse with
  | [] => empty
  | last :: more => more.foldl (fun acc t => op t acc) last

def claim (n : Nat) (new old : Nat → Int) : Prop :=
  grouped {combinators['disj']} Or ((List.range n).map fun j =>
    grouped {combinators['conj_keep']} And (((List.range {prefix}).map fun k => new k = old k) ++
      [({lower} : Int) ≤ old j, new j {'<' if op == 'lt' else '≤'} old j]))

end NativeProof.Measure
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--mutations", action="store_true")
    args = parser.parse_args()
    source = "\n".join((UKEHI / f).read_text() for f in ["symex.rs", "term.rs"])
    result = extract(source)
    if args.write:
        OUTPUT.write_text(result)
    elif result != OUTPUT.read_text():
        raise ValueError("MeasureSource.lean differs from Ukehi; regenerate and review")
    if args.mutations:
        cases = [
            ("for k in 0..j {\n            parts.push", "for k in 0..0 {\n            parts.push"),
            ("parts.push(le(int(0), old[j]", "parts.push(le(int(-1), old[j]"),
            ("parts.push(lt(new[j]", "parts.push(le(new[j]"),
            ("None => Term::False,\n        Some(last) => it.fold(last, |acc, t| infix(Op::Or", "None => Term::True,\n        Some(last) => it.fold(last, |acc, t| infix(Op::Or"),
        ]
        check_mutations(source, extract, OUTPUT.name, ["MeasureSource", "Measure"],
                        [(a, b, "Measure") for a, b in cases])


if __name__ == "__main__":
    main()
