"""Check the vector slice match and lift its Rust side conditions into VectorSlice.lean.

This compares a small reviewed Rust shape and its term constructors. It
does not establish the semantics of arbitrary Rust or its execution.
"""
import argparse
from pathlib import Path

from evidence_decoder import item, require, tokens

HERE = Path(__file__).resolve().parent
CRATES = HERE.parents[3] / "crates"

MATCH = """
use super::{applied, R};
use ukehi::term::{and, int, le, lt, seq_len, Carrier, Op, Term};
use ukehi::Goal;
fn carrier<'a>(goal: &'a Goal, arg: &Term) -> Option<&'a Carrier> {
  let Term::Var(id) = arg else { return None };
  let mut declarations = goal.binders.iter().filter(|b| b.bv.id == *id);
  let first = declarations.next()?;
  declarations.next().is_none().then_some(&first.carrier)
}
fn sufficient(goal: &Goal) -> Option<Term> {
  let Term::Infix(Op::Gt, len, zero) = &goal.claim else { return None; };
  if zero.as_ref() != &int(0) { return None; }
  let [window] = applied(len, "Makoto.Seq.len")? else { return None; };
  let [elems, lo, hi] = applied(window, "Makoto.V2.list_slice")? else { return None; };
  let Term::Proj(vector, field) = elems else { return None; };
  if field != "elems" || !matches!(carrier(goal, vector)?, Carrier::Vector(t) if **t == Carrier::Int)
      || carrier(goal, lo)? != &Carrier::Int || carrier(goal, hi)? != &Carrier::Int {
    return None;
  }
  Some(CONDITION)
}
pub(super) fn prepare(goal: &Goal) -> R<Goal> {
  let claim = sufficient(goal).ok_or("no direct nonempty vector slice claim")?;
  Ok(Goal {claim, ..goal.clone()})
}
"""


def constructors():
    front = (CRATES / "kamotsu/src/native_proof/linear4.rs").read_text()
    require(item(front, "prepare_vector_slice"),
            "pub(super) fn prepare_vector_slice(goal:&Goal)->R<Goal>{vector_slice::prepare(goal)}")
    require(item(front, "applied<'t>"), """
        pub(super) fn applied<'t>(t: &'t Term, head:&str)->Option<&'t [Term]> {
          match t {
            Term::App(h,args) if matches!(h.as_ref(),Term::Const(c) if *c == head) => Some(args),
            _ => None,
          }
        }""")
    term = (CRATES / "ukehi/src/term.rs").read_text()
    for name, op in (("le", "Le"), ("lt", "Lt"), ("and", "And")):
        require(item(term, name), f"pub fn {name}(a:Term,b:Term)->Term{{infix(Op::{op},a,b)}}")
    require(item(term, "infix"), "pub fn infix(op:Op,a:Term,b:Term)->Term{Term::Infix(op,Box::new(a),Box::new(b))}")
    require(item(term, "int"), "pub fn int(v:impl Into<BigInt>)->Term{Term::Int(v.into())}")
    require(item(term, "seq_len"), 'pub fn seq_len(e:Term)->Term{app1("Makoto.Seq.len",e)}')
    require(item(term, "app1"), "pub fn app1(c:&'static str,a:Term)->Term{app(Term::Const(c),vec![a])}")
    require(item(term, "app"), "pub fn app(head:Term,args:Vec<Term>)->Term{Term::App(Box::new(head),args)}")


def lift(source):
    actual = tokens(source)
    before, after = map(tokens, MATCH.split("CONDITION"))
    if actual[:len(before)] != before or actual[-len(after):] != after:
        raise ValueError("changed vector slice selection, carrier checks, or goal construction")
    stream = actual[len(before):-len(after)]

    def consume(text):
        need = tokens(text)
        if stream[:len(need)] != need:
            return False
        del stream[:len(need)]
        return True

    def parse():
        for rust, lean in (("lo.clone()", "lo"), ("hi.clone()", "hi"), ("int(0)", "0"),
                           ("seq_len(elems.clone())", "len v.elems")):
            if consume(rust):
                return lean
        for rust, op in (("and(", "∧"), ("le(", "≤"), ("lt(", "<")):
            if consume(rust):
                left = parse()
                if not consume(","):
                    raise ValueError("missing operand")
                right = parse()
                consume(",")
                if not consume(")"):
                    raise ValueError("wrong arity")
                return f"({left} {op} {right})"
        raise ValueError("unsupported vector slice term")

    result = parse()
    if stream:
        raise ValueError("unconsumed vector slice tokens")
    return f"def production (v : Vec Int) (lo hi : Int) : Prop :=\n  {result}\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mutations", action="store_true")
    args = parser.parse_args()
    constructors()
    source = (CRATES / "kamotsu/src/native_proof/linear4/vector_slice.rs").read_text().split("#[cfg(test)]")[0]
    expected = lift(source)
    if (HERE / "VectorSlice.lean").read_text().count(expected) != 1:
        raise ValueError("stale vector slice side conditions")
    if args.mutations:
        changes = [
            ("declarations.next().is_none()", "true"),
            ("b.bv.id == *id", "b.bv.id != *id"),
            ("Carrier::Vector(t)", "Carrier::List(t)"),
            ("carrier(goal, hi)?", "carrier(goal, lo)?"),
            ("Op::Gt", "Op::Ge"), ("!= &int(0)", "!= &int(1)"),
            ("[elems, lo, hi]", "[elems, hi, lo]"), ('"elems"', '"cap"'),
            ("Makoto.V2.list_slice", "Makoto.Seq.subrange"),
            ("le(int(0), lo.clone())", "le(int(0), hi.clone())"),
            ("lt(lo.clone(), hi.clone())", "le(lo.clone(), hi.clone())"),
            ("le(hi.clone(), seq_len", "le(lo.clone(), seq_len"),
            ("..goal.clone()", "hyps: vec![], ..goal.clone()"),
        ]
        for old, new in changes:
            if source.count(old) != 1:
                raise ValueError(f"stale vector slice mutation {old}")
            try:
                actual = lift(source.replace(old, new))
            except ValueError:
                continue
            if actual == expected:
                raise ValueError(f"undetected vector slice mutation {old}")
        print(f"Vector slice selection and side conditions checked, {len(changes)} mutations detected")


if __name__ == "__main__":
    main()
