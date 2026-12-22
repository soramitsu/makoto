"""Check the field-slice matcher and lift its three comparison constructors."""

import argparse
from pathlib import Path

from evidence_decoder import item, require, tokens
import vector_slice

HERE = Path(__file__).resolve().parent
CRATES = HERE.parents[3] / "crates"
LINEAR = CRATES / "kamotsu/src/native_proof/linear4.rs"

# Review the path, carrier, search and reconstruction code together.
# CONDITION below is read from the actual Rust term constructors.
MATCH = """
use super::{applied, R};
use ukehi::term::{and, int, le, lt, seq_len, Carrier, Op, Term};
use ukehi::{DefinitionBodies, Goal};
const MAX_FIELDS: usize = 32;
fn variable<'a>(goal: &'a Goal, t: &Term) -> Option<&'a Carrier> {
  let Term::Var(id) = t else { return None };
  let mut declarations = goal.binders.iter().filter(|b| b.bv.id == *id);
  let first = declarations.next()?;
  declarations.next().is_none().then_some(&first.carrier)
}
fn list_field(goal: &Goal, definitions: &DefinitionBodies, mut t: &Term) -> Option<()> {
  let mut path = Vec::new();
  while let Term::Proj(parent, name) = t {
    if path.len() == MAX_FIELDS { return None; }
    path.push(name);
    t = parent;
  }
  if path.is_empty() { return None; }
  let mut carrier = variable(goal,t)?;
  for field in path.into_iter().rev() {
    let fields = definitions.datatypes().fields(carrier)?;
    let mut matches = fields.iter().filter(|(name, _)| name == field);
    carrier = &matches.next()?.1;
    if matches.next().is_some() { return None; }
  }
  matches!(carrier,Carrier::List(element) if **element == Carrier::Int).then_some(())
}
fn field_length(goal: &Goal, list: &Term) -> Option<Term> {
  let length = seq_len(list.clone());
  let mut visits = super::MAX_VISITS;
  let mut stack = Vec::new();
  for hyp in &goal.hyps {
    stack.push(&hyp.term);
    while let Some(t) = stack.pop() {
      visits = visits.checked_sub(1)?;
      match t {
        Term::Infix(Op::And,a,b) => {stack.push(b); stack.push(a);}
        Term::Infix(Op::Eq,lhs,rhs) if **lhs == length => {
          if let Term::Int(n) = rhs.as_ref() {
            if n.sign() != num_bigint::Sign::Minus {return Some(rhs.as_ref().clone());}
          }
        }
        _ => {}
      }
    }
  }
  None
}
fn sufficient(goal: &Goal,definitions:&DefinitionBodies) -> Option<Term> {
  let Term::Infix(Op::Gt,len,zero) = &goal.claim else {return None;};
  if **zero != int(0) {return None;}
  let [window] = applied(len,"Makoto.Seq.len")? else {return None;};
  let [list,lo,hi] = applied(window,"Makoto.V2.list_slice")? else {return None;};
  list_field(goal,definitions,list)?;
  if variable(goal,lo)? != &Carrier::Int || variable(goal,hi)? != &Carrier::Int {return None;}
  let n = field_length(goal,list)?;
  Some(CONDITION)
}
pub(super) fn prepare(goal:&Goal,definitions:&DefinitionBodies)->R<Goal> {
  let claim = sufficient(goal,definitions).ok_or("no nonempty slice of a known record field")?;
  Ok(Goal {claim, ..goal.clone()})
}
"""


def constructors():
    vector_slice.constructors()
    front = LINEAR.read_text()
    if front.count("const MAX_VISITS: usize = 1 << 18;") != 1:
        raise ValueError("changed field search visit budget")
    require(item(front, "prepare_field_slice"), """
        pub(super) fn prepare_field_slice(goal:&Goal,definitions:&DefinitionBodies)->R<Goal> {
          field_slice::prepare(goal,definitions)
        }""")
    ukehi = CRATES / "ukehi/src"
    require(item((ukehi / "unfold.rs").read_text(), "datatypes"),
            "pub fn datatypes(&self) -> &crate::Datatypes { &self.datatypes }")
    require(item((ukehi / "datatype.rs").read_text(), "fields"), """
        pub fn fields(&self,c:&Carrier)->Option<&[(String,Carrier)]>{
          self.records.get(c).map(Vec::as_slice)
        }""")


def lift(source):
    actual = tokens(source)
    start, end = map(tokens, MATCH.split("CONDITION"))
    if actual[:len(start)] != start or actual[-len(end):] != end:
        raise ValueError("changed field selection, carrier, length search or goal construction")
    terms = actual[len(start):-len(end)]

    def take(text):
        prefix = tokens(text)
        if terms[:len(prefix)] != prefix:
            return False
        del terms[:len(prefix)]
        return True

    def parse():
        for rust, lean in (("lo.clone()", "lo"), ("hi.clone()", "hi"), ("int(0)", "0"), ("n", "n")):
            if take(rust):
                return lean
        for function, sign in (("and(", "∧"), ("le(", "≤"), ("lt(", "<")):
            if take(function):
                a = parse()
                if not take(","):
                    raise ValueError("missing field comparison operand")
                b = parse()
                take(",")
                if not take(")"):
                    raise ValueError("unexpected field comparison arity")
                return f"({a} {sign} {b})"
        raise ValueError("unsupported field claim constructor")

    result = parse()
    if terms:
        raise ValueError("unconsumed term tokens")
    return f"def production (lo hi n : Int) : Prop :=\n  {result}\n"


def check(mutations=False):
    constructors()
    source = (LINEAR.with_suffix("") / "field_slice.rs").read_text().split("#[cfg(test)]")[0]
    expected = lift(source)
    if (HERE / "FieldSlice.lean").read_text().count(expected) != 1:
        raise ValueError("changed field-slice condition")
    if not mutations:
        return
    changes = [
        ("MAX_FIELDS: usize = 32", "MAX_FIELDS: usize = 33"),
        ("declarations.next().is_none()", "true"), ("b.bv.id == *id", "b.bv.id != *id"),
        ("path.is_empty()", "false"), ("path.into_iter().rev()", "path.into_iter()"),
        ("name == field", "name != field"), ("matches.next().is_some()", "false"),
        ("Carrier::List(element)", "Carrier::Vector(element)"),
        ("variable(goal, hi)?", "variable(goal, lo)?"),
        ("**lhs == length", "true"), ("n.sign() !=", "n.sign() =="),
        ("Op::And", "Op::Or"), ("Op::And", "Op::Implies"), ("Op::Eq", "Op::Le"),
        ("visits.checked_sub(1)", "visits.checked_sub(0)"), ("stack.push(a)", "stack.push(b)"),
        ("Op::Gt", "Op::Ge"), ("**zero != int(0)", "**zero != int(1)"),
        ("[list, lo, hi]", "[list, hi, lo]"), ("Makoto.V2.list_slice", "Makoto.Seq.subrange"),
        ("le(int(0), lo.clone())", "le(int(0), hi.clone())"),
        ("lt(lo.clone(), hi.clone())", "le(lo.clone(), hi.clone())"),
        ("le(hi.clone(), n)", "le(lo.clone(), n)"),
        ("..goal.clone()", "hyps: vec![], ..goal.clone()"),
    ]
    for old, new in changes:
        if source.count(old) != 1:
            raise ValueError(f"stale field mutation {old}")
        try:
            result = lift(source.replace(old, new))
        except ValueError:
            continue
        if result == expected:
            raise ValueError(f"undetected field mutation {old}")
    print(f"Field projection and length selection checked, {len(changes)} mutations detected.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mutations", action="store_true")
    check(parser.parse_args().mutations)
