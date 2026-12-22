//! A3 §5. For a list projected from a record, a positive length test
//! follows from strict window bounds and the original field length.
//! Use only an equality in the positive conjunction of outer hypotheses.
//! Neither the path nor the length is supplied by the certificate.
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
        if path.len() == MAX_FIELDS {
            return None;
        }
        path.push(name);
        t = parent;
    }
    if path.is_empty() {
        return None;
    }
    let mut carrier = variable(goal, t)?;
    for field in path.into_iter().rev() {
        let fields = definitions.datatypes().fields(carrier)?;
        let mut matches = fields.iter().filter(|(name, _)| name == field);
        carrier = &matches.next()?.1;
        if matches.next().is_some() {
            return None;
        }
    }
    matches!(carrier, Carrier::List(element) if **element == Carrier::Int).then_some(())
}

// A value under an implication, quantifier or disjunction is not an
// unconditional equality. Do not descend into any of these.
fn field_length(goal: &Goal, list: &Term) -> Option<Term> {
    let length = seq_len(list.clone());
    let mut visits = super::MAX_VISITS;
    let mut stack = Vec::new();
    for hyp in &goal.hyps {
        stack.push(&hyp.term);
        while let Some(t) = stack.pop() {
            visits = visits.checked_sub(1)?;
            match t {
                Term::Infix(Op::And, a, b) => {
                    stack.push(b);
                    stack.push(a);
                }
                Term::Infix(Op::Eq, lhs, rhs) if **lhs == length => {
                    if let Term::Int(n) = rhs.as_ref() {
                        if n.sign() != num_bigint::Sign::Minus {
                            return Some(rhs.as_ref().clone());
                        }
                    }
                }
                _ => {}
            }
        }
    }
    None
}

fn sufficient(goal: &Goal, definitions: &DefinitionBodies) -> Option<Term> {
    let Term::Infix(Op::Gt, len, zero) = &goal.claim else {
        return None;
    };
    if **zero != int(0) {
        return None;
    }
    let [window] = applied(len, "Makoto.Seq.len")? else {
        return None;
    };
    let [list, lo, hi] = applied(window, "Makoto.V2.list_slice")? else {
        return None;
    };
    list_field(goal, definitions, list)?;
    if variable(goal, lo)? != &Carrier::Int || variable(goal, hi)? != &Carrier::Int {
        return None;
    }
    let n = field_length(goal, list)?;
    Some(and(
        le(int(0), lo.clone()),
        and(lt(lo.clone(), hi.clone()), le(hi.clone(), n)),
    ))
}

pub(super) fn prepare(goal: &Goal, definitions: &DefinitionBodies) -> R<Goal> {
    let claim = sufficient(goal, definitions).ok_or("no nonempty slice of a known record field")?;
    Ok(Goal {
        claim,
        ..goal.clone()
    })
}
