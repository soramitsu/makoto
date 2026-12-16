//! Parametric fragment of A3 §5. Observe every record through the same
//! arbitrary function to Int taking the default record to zero. Length,
//! slicing, replacement and reading commute with this observation. Scalar
//! premises are invariant. If two records or lists differ, some such
//! observation distinguishes them. This does *not* justify negating,
//! assuming, or comparing the order of observed record equalities.
use super::{LIMIT, MAX_FACTS, MAX_VISITS, R};
use std::collections::BTreeMap;
use ukehi::term::{Bid, Carrier, Op, Term};
use ukehi::{DefinitionBodies, Goal};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Sort {
    Index,
    Element,
    List,
    Predicate,
}

struct Fragment {
    vars: BTreeMap<Bid, Sort>,
    fuel: usize,
    allow_concat: bool,
    saw_concat: bool,
}

impl Fragment {
    fn sort(&mut self, t: &Term, depth: usize) -> Option<Sort> {
        use Sort::*;
        if depth >= 48 || self.fuel == 0 {
            return None;
        }
        self.fuel -= 1;
        let allow_concat = self.allow_concat;
        let mut child = |s: &Term| self.sort(s, depth + 1);
        match t {
            Term::Var(id) => self.vars.get(id).copied(),
            Term::Int(_) => Some(Index),
            Term::Infix(op, a, b) => match (op, child(a)?, child(b)?) {
                (Op::Add | Op::Sub, Index, Index) => Some(Index),
                (Op::Eq | Op::Ne | Op::Le | Op::Lt | Op::Ge | Op::Gt, Index, Index)
                | (Op::And, Predicate, Predicate) => Some(Predicate),
                _ => None,
            },
            Term::Not(a) if child(a)? == Predicate => Some(Predicate),
            Term::App(head, args) => match (head.as_ref(), args.as_slice()) {
                (Term::Const("Makoto.Seq.len"), [s]) if child(s)? == List => Some(Index),
                (Term::Const("Makoto.Seq.get"), [s, i])
                    if child(s)? == List && child(i)? == Index =>
                {
                    Some(Element)
                }
                // A single observation distributes over both halves. The
                // original record-sequences profile has no concat rule.
                (Term::Const("Makoto.Seq.concat"), [s, t])
                    if allow_concat && child(s)? == List && child(t)? == List =>
                {
                    self.saw_concat = true;
                    Some(List)
                }
                (Term::Const("Makoto.Seq.subrange"), [s, i, j])
                    if child(s)? == List && child(i)? == Index && child(j)? == Index =>
                {
                    Some(List)
                }
                (Term::Const("Makoto.Seq.update"), [s, i, v])
                    if child(s)? == List && child(i)? == Index && child(v)? == Element =>
                {
                    Some(List)
                }
                _ => None,
            },
            _ => None,
        }
    }

    fn supports(&mut self, claim: &Term) -> bool {
        if self.sort(claim, 0) == Some(Sort::Predicate) {
            return true;
        }
        let Term::Infix(Op::Eq, a, b) = claim else {
            return false;
        };
        matches!(
            (self.sort(a, 0), self.sort(b, 0)),
            (Some(Sort::Element), Some(Sort::Element)) | (Some(Sort::List), Some(Sort::List))
        )
    }
}

pub(super) fn prepare(goal: &Goal, definitions: &DefinitionBodies, allow_concat: bool) -> R<Goal> {
    if goal.hyps.len() > MAX_FACTS || goal.binders.len() > MAX_FACTS {
        return Err(LIMIT.into());
    }
    let record = goal
        .binders
        .iter()
        .find_map(|b| match &b.carrier {
            Carrier::List(c) if definitions.datatypes().fields(c).is_some() => Some(c.as_ref()),
            _ => None,
        })
        .ok_or("expected a list of records")?;
    let mut fragment = Fragment {
        vars: BTreeMap::new(),
        fuel: MAX_VISITS,
        allow_concat,
        saw_concat: false,
    };
    let mut prepared = goal.clone();
    for b in &mut prepared.binders {
        let (sort, carrier) = match &b.carrier {
            Carrier::Int => (Sort::Index, Carrier::Int),
            c if c == record => (Sort::Element, Carrier::Int),
            Carrier::List(c) if c.as_ref() == record => {
                (Sort::List, Carrier::List(Box::new(Carrier::Int)))
            }
            _ => return Err("mixed sequence carriers".into()),
        };
        if fragment.vars.insert(b.bv.id, sort).is_some() {
            return Err("duplicate sequence binder".into());
        }
        b.carrier = carrier;
    }
    if !fragment.supports(&goal.claim) || (allow_concat && !fragment.saw_concat) {
        return Err("unsupported record sequence claim".into());
    }
    // Weakening only. In particular do not import record-specific bounds,
    // projections, function calls, element comparisons or quantified premises.
    prepared
        .hyps
        .retain(|h| fragment.sort(&h.term, 0) == Some(Sort::Predicate));
    if fragment.fuel == 0 {
        return Err(LIMIT.into());
    }
    Ok(prepared)
}
