//! Simplify a goal using positive conjuncts and equalities already in its context.
//! Substitutions are ordered: a premise may rewrite later premises and the claim.
//! Only small, binder-free expressions over outer variables are copied.
use std::collections::{BTreeMap, BTreeSet, HashSet};
use ukehi::term::{conj, eq, int, not, Bid, Carrier, Op, Term};
use ukehi::{Goal, Hyp};

const MAX_VALUE: usize = 32;
const MAX_VISITS: usize = 32_768;
const LIMIT: &str = "native proof limit: context simplification";

struct Context {
    outer: BTreeSet<Bid>,
    values: BTreeMap<Bid, (Term, usize)>,
    remaining: usize,
}

// Operate only on literal integer lists. Pushing or selecting an element
// moves its already-typed expression without duplicating its subtree.
fn literal_lists(t: &mut Term) {
    const MAX_LITERAL: usize = 64;
    if let Term::App(head, args) = t {
        match (head.as_ref(), args.as_mut_slice()) {
            (Term::Const("Makoto.Seq.push"), [Term::ListLit(Carrier::Int, elems), x])
                if elems.len() < MAX_LITERAL =>
            {
                let mut values = std::mem::take(elems);
                values.push(std::mem::replace(x, Term::Unit));
                *t = Term::ListLit(Carrier::Int, values);
            }
            (Term::Const("Makoto.Seq.get"), [Term::ListLit(Carrier::Int, elems), Term::Int(i)]) => {
                *t = usize::try_from(&*i)
                    .ok()
                    .and_then(|index| elems.get_mut(index))
                    .map(|x| std::mem::replace(x, Term::Unit))
                    .unwrap_or_else(|| int(0));
            }
            _ => {}
        }
    }
    if let Term::Infix(op @ (Op::Eq | Op::Ne), a, b) = t {
        if let (Term::ListLit(Carrier::Int, x), Term::ListLit(Carrier::Int, y)) =
            (a.as_mut(), b.as_mut())
        {
            let equal = if x.len() != y.len() {
                Term::False
            } else if x.len() <= MAX_LITERAL {
                conj(
                    x.drain(..)
                        .zip(y.drain(..))
                        .map(|(v, w)| eq(v, w))
                        .collect(),
                )
            } else {
                return;
            };
            *t = if *op == Op::Eq { equal } else { not(equal) };
        }
    }
}

impl Context {
    /// Count a candidate up to the copy limit. Exclude holes (whose meaning is
    /// elaboration-context dependent), binders, and variables outside this goal.
    fn size(&self, t: &Term, left: &mut usize) -> bool {
        if *left == 0 {
            return false;
        }
        *left -= 1;
        let mut child = |x: &Term| self.size(x, left);
        match t {
            Term::Var(id) => self.outer.contains(id),
            Term::Int(_)
            | Term::Nat(_)
            | Term::True
            | Term::False
            | Term::BTrue
            | Term::BFalse
            | Term::Const(_)
            | Term::Unit
            | Term::Ctor { .. }
            | Term::NoneLit(_) => true,
            Term::App(f, args) => child(f) && args.iter().all(child),
            Term::Infix(_, a, b) => child(a) && child(b),
            Term::Not(x) | Term::BNot(x) | Term::Neg(x) => child(x),
            Term::ListLit(_, xs) => xs.iter().all(child),
            _ => false,
        }
    }

    fn rewrite(&mut self, t: &mut Term, depth: usize) -> Result<(), String> {
        if depth > 128 {
            return Err(LIMIT.into());
        }
        self.remaining = self.remaining.checked_sub(1).ok_or(LIMIT)?;
        // Replacements contain only outer variables. A fresh quantifier cannot
        // capture one of them, and its local variable has no substitution.
        if let Term::Forall(b, _, body) = t {
            if !self.outer.contains(&b.id) {
                self.rewrite(body, depth + 1)?;
            }
            return Ok(());
        }
        let mut child = |t: &mut Term| self.rewrite(t, depth + 1);
        match t {
            Term::Var(id) => {
                if let Some((value, size)) = self.values.get(id) {
                    self.remaining = self.remaining.checked_sub(*size).ok_or(LIMIT)?;
                    *t = value.clone();
                }
            }
            Term::Infix(_, a, b) => {
                child(a)?;
                child(b)?;
            }
            Term::App(_, args) | Term::ListLit(_, args) => {
                for arg in args {
                    child(arg)?;
                }
            }
            Term::Not(x) | Term::BNot(x) | Term::Neg(x) | Term::Proj(x, _) => child(x)?,
            Term::Ite(cond, a, b) | Term::CIte(_, cond, a, b) => {
                child(cond)?;
                child(a)?;
                child(b)?;
            }
            // Keep other local scopes and match arms opaque.
            _ => {}
        }
        literal_lists(t);
        if let Term::Infix(op @ (Op::Eq | Op::Ne | Op::Iff), a, b) = t {
            let mut available = MAX_VALUE;
            if self.size(a, &mut available) && a == b {
                *t = if *op == Op::Ne {
                    Term::False
                } else {
                    Term::True
                };
            }
        }
        if let Term::App(f, args) = t {
            if let (Term::Const("Makoto.Seq.len"), [Term::App(replicate, args)]) =
                (f.as_ref(), args.as_slice())
            {
                if let (Term::Const("List.replicate"), [Term::Nat(n), _]) =
                    (replicate.as_ref(), args.as_slice())
                {
                    *t = Term::Int(n.clone());
                }
            }
        }
        Ok(())
    }

    fn learn(&mut self, term: &Term) {
        if let Term::Infix(Op::Eq, lhs, rhs) = term {
            if let Term::Var(id) = lhs.as_ref() {
                let mut available = MAX_VALUE;
                if self.outer.contains(id) && self.size(rhs, &mut available) {
                    self.values
                        .entry(*id)
                        .or_insert_with(|| ((**rhs).clone(), MAX_VALUE - available));
                }
            }
        }
    }
}

/// Ground an outer universal's finite list before opening its first index.
/// The original equalities stay available to later translations.
pub(super) fn ground_list_claim(goal: &mut Goal) -> Result<(), String> {
    if !matches!(goal.claim, Term::Forall(..)) {
        return Ok(());
    }
    let mut ctx = Context {
        outer: goal.binders.iter().map(|b| b.bv.id).collect(),
        values: BTreeMap::new(),
        remaining: MAX_VISITS,
    };
    for hyp in &goal.hyps {
        if let Term::Infix(Op::Eq, _, value) = &hyp.term {
            if matches!(value.as_ref(), Term::ListLit(Carrier::Int, _)) {
                ctx.learn(&hyp.term);
            }
        }
    }
    if !ctx.values.is_empty() {
        ctx.rewrite(&mut goal.claim, 0)?;
    }
    Ok(())
}

pub(super) fn simplify(goal: &mut Goal) -> Result<(), String> {
    let mut ctx = Context {
        outer: goal.binders.iter().map(|b| b.bv.id).collect(),
        values: BTreeMap::new(),
        remaining: MAX_VISITS,
    };
    let mut hyps = Vec::new();
    for hyp in std::mem::take(&mut goal.hyps) {
        let mut pending = vec![hyp.term];
        while let Some(mut term) = pending.pop() {
            if let Term::Infix(Op::And, left, right) = term {
                pending.push(*right);
                pending.push(*left);
                continue;
            }
            ctx.rewrite(&mut term, 0)?;
            if term != Term::True {
                ctx.learn(&term);
                hyps.push(Hyp {
                    term,
                    origin: hyp.origin.clone(),
                });
            }
        }
    }
    ctx.rewrite(&mut goal.claim, 0)?;
    goal.hyps = hyps;
    Ok(())
}

/// A context can establish the antecedent of a guarded contract after the
/// contract was introduced. Keep its exact consequent available to later
/// theory passes (e.g. an equality of whole lists following a failed call).
pub(super) fn apply_implications(goal: &mut Goal) {
    if goal.hyps.len() >= 128 {
        return;
    }
    let mut known: HashSet<_> = goal.hyps.iter().map(|h| h.term.clone()).collect();
    let mut facts = Vec::new();
    for h in &goal.hyps {
        if let Term::Infix(Op::Imp, condition, consequence) = &h.term {
            if known.contains(condition.as_ref()) && known.insert((**consequence).clone()) {
                facts.push(Hyp {
                    term: (**consequence).clone(),
                    origin: "implication elimination".into(),
                });
                if goal.hyps.len() + facts.len() >= 128 {
                    break;
                }
            }
        }
    }
    goal.hyps.extend(facts);
}

#[cfg(test)]
mod tests {
    use super::*;
    use ukehi::term::{and, eq, infix, int, Bv, Carrier};
    use ukehi::GoalBinder;

    fn prepare(x: &Bv, hyp: Term, claim: Term) -> Goal {
        Goal {
            binders: vec![GoalBinder {
                bv: x.clone(),
                carrier: Carrier::Int,
                source: "x".into(),
            }],
            hyps: vec![Hyp {
                term: hyp,
                origin: String::new(),
            }],
            claim,
        }
    }

    #[test]
    fn only_uses_positive_conjuncts_as_facts() {
        let x = Bv::new("x");
        let premise = eq(x.var(), int(2));
        let mut g = prepare(&x, and(Term::True, premise.clone()), premise.clone());
        simplify(&mut g).unwrap();
        assert_eq!(g.claim, Term::True);

        let mut g = prepare(
            &x,
            infix(Op::Or, Term::True, premise.clone()),
            premise.clone(),
        );
        simplify(&mut g).unwrap();
        assert_eq!(g.claim, premise);
    }

    #[test]
    fn does_not_substitute_through_a_local_scope() {
        let x = Bv::new("x");
        let claim = Term::Forall(x.clone(), Carrier::Int, Box::new(eq(x.var(), int(2))));
        let mut g = prepare(&x, eq(x.var(), int(2)), claim.clone());
        simplify(&mut g).unwrap();
        assert_eq!(g.claim, claim);
    }
}
