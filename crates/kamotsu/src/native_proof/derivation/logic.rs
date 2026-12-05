//! Normalize positive hypotheses, including witnesses from the negation of
//! the conclusion. Variables introduced for existential premises are fresh
//! and every consequence remains in the scope which justified it.
use super::{DefinitionBodies, Goal, Term, R};
use std::collections::VecDeque;
use ukehi::term::{imp, not, Op};
use ukehi::Hyp;

const LIMIT: &str = "native proof limit: positive premise normalization";

pub(in crate::native_proof) fn refutation(
    g: &Goal,
    defs: &DefinitionBodies,
) -> Result<Goal, String> {
    let mut p = g.clone();
    if p.claim != Term::False {
        let conclusion = std::mem::replace(&mut p.claim, Term::False);
        p.hyps.push(Hyp {
            term: not(conclusion),
            origin: "negated conclusion".into(),
        });
    }
    let mut todo: VecDeque<_> = std::mem::take(&mut p.hyps).into();
    let mut work = 4096usize;
    while let Some(h) = todo.pop_front() {
        work = work.checked_sub(1).ok_or(LIMIT)?;
        if p.binders.len() > 4096 || todo.len() + p.hyps.len() > 4096 {
            return Err(LIMIT.into());
        }
        let mut push = |term| {
            todo.push_front(Hyp {
                term,
                origin: h.origin.clone(),
            })
        };
        match h.term {
            Term::True => {}
            Term::Infix(Op::And, a, b) => {
                push(*b);
                push(*a);
            }
            Term::Not(x) => match *x {
                Term::False => {}
                Term::Not(inner) => push(*inner),
                Term::Infix(Op::Or, a, b) => {
                    push(not(*b));
                    push(not(*a));
                }
                Term::Infix(Op::Imp, a, b) => {
                    push(not(*b));
                    push(*a);
                }
                Term::Forall(b, c, body) => push(Term::Exists(b, c, Box::new(not(*body)))),
                Term::Exists(b, c, body) => push(Term::Forall(b, c, Box::new(not(*body)))),
                x => p.hyps.push(Hyp {
                    term: Term::Not(Box::new(x)),
                    origin: h.origin,
                }),
            },
            Term::Exists(..) => {
                let i = p.hyps.len();
                p.hyps.push(h);
                if let Ok(mut opened) = defs.open_existential(&p, i) {
                    let witness = opened.binders.pop().ok_or(LIMIT)?;
                    p.binders.push(witness);
                    p.hyps.pop();
                    todo.push_front(opened.hyps.pop().ok_or(LIMIT)?);
                }
            }
            _ => p.hyps.push(h),
        }
    }
    Ok(p)
}

// Universal elimination retains the whole specialized formula. In particular,
// specializing a negated bounded existential preserves its range guard.
pub(super) fn specialize(g: &Goal, h: u16, v: u16, defs: &DefinitionBodies) -> R<Goal> {
    let mut p = g.clone();
    let x = p.binders.get(usize::from(v)).ok_or(LIMIT)?;
    let hyp = p.hyps.get(usize::from(h)).ok_or(LIMIT)?;
    let Term::Forall(b, c, body) = &hyp.term else {
        return Err(LIMIT.into());
    };
    if *c != x.carrier {
        return Err("specialization carrier mismatch".into());
    }
    let t = defs.instantiate_scoped(g, b, c, body, &x.bv)?;
    let value = match t {
        Term::Not(x) if matches!(x.as_ref(), Term::Infix(Op::And, ..)) => {
            let Term::Infix(_, a, body) = *x else {
                unreachable!()
            };
            imp(*a, not(*body))
        }
        t => t,
    };
    if p.hyps.iter().any(|h| h.term == value) {
        return Err(LIMIT.into());
    }
    p.hyps.push(Hyp {
        term: value,
        origin: "universal specialization".into(),
    });
    Ok(p)
}

// If a conjunction containing an existential is false, replacing the
// existential by any well-typed instance still gives a false conjunction.
// Keep the surrounding guards, even when the binder range is known elsewhere.
pub(super) fn counterexamples(t: &Term, g: &Goal, defs: &DefinitionBodies) -> Vec<Term> {
    use ukehi::term::{and, Bv};
    fn instance(t: &Term, x: &Bv, g: &Goal, d: &DefinitionBodies, depth: usize) -> Option<Term> {
        if depth > 12 {
            return None;
        }
        match t {
            Term::Exists(b, c, body) => d.instantiate_scoped(g, b, c, body, x).ok(),
            Term::Infix(Op::And, l, r) => {
                if let Some(p) = instance(r, x, g, d, depth + 1) {
                    Some(and((**l).clone(), p))
                } else {
                    Some(and(instance(l, x, g, d, depth + 1)?, (**r).clone()))
                }
            }
            Term::Ite(guard, yes, no) | Term::CIte(_, guard, yes, no)
                if no.as_ref() == &Term::False =>
            {
                Some(and((**guard).clone(), instance(yes, x, g, d, depth + 1)?))
            }
            _ => None,
        }
    }
    g.binders
        .iter()
        .filter(|v| v.source == "arbitrary existential witness")
        .take(8)
        .filter_map(|v| match t {
            Term::Not(p) => Some(not(instance(p, &v.bv, g, defs, 0)?)),
            Term::Forall(b, c, body) if matches!(body.as_ref(), Term::Not(_)) => {
                defs.instantiate_scoped(g, b, c, body, &v.bv).ok()
            }
            _ => None,
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use ukehi::term::{and, eq, int, le, Bv, Carrier};
    use ukehi::GoalBinder;

    #[test]
    fn negative_existence_retains_the_outer_guard_and_index_range() {
        let b = Bv::new("x");
        let x = Bv::new("x");
        let flag = Bv::new("flag");
        let g = Goal {
            binders: vec![
                GoalBinder {
                    bv: x.clone(),
                    carrier: Carrier::Int,
                    source: "arbitrary existential witness".into(),
                },
                GoalBinder {
                    bv: flag.clone(),
                    carrier: Carrier::Bool,
                    source: "flag".into(),
                },
            ],
            hyps: vec![],
            claim: Term::False,
        };
        let guard = eq(flag.var(), Term::BTrue);
        let body = |x: &Bv| and(le(int(1), x.var()), eq(x.var(), int(5)));
        let some = Term::Exists(b.clone(), Carrier::Int, Box::new(body(&b)));
        let defs = DefinitionBodies::default();
        assert_eq!(
            counterexamples(&not(and(guard.clone(), some.clone())), &g, &defs),
            vec![not(and(guard.clone(), body(&x)))]
        );
        assert!(counterexamples(&not(imp(some, guard)), &g, &defs).is_empty());
    }
    #[test]
    fn an_arbitrary_witness_keeps_both_its_range_and_its_body() {
        let hidden = Bv::new("i");
        let variable = Bv::new("i");
        let deps = DefinitionBodies::default();
        let mut g = Goal {
            binders: vec![GoalBinder {
                bv: variable.clone(),
                carrier: Carrier::Int,
                source: String::new(),
            }],
            hyps: vec![Hyp {
                term: not(Term::Exists(
                    hidden.clone(),
                    Carrier::Int,
                    Box::new(and(
                        le(int(1), hidden.var()),
                        eq(hidden.var(), variable.var()),
                    )),
                )),
                origin: String::new(),
            }],
            claim: Term::False,
        };
        let p = refutation(&g, &deps).unwrap();
        let q = specialize(&p, 0, 0, &deps).unwrap();
        assert_eq!(
            q.hyps.last().unwrap().term,
            imp(
                le(int(1), variable.var()),
                not(eq(variable.var(), variable.var()))
            )
        );
        // x can indeed be zero. The anti-existence premise alone must not
        // prove False by applying its body to x outside the positive range.
        assert!(!super::super::super::congruence::ordered(&q));
        g.claim = not(Term::Exists(
            hidden.clone(),
            Carrier::Int,
            Box::new(eq(variable.var(), hidden.var())),
        ));
        let p = refutation(&g, &deps).unwrap();
        assert_eq!(p.binders.len(), 2);
        assert_ne!(p.binders[1].bv.id, hidden.id);
        assert_ne!(p.binders[1].bv.id, variable.id);
    }
}
