//! Refute a predicate through the positive existential in its canonical body.
//! A fresh, arbitrary witness enters the counterexample context. Only positive
//! conjuncts are projected; each disjunction stays intact for path splitting.
use crate::native_proof::{cases, congruence, context, ranges, Branches};
use ukehi::term::{Op, Term};
use ukehi::{DefinitionBodies, Goal, Hyp};
#[path = "radix_equations.rs"]
mod radix;

fn fact(term: Term) -> Hyp {
    Hyp {
        term,
        origin: "positive existential counterexample".into(),
    }
}

pub(super) fn matrices(input: &Goal, defs: &DefinitionBodies) -> Option<Branches> {
    let Term::Not(candidate) = &input.claim else {
        return None;
    };
    let body = defs.unfold_head(candidate).ok()??;
    refute_body(input, defs, body)
}

fn refute_body(input: &Goal, defs: &DefinitionBodies, body: Term) -> Option<Branches> {
    let mut g = input.clone();
    if g.hyps.len() > 196 || g.binders.len() > 256 {
        return None;
    }
    g.claim = Term::False;
    let mut pending = vec![(body, 0usize)];
    let mut opened = false;
    let mut steps = 0;
    while let Some((t, depth)) = pending.pop() {
        steps += 1;
        if steps > 96 || depth > 16 || g.hyps.len() > 256 {
            return None;
        }
        match t {
            Term::Infix(Op::And, a, b) => pending.extend([(*b, depth + 1), (*a, depth + 1)]),
            Term::Exists(..) if !opened => {
                let index = g.hyps.len();
                g.hyps.push(fact(t));
                g = defs.open_existential(&g, index).ok()?;
                pending.push((g.hyps.pop()?.term, depth + 1));
                opened = true;
            }
            t @ Term::App(..) => {
                if let Some(b) = defs.unfold_head(&t).ok()? {
                    pending.push((b, depth + 1));
                } else {
                    g.hyps.push(fact(t))
                }
            }
            term => g.hyps.push(fact(term)),
        }
    }
    if !opened {
        return None;
    }
    cases::simplify(&mut g, &[]).ok()?;
    defs.compute(&mut g);
    context::simplify(&mut g).ok()?;
    if ranges::establish(&g) || congruence::ordered(&g) {
        return Some(vec![vec![vec![-1]]]);
    }
    if let Ok((m, _)) = congruence::arithmetic::affine_classes(&g, defs) {
        return Some(m);
    }
    let mut enriched = g.clone();
    flags(&mut enriched)?;
    let _ = radix::project(&mut enriched, defs);
    let original = enriched.hyps.len();
    for i in 0..original {
        if !matches!(enriched.hyps[i].term, Term::Infix(Op::Eq, ..)) {
            continue;
        }
        let extra = super::finite_recursion::fields::facts(&enriched.hyps[i].term);
        for term in extra {
            let Term::Infix(Op::Imp, guard, result) = term else {
                continue;
            };
            if !matches!(result.as_ref(), Term::Infix(Op::Eq, ..)) {
                continue;
            }
            let mut condition = enriched.clone();
            condition.claim = *guard;
            if ranges::establish(&condition) && !enriched.hyps.iter().any(|h| h.term == *result) {
                enriched.hyps.push(fact(*result));
            }
            if enriched.hyps.len() > 256 {
                return None;
            }
        }
    }
    if congruence::ordered(&enriched) || ranges::establish(&enriched) {
        return Some(vec![vec![vec![-1]]]);
    }
    congruence::arithmetic::affine_classes(&enriched, defs)
        .ok()
        .map(|(m, _)| m)
}

fn flags(g: &mut Goal) -> Option<()> {
    let flags = g
        .hyps
        .iter()
        .filter_map(|h| {
            let Term::Infix(Op::Eq, a, b) = &h.term else {
                return None;
            };
            [(a, b), (b, a)].into_iter().find_map(|(wrapped, literal)| {
                let Term::BNot(v) = wrapped.as_ref() else {
                    return None;
                };
                if !matches!(v.as_ref(), Term::Var(_)) {
                    return None;
                }
                let rhs = match literal.as_ref() {
                    Term::BTrue => Term::BFalse,
                    Term::BFalse => Term::BTrue,
                    _ => return None,
                };
                Some(ukehi::term::eq(*v.clone(), rhs))
            })
        })
        .collect::<Vec<_>>();
    cases::simplify(g, &flags).ok()?;
    context::simplify(g).ok()?;
    Some(())
}

// A positive universal field contract can bind exactly the payload introduced
// by a case split. Instantiate its guard at that same outer variable.
fn specialize_payload(g: &mut Goal, defs: &DefinitionBodies) -> Option<usize> {
    let mut inferred = vec![];
    for h in &g.hyps {
        let Term::Forall(local, c, body) = &h.term else {
            continue;
        };
        let Term::Infix(Op::Imp, guard, consequence) = body.as_ref() else {
            continue;
        };
        let Term::Infix(Op::Eq, l, r) = guard.as_ref() else {
            continue;
        };
        for (v, p) in [(l, r), (r, l)] {
            if **v != local.var() {
                continue;
            }
            let Term::Var(id) = p.as_ref() else { continue };
            let Some(outer) = g.binders.iter().find(|b| b.bv.id == *id && b.carrier == *c) else {
                continue;
            };
            let term = defs
                .instantiate_scoped(g, local, c, consequence, &outer.bv)
                .ok()?;
            inferred.push(fact(term));
            if inferred.len() > 16 {
                return None;
            }
        }
    }
    let n = inferred.len();
    g.hyps.extend(inferred);
    Some(n)
}

pub(super) fn construction(input: &Goal, defs: &DefinitionBodies) -> Option<Branches> {
    if !matches!(
        input.claim,
        Term::App(..) | Term::Infix(Op::Eq | Op::And, ..)
    ) || input.hyps.len() > 192
        || !input
            .hyps
            .iter()
            .any(|h| matches!(&h.term,Term::App(_,xs) if xs.len()==6))
    {
        return None;
    }
    let mut g = input.clone();
    context::simplify(&mut g).ok()?;
    flags(&mut g)?;
    g = crate::native_proof::predicates::expose(&g, defs).ok()?;
    cases::simplify(&mut g, &[]).ok()?;
    context::simplify(&mut g).ok()?;
    let extra = radix::construction(&g, defs)?;
    let mut rows = vec![];
    let mut checked = Vec::new();
    for rule in extra {
        let Term::Infix(Op::Imp, guards, value) = rule else {
            return None;
        };
        let mut conditions = vec![*guards];
        while let Some(t) = conditions.pop() {
            if let Term::Infix(Op::And, l, r) = t {
                conditions.extend([*l, *r]);
                continue;
            }
            if checked.contains(&t) {
                continue;
            }
            checked.push(t.clone());
            let mut part = g.clone();
            part.claim = t;
            if ranges::establish(&part) || congruence::ordered(&part) {
                continue;
            }
            let (mut m, _) = congruence::arithmetic::affine_classes(&part, defs).ok()?;
            rows.append(&mut m);
            if rows.len() > 96 {
                return None;
            }
        }
        g.hyps.push(fact(*value));
    }
    let rest = prove_conjuncts(g, defs)?;
    rows.extend(rest);
    (rows.len() <= 128).then_some(rows)
}

pub(super) fn contract(input: &Goal, defs: &DefinitionBodies) -> Option<Branches> {
    if input.hyps.len() > 128
        || input.binders.len() > 192
        || !matches!(input.claim, Term::App(..) | Term::Infix(Op::And, ..))
    {
        return None;
    }
    let mut g = input.clone();
    if specialize_payload(&mut g, defs)? == 0 {
        return None;
    }
    g = crate::native_proof::predicates::expose(&g, defs).ok()?;
    cases::simplify(&mut g, &[]).ok()?;
    context::simplify(&mut g).ok()?;
    prove_conjuncts(g, defs)
}
fn prove_conjuncts(mut g: Goal, defs: &DefinitionBodies) -> Option<Branches> {
    let mut pending = vec![g.claim.clone()];
    let mut rows = vec![];
    let mut n = 0;
    while let Some(t) = pending.pop() {
        n += 1;
        if n > 80 {
            return None;
        }
        if let Term::Infix(Op::And, a, b) = t {
            pending.extend([*b, *a]);
            continue;
        }
        g.claim = t;
        if congruence::ordered(&g) || ranges::establish(&g) {
            if rows.is_empty() {
                rows.push(vec![vec![-1]])
            }
        } else {
            let (mut m, _) = if matches!(g.claim, Term::Forall(..)) {
                crate::native_proof::frames::matrices(&g, defs)
            } else {
                congruence::arithmetic::affine_classes(&g, defs)
            }
            .ok()?;
            rows.append(&mut m);
        }
        if rows.len() > 64 {
            return None;
        }
    }
    Some(rows)
}

#[cfg(test)]
mod tests {
    use super::*;
    use ukehi::term::{and, eq, imp, infix, int, le, lt, Bv, Carrier};
    use ukehi::GoalBinder;

    #[test]
    fn a_refuted_existence_checks_the_whole_possible_witness() {
        let d = DefinitionBodies::default();
        let x = Bv::new("x");
        let g = Goal {
            binders: vec![],
            hyps: vec![],
            claim: Term::False,
        };
        let exists = |condition| Term::Exists(x.clone(), Carrier::Int, Box::new(condition));
        let checked = |t| {
            refute_body(&g, &d, t).is_some_and(|rows| {
                rows.iter()
                    .all(|r| crate::native_proof::search::refute(r).is_some())
            })
        };
        assert!(checked(exists(and(
            le(int(4), x.var()),
            lt(x.var(), int(4))
        ))));
        assert!(!checked(exists(and(
            le(int(4), x.var()),
            le(x.var(), int(4))
        ))));
        assert!(!checked(infix(Op::Or, exists(Term::False), Term::True)));
    }

    #[test]
    fn an_equality_guard_only_transfers_to_the_selected_payload() {
        let (x, y, p) = (Bv::new("x"), Bv::new("x"), Bv::new("x"));
        let d = DefinitionBodies::default();
        let mut g = Goal {
            binders: [&x, &y]
                .into_iter()
                .map(|b| GoalBinder {
                    bv: b.clone(),
                    carrier: Carrier::Int,
                    source: "test".into(),
                })
                .collect(),
            hyps: vec![fact(Term::Forall(
                p.clone(),
                Carrier::Int,
                Box::new(imp(eq(x.var(), p.var()), le(int(0), p.var()))),
            ))],
            claim: Term::False,
        };
        assert_eq!(specialize_payload(&mut g, &d), Some(1));
        assert_eq!(g.hyps.last().unwrap().term, le(int(0), x.var()));
        assert_ne!(g.hyps.last().unwrap().term, le(int(0), y.var()));
        g.hyps = vec![fact(Term::Forall(
            p.clone(),
            Carrier::Int,
            Box::new(imp(eq(x.var(), y.var()), le(int(0), p.var()))),
        ))];
        assert_eq!(specialize_payload(&mut g, &d), Some(0));
    }
}
