//! Check a guarded recursive predicate at one observed argument tuple. Every
//! arithmetic guard added to the context has its own counterexample matrix.
use crate::native_proof::{congruence, instantiate, linear_slice, Branches};
use std::collections::BTreeSet;
use ukehi::term::{infix, not, Bid, Carrier, Op, Term};
use ukehi::{DefinitionBodies, Goal, Hyp};

fn head(t: &Term) -> Option<(&str, &str)> {
    let Term::App(f, _) = t else { return None };
    let Term::SpecFn { module, name } = f.as_ref() else {
        return None;
    };
    Some((module, name))
}

// Every rewrite is a truth-table identity for a Prop-valued conditional.
// A literal Prop branch establishes the sort even for an unannotated ite.
fn logical_form(t: &mut Term, left: &mut usize) {
    if *left == 0 {
        return;
    }
    *left -= 1;
    match t {
        Term::Ite(c, a, b) | Term::CIte(Carrier::Prop, c, a, b) => {
            logical_form(c, left);
            logical_form(a, left);
            logical_form(b, left);
            let op = match (a.as_ref(), b.as_ref()) {
                (_, Term::False) => Some((Op::And, false, a)),
                (_, Term::True) => Some((Op::Imp, false, a)),
                (Term::True, _) => Some((Op::Or, false, b)),
                (Term::False, _) => Some((Op::And, true, b)),
                _ => None,
            };
            if let Some((op, negative, arm)) = op {
                let cond = std::mem::replace(c.as_mut(), Term::False);
                let result = std::mem::replace(arm.as_mut(), Term::False);
                *t = infix(op, if negative { not(cond) } else { cond }, result);
            }
        }
        Term::Infix(_, a, b) => {
            logical_form(a, left);
            logical_form(b, left)
        }
        Term::Not(x) | Term::Forall(_, _, x) => logical_form(x, left),
        _ => {}
    }
}

// Only use subterms outside local binders. Application scope and arity are
// checked again by the definition table before any equation enters the context.
fn visit(t: &Term, left: &mut usize, f: &mut impl FnMut(&Term)) {
    if *left == 0 {
        return;
    }
    *left -= 1;
    f(t);
    match t {
        Term::App(_, xs) => {
            for x in xs {
                visit(x, left, f)
            }
        }
        Term::Infix(_, a, b) => {
            visit(a, left, f);
            visit(b, left, f)
        }
        Term::Ite(c, a, b) | Term::CIte(_, c, a, b) => {
            visit(c, left, f);
            visit(a, left, f);
            visit(b, left, f)
        }
        Term::Not(x) => visit(x, left, f),
        _ => {}
    }
}

fn extend(
    p: &mut Goal,
    defs: &DefinitionBodies,
    outer: &BTreeSet<Bid>,
    call: &Term,
) -> Option<(Vec<Term>, Vec<Term>)> {
    let mut rhs = defs.observed_body(call, outer)?;
    logical_form(&mut rhs, &mut 4096);
    let mut helpers = vec![];
    let mut guards = vec![];
    visit(&rhs, &mut 2048, &mut |t| {
        if let Some((m, n)) = head(t) {
            if helpers.len() < 8 && defs.recursive_refusal(m, n).is_some() && !helpers.contains(t) {
                helpers.push(t.clone());
            }
        }
        if guards.len() < 48
            && matches!(
                t,
                Term::Infix(Op::Le | Op::Lt | Op::Ge | Op::Gt | Op::Eq, ..)
            )
            && !guards.contains(t)
        {
            guards.push(t.clone());
        }
    });
    let mut splits = Vec::new();
    for h in helpers {
        let (m, n) = head(&h)?;
        let (_, sort) = defs.datatypes().signature(m, n)?;
        if !matches!(sort, Carrier::Prop | Carrier::Int) {
            continue;
        }
        if let Some(mut body) = defs.observed_body(&h, outer) {
            logical_form(&mut body, &mut 256);
            if sort == &Carrier::Int && splits.is_empty() {
                // Small numeric classification helpers are often computed
                // by distinct program SSA joins. Replay the same comparison
                // in all truth assignments, including inconsistent ones.
                let mut arm = &body;
                while let Term::Ite(c, y, n) | Term::CIte(Carrier::Int, c, y, n) = arm {
                    if splits.len() == 2
                        || !matches!(y.as_ref(), Term::Int(_))
                        || !matches!(
                            c.as_ref(),
                            Term::Infix(Op::Le | Op::Lt | Op::Ge | Op::Gt, ..)
                        )
                    {
                        break;
                    }
                    splits.push(*c.clone());
                    arm = n;
                }
            }
            let op = if sort == &Carrier::Prop {
                Op::Iff
            } else {
                Op::Eq
            };
            p.hyps.push(Hyp {
                term: infix(op, h, body),
                origin: "observed helper equation".into(),
            });
        }
    }
    p.hyps.push(Hyp {
        term: infix(Op::Iff, call.clone(), rhs),
        origin: "observed predicate equation".into(),
    });
    Some((guards, splits))
}

pub(super) fn matrices(input: &Goal, defs: &DefinitionBodies) -> Option<Branches> {
    if input.hyps.len() > 384 || input.binders.len() > 4096 {
        return None;
    }
    let Term::Infix(Op::Iff, ..) = input.claim else {
        return None;
    };
    let mut calls = vec![];
    for h in input.hyps.iter().rev() {
        let Term::Infix(Op::Iff, l, r) = &h.term else {
            continue;
        };
        for t in [r.as_ref(), l.as_ref()] {
            if let Some((m, n)) = head(t) {
                if calls.len() < 4
                    && defs.recursive_refusal(m, n).is_none()
                    && defs
                        .datatypes()
                        .signature(m, n)
                        .is_some_and(|(_, k)| k == &Carrier::Prop)
                    && !calls.contains(&t)
                {
                    calls.push(t);
                }
            }
        }
    }
    if calls.is_empty() {
        return None;
    }
    let outer = input.binders.iter().map(|b| b.bv.id).collect();
    let mut g = input.clone();
    if let Term::Infix(Op::Iff, _, r) = &mut g.claim {
        if let Some((m, n)) = head(r) {
            if defs.recursive_refusal(m, n).is_some() {
                if let Some(mut rhs) = defs.observed_body(r, &outer) {
                    logical_form(&mut rhs, &mut 4096);
                    **r = rhs;
                }
            }
        }
    }
    instantiate::bounded_endpoints(&mut g).ok()?;
    if congruence::ordered(&g) {
        return Some(vec![vec![vec![-1]]]);
    }
    for call in calls {
        let mut part = g.clone();
        let Some((guards, splits)) = extend(&mut part, defs, &outer, call) else {
            continue;
        };
        instantiate::bounded_endpoints(&mut part).ok()?;
        let mut rows = vec![];
        let mut trial = g.clone();
        for guard in guards {
            if rows.len() > 32 {
                break;
            }
            for signed in [guard.clone(), not(guard)] {
                trial.claim = signed.clone();
                if let Some(mut checked) = linear_slice::branches(&trial) {
                    rows.append(&mut checked);
                    part.hyps.push(Hyp {
                        term: signed,
                        origin: "separately checked integer path guard".into(),
                    });
                    break;
                }
            }
        }
        if congruence::ordered(&part) {
            rows.push(vec![vec![-1]]);
            return Some(rows);
        }
        if let Ok((mut cases, _)) = congruence::arithmetic::matrices(&part, defs) {
            rows.append(&mut cases);
            if rows.len() <= 128 {
                return Some(rows);
            }
            continue;
        }
        if !splits.is_empty() {
            if let Some(mut branches) = classified(&part, &splits, defs) {
                rows.append(&mut branches);
                if rows.len() <= 128 {
                    return Some(rows);
                }
            }
        }
    }
    None
}

fn classified(g: &Goal, splits: &[Term], defs: &DefinitionBodies) -> Option<Branches> {
    if splits.is_empty() || splits.len() > 2 {
        return None;
    }
    let mut result = Vec::new();
    for mask in 0..1 << splits.len() {
        let mut case = g.clone();
        for (i, condition) in splits.iter().enumerate() {
            case.hyps.push(Hyp {
                term: if mask & (1 << i) == 0 {
                    not(condition.clone())
                } else {
                    condition.clone()
                },
                origin: "case of a scalar helper comparison".into(),
            });
        }
        if congruence::ordered(&case) {
            result.push(vec![vec![-1]])
        } else {
            let (mut rows, _) = congruence::arithmetic::matrices(&case, defs).ok()?;
            result.append(&mut rows);
        }
        if result.len() > 96 {
            return None;
        }
    }
    Some(result)
}

#[cfg(test)]
mod tests {
    use super::*;
    use ukehi::term::{eq, int, Bv};

    #[test]
    fn every_truth_assignment_of_the_selected_helper_comparisons_must_close() {
        let (x, y) = (Bv::new("x"), Bv::new("y"));
        let c = ukehi::term::lt(x.var(), int(224));
        let d = ukehi::term::lt(y.var(), int(240));
        let branch = Term::Ite(
            Box::new(c.clone()),
            Box::new(int(1)),
            Box::new(Term::Ite(
                Box::new(d.clone()),
                Box::new(int(2)),
                Box::new(int(3)),
            )),
        );
        let g = Goal {
            binders: [&x, &y]
                .iter()
                .map(|v| ukehi::GoalBinder {
                    bv: (**v).clone(),
                    carrier: Carrier::Int,
                    source: "fixture".into(),
                })
                .collect(),
            hyps: vec![],
            claim: infix(
                Op::Or,
                eq(branch.clone(), int(1)),
                infix(
                    Op::Or,
                    eq(branch.clone(), int(2)),
                    eq(branch.clone(), int(3)),
                ),
            ),
        };
        let defs = DefinitionBodies::default();
        let cases = classified(&g, &[c.clone(), d.clone()], &defs).unwrap();
        assert!(cases.len() >= 4);
        let mut wrong = g;
        wrong.claim = infix(Op::Or, eq(branch.clone(), int(1)), eq(branch, int(2)));
        assert!(classified(&wrong, &[c, d], &defs).is_none());
    }
    #[test]
    fn rewriting_a_predicate_conditional_preserves_all_truth_values_and_data_branches() {
        let (p, q) = (Bv::new("p"), Bv::new("q"));
        let value = |b: bool| if b { Term::True } else { Term::False };
        for (yes, no) in [
            (q.var(), Term::False),
            (q.var(), Term::True),
            (Term::True, q.var()),
            (Term::False, q.var()),
        ] {
            let source = Term::Ite(Box::new(p.var()), Box::new(yes), Box::new(no));
            let mut rewritten = source.clone();
            logical_form(&mut rewritten, &mut 128);
            for x in [false, true] {
                for y in [false, true] {
                    let h = |term| Hyp {
                        term,
                        origin: "test".into(),
                    };
                    let facts = vec![
                        h(infix(Op::Iff, p.var(), value(x))),
                        h(infix(Op::Iff, q.var(), value(y))),
                    ];
                    let expected = if x { &source } else { &rewritten };
                    let g = Goal {
                        binders: vec![],
                        hyps: facts.clone(),
                        claim: infix(Op::Iff, source.clone(), rewritten.clone()),
                    };
                    assert!(congruence::establish(&g));
                    let mut wrong = g.clone();
                    wrong.claim = infix(Op::Iff, not(expected.clone()), source.clone());
                    assert!(!congruence::establish(&wrong));
                }
            }
        }
        let mut integer = Term::Ite(
            Box::new(eq(int(1), int(2))),
            Box::new(int(0)),
            Box::new(int(1)),
        );
        let old = integer.clone();
        logical_form(&mut integer, &mut 128);
        assert_eq!(integer, old);
    }
}
