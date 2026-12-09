//! Open pointwise contracts after determining a discrete width. A universal
//! premise can then be specialized to the same arbitrary index as the goal.
use super::{affine, cases, derivation, discrete, instantiate, predicates, quantifiers};
use ukehi::term::{eq, imp, infix, int, lt, Bv, Carrier, Op, Term};
use ukehi::{DefinitionBodies, Goal, Hyp};
mod reads;

fn conjuncts<'a>(t: &'a Term, out: &mut Vec<&'a Term>, depth: usize) {
    if depth < 24 && out.len() < 256 {
        let pair = match t {
            Term::Infix(Op::And, a, b) => Some((a, b)),
            Term::Ite(c, a, b) | Term::CIte(Carrier::Prop, c, a, b) if **b == Term::False => {
                Some((c, a))
            }
            _ => None,
        };
        if let Some((a, b)) = pair {
            conjuncts(a, out, depth + 1);
            conjuncts(b, out, depth + 1);
            return;
        }
    }
    // The stopping condition retains the entire remaining conjunct.
    out.push(t);
}

fn observe(g: &mut Goal, index: &Bv, defs: &DefinitionBodies) -> Option<Term> {
    let mut facts = vec![];
    let mut boundary = None;
    for h in &g.hyps {
        let mut parts = vec![];
        conjuncts(&h.term, &mut parts, 0);
        for p in parts {
            let Term::Forall(b, Carrier::Int, body) = p else {
                continue;
            };
            if let Ok(term) = defs.instantiate_scoped(g, b, &Carrier::Int, body, index) {
                if let Term::Infix(Op::Imp, guard, claim) = &term {
                    if matches!(claim.as_ref(), Term::Infix(Op::Eq, ..)) {
                        let mut constraints = vec![];
                        conjuncts(guard, &mut constraints, 0);
                        for constraint in constraints {
                            if let Term::Infix(Op::Lt, j, end) = constraint {
                                if j.as_ref() == &index.var() {
                                    boundary.get_or_insert_with(|| (**end).clone());
                                }
                            }
                        }
                    }
                }
                facts.push(Hyp {
                    term,
                    origin: "universal at the arbitrary array index".into(),
                });
            }
            if facts.len() >= 32 {
                break;
            }
        }
        if facts.len() >= 32 {
            break;
        }
    }
    g.hyps.extend(facts);
    boundary
}

// A known multiple remains divisible after adding or subtracting any
// multiple. Shifting a numerator by k*t shifts its Euclidean quotient by t.
fn quotient_facts(g: &mut Goal) {
    let outer = g.binders.iter().map(|b| b.bv.id).collect();
    let mut terms = vec![];
    let mut todo = vec![&g.claim];
    todo.extend(g.hyps.iter().rev().map(|h| &h.term));
    let mut fuel = 24_000usize;
    while let Some(t) = todo.pop() {
        if fuel == 0 || terms.len() == 24 {
            break;
        }
        fuel -= 1;
        if let Term::Infix(op @ (Op::Div | Op::Mod), n, d) = t {
            if let Term::Int(k) = d.as_ref() {
                if let Ok(k) = i128::try_from(k) {
                    let item = (*op, n.as_ref(), k);
                    if k > 0
                        && !terms.contains(&item)
                        && cases::closed_outer(n, &outer, None, &mut 96)
                    {
                        terms.push(item);
                    }
                }
            }
        }
        todo.extend(cases::children(t));
    }
    let mut facts = vec![];
    // The quotient is also an integer witness for any universal in the
    // refuted return contract. Keep its guard even when testing bad input.
    if g.claim == Term::False {
        for h in &g.hyps {
            let Term::Forall(b, Carrier::Int, body) = &h.term else {
                continue;
            };
            for &(op, n, k) in &terms {
                if op != Op::Div || facts.len() >= 32 {
                    continue;
                }
                let q = infix(Op::Div, n.clone(), int(k));
                if let Ok(Some(term)) =
                    instantiate::instance(body, &[(b.id, &q)], &outer, 0, &mut 512)
                {
                    facts.push(term);
                }
            }
        }
    }
    for &(op, n, k) in &terms {
        if op != Op::Div {
            continue;
        }
        let q = infix(Op::Div, n.clone(), int(k));
        for &(kind, m, d) in &terms {
            if k != d || facts.len() >= 96 {
                continue;
            }
            let difference = affine::multiple(g, n, m, -1, k);
            if kind == Op::Div {
                if n != m {
                    if let Some(shift) = difference {
                        facts.push(eq(
                            q.clone(),
                            infix(Op::Add, infix(Op::Div, m.clone(), int(k)), shift),
                        ));
                    }
                }
            } else if difference.is_some() || affine::multiple(g, n, m, 1, k).is_some() {
                facts.push(imp(
                    eq(infix(Op::Mod, m.clone(), int(k)), int(0)),
                    eq(infix(Op::Mul, q.clone(), int(k)), n.clone()),
                ));
            }
        }
    }
    g.hyps.extend(facts.into_iter().map(|term| Hyp {
        term,
        origin: "affine multiples of a literal divisor".into(),
    }));
}

pub(super) fn goals(g: &Goal, defs: &DefinitionBodies) -> Result<Vec<Goal>, String> {
    // Reserve this expansion for claims involving an array or predicate.
    if !matches!(
        &g.claim,
        Term::Forall(..) | Term::App(..) | Term::Match(..) | Term::Infix(Op::And, ..)
    ) {
        return Err("no pointwise or predicate conclusion".into());
    }
    let mut out = vec![];
    for p in discrete::goals(g, defs)? {
        let mut p = predicates::expose(&p, defs)?;
        defs.compute(&mut p);
        cases::simplify(&mut p, &[])?;
        let mut parts = vec![];
        conjuncts(&p.claim, &mut parts, 0);
        for claim in parts {
            let mut leaf = p.clone();
            leaf.claim = claim.clone();
            if let Term::Forall(b, c, body) = &leaf.claim {
                if let Term::CIte(Carrier::Prop, guard, yes, no) | Term::Ite(guard, yes, no) =
                    body.as_ref()
                {
                    if **no == Term::True {
                        leaf.claim = Term::Forall(
                            b.clone(),
                            c.clone(),
                            Box::new(imp((**guard).clone(), (**yes).clone())),
                        );
                    }
                }
            }
            let before = leaf.binders.len();
            leaf = quantifiers::open_frames(&leaf)?;
            if matches!(leaf.claim, Term::Infix(Op::Or, ..) | Term::Not(_)) {
                leaf = derivation::refutation(&leaf, defs)?;
            }
            let indices = leaf.binders[before..]
                .iter()
                .filter(|b| b.carrier == Carrier::Int)
                .map(|b| b.bv.clone())
                .collect::<Vec<_>>();
            let mut split = None;
            for index in indices {
                if let Some(end) = observe(&mut leaf, &index, defs) {
                    split.get_or_insert((index.var(), end));
                }
            }
            quotient_facts(&mut leaf);
            reads::at_claim_indices(&mut leaf)?;
            if let Some((j, end)) = split {
                for condition in [
                    lt(j.clone(), end.clone()),
                    eq(j.clone(), end.clone()),
                    lt(end, j),
                ] {
                    let mut part = leaf.clone();
                    cases::simplify(&mut part, &[condition])?;
                    out.push(part);
                }
            } else {
                cases::simplify(&mut leaf, &[])?;
                out.push(leaf);
            }
            if out.len() > 128 {
                return Err("native proof limit: pointwise width cases".into());
            }
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use ukehi::GoalBinder;

    #[test]
    fn divisibility_checks_every_coefficient_and_the_constant() {
        let (at, pos, count) = (Bv::new("at"), Bv::new("pos"), Bv::new("count"));
        let g = Goal {
            binders: [&at, &pos, &count]
                .into_iter()
                .map(|b| GoalBinder {
                    bv: b.clone(),
                    carrier: Carrier::Int,
                    source: String::new(),
                })
                .collect(),
            hyps: vec![],
            claim: Term::True,
        };
        let offset = infix(Op::Sub, pos.var(), at.var());
        for (stride, extra, exact) in [(9, 0, true), (18, 0, true), (8, 0, false), (9, 1, false)] {
            let finish = infix(Op::Add, at.var(), infix(Op::Mul, count.var(), int(stride)));
            let left = infix(Op::Add, infix(Op::Sub, finish, pos.var()), int(extra));
            assert_eq!(affine::multiple(&g, &left, &offset, 1, 9).is_some(), exact);
        }
    }
}

#[test]
fn derived_quotient_shifts_require_a_multiple_and_keep_the_universal_guard() {
    let n = Bv::new("n");
    let i = Bv::new("i");
    let guarded = |x: Term| imp(lt(int(0), x.clone()), lt(int(-1), x));
    let div = |x| infix(Op::Div, x, int(4));
    let x = Term::Var(n.id);
    let q = div(x.clone());
    for offset in [7, 8] {
        let shifted = infix(Op::Add, x.clone(), int(offset));
        let other = div(shifted.clone());
        let divisible = eq(infix(Op::Mod, shifted, int(4)), int(0));
        let mut g = Goal {
            binders: vec![ukehi::GoalBinder {
                bv: n.clone(),
                carrier: Carrier::Int,
                source: "n".into(),
            }],
            hyps: [
                Term::Forall(i.clone(), Carrier::Int, Box::new(guarded(Term::Var(i.id)))),
                eq(q.clone(), other.clone()),
                divisible.clone(),
            ]
            .into_iter()
            .map(|term| Hyp {
                term,
                origin: String::new(),
            })
            .collect(),
            claim: Term::False,
        };
        quotient_facts(&mut g);
        let has = |fact| g.hyps.iter().any(|h| h.term == fact);
        assert!(has(guarded(q.clone())));
        assert!(has(guarded(other.clone())));
        assert!(!has(lt(int(-1), q.clone())));
        assert_eq!(
            has(eq(other, infix(Op::Add, q.clone(), int(2)))),
            offset == 8,
            "{:?}",
            g.hyps
        );
        assert_eq!(
            has(imp(
                divisible,
                eq(infix(Op::Mul, q.clone(), int(4)), x.clone())
            )),
            offset == 8
        );
    }
}
