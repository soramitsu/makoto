//! Invert positive contracts. A comparison that excludes a conditional's
//! default value entails its guard and its actual nondefault result.
use super::{cases, logic, DefinitionBodies, Goal, Term, R};
use std::collections::HashSet;
use ukehi::term::{eq, infix, not, Op};
use ukehi::Hyp;

fn comparison(op: Op, a: &Term, b: &Term) -> Option<bool> {
    let (Term::Int(a), Term::Int(b)) = (a, b) else {
        return None;
    };
    Some(match op {
        Op::Eq => a == b,
        Op::Ne => a != b,
        Op::Lt => a < b,
        Op::Le => a <= b,
        Op::Gt => a > b,
        Op::Ge => a >= b,
        _ => return None,
    })
}
fn condition(t: &Term) -> Option<(&Term, &Term, &Term)> {
    match t {
        Term::Ite(p, a, b) | Term::CIte(_, p, a, b) => Some((p, a, b)),
        _ => None,
    }
}
fn consequences(t: &Term, defs: &DefinitionBodies, g: &Goal) -> Vec<Term> {
    let outer = g.binders.iter().map(|b| b.bv.id).collect();
    let mut out = Vec::new();
    let (positive, subject) = match t {
        Term::Not(p) => (false, p.as_ref()),
        p => (true, p),
    };
    if let Term::App(f, _) = subject {
        if matches!(f.as_ref(), Term::SpecFn { .. }) {
            if let Ok(Some(body)) = defs.unfold_head(subject) {
                out.push(if positive { body } else { not(body) });
            }
        }
    }
    if let Some((p, a, b)) = condition(subject) {
        let excluded = if positive { Term::False } else { Term::True };
        if b == &excluded {
            out.push(p.clone());
            out.push(if positive { a.clone() } else { not(a.clone()) });
        }
        if a == &excluded {
            out.push(not(p.clone()));
            out.push(if positive { b.clone() } else { not(b.clone()) });
        }
    }
    let Term::Infix(op, left, right) = subject else {
        return out;
    };
    if !matches!(op, Op::Eq | Op::Ne | Op::Lt | Op::Le | Op::Gt | Op::Ge) {
        return out;
    }
    for (value, bound, swap) in [(left, right, false), (right, left, true)] {
        if !matches!(bound.as_ref(), Term::Int(_)) {
            continue;
        }
        let actual;
        let body = if matches!(value.as_ref(),Term::App(f,_) if matches!(f.as_ref(),Term::SpecFn{..}))
        {
            let Some(term) = defs.observed_body(value, &outer) else {
                continue;
            };
            actual = term;
            &actual
        } else {
            value.as_ref()
        };
        let Some((p, a, b)) = condition(body) else {
            continue;
        };
        for (test, rejected, chosen) in [(p.clone(), b, a), (not(p.clone()), a, b)] {
            let factual = if swap {
                comparison(*op, bound, rejected)
            } else {
                comparison(*op, rejected, bound)
            };
            if factual == Some(!positive) {
                out.push(test);
                out.push(eq((**value).clone(), chosen.clone()));
                let narrowed = if swap {
                    infix(*op, (**bound).clone(), chosen.clone())
                } else {
                    infix(*op, chosen.clone(), (**bound).clone())
                };
                out.push(if positive { narrowed } else { not(narrowed) });
            }
        }
    }
    out
}
pub(super) fn prepare(g: &Goal, defs: &DefinitionBodies) -> R<Goal> {
    prepare_with(g, defs, false)
}
fn prepare_with(g: &Goal, defs: &DefinitionBodies, specialize: bool) -> R<Goal> {
    let mut g = super::quantifiers::open_frames(g)?;
    super::super::frames::simplify_guards(&mut g);
    cases::simplify(&mut g, &[])?;
    cases::propagate_constructors(&mut g)?;
    g = logic::refutation(&g, defs)?;
    let mut seen = HashSet::new();
    let mut added = 0usize;
    for _ in 0..8 {
        let mut next = Vec::new();
        for h in &g.hyps {
            if !seen.insert(h.term.clone()) {
                continue;
            }
            let mut laws = consequences(&h.term, defs, &g);
            if specialize {
                laws.extend(logic::counterexamples(&h.term, &g, defs));
            }
            for law in laws {
                if !seen.contains(&law) && !next.contains(&law) {
                    next.push(law);
                }
            }
            if next.len() + added > 256 {
                return Err("native proof limit: inverted contracts".into());
            }
        }
        if next.is_empty() {
            break;
        }
        added += next.len();
        g.hyps.extend(next.into_iter().map(|term| Hyp {
            term,
            origin: "positive contract inversion".into(),
        }));
        cases::simplify(&mut g, &[])?;
        defs.compute(&mut g);
        g = logic::refutation(&g, defs)?;
        if let Ok(stronger) = super::super::codec::strengthen(&g, defs) {
            g = stronger;
        }
    }
    if added == 0 {
        return Err("no invertible contract or guarded value".into());
    }
    Ok(g)
}

// Select finite controls used to compute arithmetic values. The selection
// affects proof search only. Every constructor and every option payload must
// still be covered by the verifier's ordinary split rule.
fn controls(g: &Goal, defs: &DefinitionBodies) -> Vec<u16> {
    let mut todo: Vec<_> = g.hyps.iter().map(|h| &h.term).collect();
    let mut seen = HashSet::new();
    let mut budget = 30_000usize;
    while let Some(t) = todo.pop() {
        if budget == 0 {
            break;
        }
        budget -= 1;
        if let Some((cond, _, _)) = condition(t) {
            if let Term::Infix(Op::Eq | Op::Ne, a, b) = cond {
                for (subject, constant) in [(a, b), (b, a)] {
                    if matches!(
                        constant.as_ref(),
                        Term::BTrue | Term::BFalse | Term::Ctor { .. }
                    ) {
                        if let Term::Var(id) = subject.as_ref() {
                            seen.insert(*id);
                        }
                    }
                }
            }
        }
        todo.extend(cases::children(t));
    }
    g.binders
        .iter()
        .enumerate()
        .filter(|(_, b)| {
            seen.contains(&b.bv.id)
                && (b.carrier == ukehi::term::Carrier::Bool
                    || defs.datatypes().variants(&b.carrier).is_some())
        })
        .filter_map(|(i, _)| u16::try_from(i).ok())
        .take(2)
        .collect()
}
pub(super) fn split_goals(g: &Goal, defs: &DefinitionBodies) -> R<Vec<Goal>> {
    split_controls(prepare(g, defs)?, defs)
}
fn split_controls(g: Goal, defs: &DefinitionBodies) -> R<Vec<Goal>> {
    let ids = controls(&g, defs);
    let mut parts = vec![g];
    for id in ids {
        let mut out = Vec::new();
        for part in parts {
            out.extend(super::expand(super::Step::Split(id), &part, defs)?);
            if out.len() > 16 {
                return Err("native proof limit: contract control variants".into());
            }
        }
        parts = out;
    }
    for p in &mut parts {
        super::super::frames::simplify_guards(p);
        cases::simplify(p, &[])?;
        super::super::context::simplify(p)?;
        defs.compute(p);
        super::super::context::apply_implications(p);
    }
    Ok(parts)
}

// A discriminator known to be false determines the entire option. Recover
// the constructor first so earlier contracts on the option reduce as well.
fn known_none(g: &Goal) -> Vec<Term> {
    let mut facts = Vec::new();
    for h in &g.hyps {
        let Term::Infix(op @ (Op::Eq | Op::Ne), a, b) = &h.term else {
            continue;
        };
        for (test, flag) in [(a, b), (b, a)] {
            if !matches!(
                (op, flag.as_ref()),
                (Op::Eq, Term::BFalse) | (Op::Ne, Term::BTrue)
            ) {
                continue;
            }
            let Term::App(f, args) = test.as_ref() else {
                continue;
            };
            let (Term::Const("Option.isSome"), [Term::Var(id)]) = (f.as_ref(), args.as_slice())
            else {
                continue;
            };
            if let Some(ukehi::term::Carrier::Option(c)) = g
                .binders
                .iter()
                .find(|b| b.bv.id == *id)
                .map(|b| &b.carrier)
            {
                facts.push(eq(Term::Var(*id), Term::NoneLit((**c).clone())));
            }
        }
    }
    facts
}

fn boolean_join(p: &Goal) -> Option<u16> {
    let Term::Match(scrutinee, _) = &p.claim else {
        return None;
    };
    let mut seen = std::collections::BTreeMap::new();
    for h in &p.hyps {
        let Term::Infix(Op::Imp, guard, assignment) = &h.term else {
            continue;
        };
        let Term::Infix(Op::Eq, l, r) = assignment.as_ref() else {
            continue;
        };
        if l != scrutinee && r != scrutinee {
            continue;
        }
        let Term::Infix(Op::Eq, a, b) = guard.as_ref() else {
            continue;
        };
        for (subject, flag) in [(a, b), (b, a)] {
            let Term::Var(id) = subject.as_ref() else {
                continue;
            };
            let bit = match flag.as_ref() {
                Term::BTrue => 1,
                Term::BFalse => 2,
                _ => continue,
            };
            let entry = seen.entry(*id).or_insert(0u8);
            *entry |= bit;
            if *entry == 3 {
                return p
                    .binders
                    .iter()
                    .position(|v| v.bv.id == *id && v.carrier == ukehi::term::Carrier::Bool)
                    .and_then(|i| u16::try_from(i).ok());
            }
        }
    }
    None
}

fn claim_parts(p: &Goal, defs: &DefinitionBodies) -> Vec<Goal> {
    // Decompose only results selected by a constructor. A negative existential
    // stays whole for the refutation rule. Each component retains its context.
    let outer = p.binders.iter().map(|b| b.bv.id).collect();
    let mut todo = vec![(p.claim.clone(), 0)];
    let mut parts = Vec::new();
    while let Some((t, depth)) = todo.pop() {
        match t {
            Term::Infix(Op::And, a, b) if todo.len() + parts.len() < 24 => {
                todo.push((*b, depth));
                todo.push((*a, depth));
            }
            t @ Term::App(..) if depth < 2 => {
                if let Some(body) = defs.observed_body(&t, &outer) {
                    todo.push((body, depth + 1));
                } else {
                    parts.push(super::sub(p, t));
                }
            }
            t => parts.push(super::sub(p, t)),
        }
    }
    parts
}

pub(super) fn contract_goals(g: &Goal, defs: &DefinitionBodies) -> R<Vec<Goal>> {
    let mut p = g.clone();
    let none = known_none(&p);
    cases::simplify(&mut p, &none)?;
    if let Some(body) = defs.unfold_head(&p.claim)? {
        p.claim = body;
    }
    let mut parts = vec![p];
    for _ in 0..2 {
        let mut next = Vec::new();
        let mut split = false;
        for mut p in parts {
            super::super::context::simplify(&mut p)?;
            let join = super::super::frames::joined_option(&p)
                .and_then(|id| p.binders.iter().position(|b| b.bv.id == id))
                .and_then(|i| u16::try_from(i).ok())
                .or_else(|| boolean_join(&p))
                .or_else(|| {
                    let Term::Match(s, _) = &p.claim else {
                        return None;
                    };
                    let Term::Var(id) = s.as_ref() else {
                        return None;
                    };
                    p.binders
                        .iter()
                        .position(|b| {
                            b.bv.id == *id && matches!(b.carrier, ukehi::term::Carrier::Option(_))
                        })
                        .and_then(|i| u16::try_from(i).ok())
                });
            if let Some(i) = join {
                split = true;
                next.extend(super::expand(super::Step::Split(i), &p, defs)?);
            } else {
                next.push(p);
            }
        }
        parts = next;
        if !split {
            break;
        }
    }
    let mut out = Vec::new();
    for p in parts {
        for mut part in claim_parts(&p, defs) {
            cases::simplify(&mut part, &[])?;
            if part.claim == Term::True || part.hyps.iter().any(|h| h.term == Term::False) {
                out.push(part);
            } else {
                let refined = prepare_with(&part, defs, true).unwrap_or(part);
                out.extend(split_controls(refined, defs)?);
            }
            if out.len() > 128 {
                return Err("native proof limit: joined contract variants".into());
            }
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use ukehi::term::{int, le, Bv, Carrier};
    use ukehi::GoalBinder;
    #[test]
    fn only_a_rejected_return_arm_can_force_the_test() {
        let x = Bv::new("flag");
        let test = eq(x.var(), Term::BTrue);
        let defs = DefinitionBodies::default();
        for (otherwise, expected) in [(-1, true), (0, false)] {
            let output = Term::CIte(
                Carrier::Int,
                Box::new(test.clone()),
                Box::new(int(3)),
                Box::new(int(otherwise)),
            );
            let g = Goal {
                binders: vec![GoalBinder {
                    bv: x.clone(),
                    carrier: Carrier::Bool,
                    source: String::new(),
                }],
                hyps: vec![Hyp {
                    term: le(int(0), output),
                    origin: String::new(),
                }],
                claim: test.clone(),
            };
            let facts = consequences(&g.hyps[0].term, &defs, &g);
            assert_eq!(facts.contains(&test), expected);
            let neg = not(g.hyps[0].term.clone());
            let opposite = consequences(&neg, &defs, &g);
            assert!(opposite.contains(&not(test.clone())));
            // When both branches are nonnegative the negated premise is
            // inconsistent, and excluding both branches is correct.
            assert_eq!(opposite.contains(&test), otherwise >= 0);
        }
    }
}
