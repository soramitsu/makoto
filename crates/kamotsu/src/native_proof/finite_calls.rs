//! Exhaust an integer interval observed in positive option call contracts.
//! Both tails and every integer inside the interval remain proof obligations.
use crate::native_proof::{cases, context};
use std::collections::{BTreeMap, BTreeSet};
use ukehi::term::{eq, infix, int, Bid, Carrier, Op, Term};
use ukehi::{DefinitionBodies, Goal};

fn argument_cases(g: &Goal) -> Option<(Bid, i128, i128)> {
    if g.hyps.len() > 128 || g.binders.len() > 256 {
        return None;
    }
    let Term::Infix(Op::Eq, l, r) = &g.claim else {
        return None;
    };
    if ![l, r].iter().any(
        |v| matches!(v.as_ref(),Term::App(f,xs) if f.as_ref()==&Term::Const("some") && xs.len()==1),
    ) {
        return None;
    }
    let ints: BTreeSet<_> = g
        .binders
        .iter()
        .filter(|b| b.carrier == Carrier::Int)
        .map(|b| b.bv.id)
        .collect();
    let mut referenced = BTreeSet::new();
    let mut fuel = 4096usize;
    for h in &g.hyps {
        let Term::Match(_, arms) = &h.term else {
            continue;
        };
        let mut todo: Vec<_> = arms.iter().map(|(_, t)| t).collect();
        while let Some(t) = todo.pop() {
            fuel = fuel.checked_sub(1)?;
            if let Term::App(f, args) = t {
                if matches!(f.as_ref(), Term::SpecFn { .. }) {
                    for a in args {
                        if let Term::Var(id) = a {
                            if ints.contains(id) {
                                referenced.insert(*id);
                            }
                        }
                    }
                }
            }
            todo.extend(cases::children(t));
        }
    }
    let mut bounds: BTreeMap<Bid, (Option<i128>, Option<i128>)> = BTreeMap::new();
    let mut todo: Vec<_> = g.hyps.iter().map(|h| &h.term).collect();
    while let Some(t) = todo.pop() {
        fuel = fuel.checked_sub(1)?;
        if let Term::Infix(Op::And, l, r) = t {
            todo.extend([l.as_ref(), r.as_ref()]);
            continue;
        }
        if let Term::Infix(Op::Eq, l, r) = t {
            for (boolean, call) in [(l, r), (r, l)] {
                if let (Term::BTrue, Term::App(f, xs)) = (boolean.as_ref(), call.as_ref()) {
                    if matches!(f.as_ref(), Term::Const("decide" | "Makoto.toBool"))
                        && xs.len() == 1
                    {
                        todo.push(&xs[0]);
                    }
                }
            }
        }
        let Term::Infix(op, l, r) = t else { continue };
        let (lhs, rhs, strict) = match op {
            Op::Le => (l, r, false),
            Op::Lt => (l, r, true),
            Op::Ge => (r, l, false),
            Op::Gt => (r, l, true),
            _ => continue,
        };
        match (lhs.as_ref(), rhs.as_ref()) {
            (Term::Var(i), Term::Int(n)) if referenced.contains(i) => {
                let hi = i128::try_from(n).ok()?.checked_sub(i128::from(strict))?;
                let b = bounds.entry(*i).or_default();
                b.1 = Some(b.1.map_or(hi, |v| hi.min(v)));
            }
            (Term::Int(n), Term::Var(i)) if referenced.contains(i) => {
                let lo = i128::try_from(n).ok()?.checked_add(i128::from(strict))?;
                let b = bounds.entry(*i).or_default();
                b.0 = Some(b.0.map_or(lo, |v| lo.max(v)));
            }
            _ => {}
        }
    }
    bounds.into_iter().find_map(|(id, (lo, hi))| {
        let (lo, hi) = (lo?, hi?);
        (1..=15)
            .contains(&hi.checked_sub(lo)?)
            .then_some((id, lo, hi))
    })
}
pub(super) fn goals(input: &Goal, defs: &DefinitionBodies) -> Option<Vec<Goal>> {
    if input.hyps.len() > 128
        || input.binders.len() > 256
        || !matches!(input.claim, Term::Infix(Op::Eq, ..))
        || !input.hyps.iter().any(|h| matches!(h.term, Term::Match(..)))
    {
        return None;
    }
    let mut source = input.clone();
    crate::native_proof::frames::simplify_guards(&mut source);
    cases::simplify(&mut source, &[]).ok()?;
    context::simplify(&mut source).ok()?;
    let (id, lo, hi) = argument_cases(&source)?;
    let x = Term::Var(id);
    let mut alternatives = vec![
        infix(Op::Lt, x.clone(), int(lo)),
        infix(Op::Gt, x.clone(), int(hi)),
    ];
    alternatives.extend((lo..=hi).map(|i| eq(x.clone(), int(i))));
    let mut result = vec![];
    for h in alternatives {
        let mut part = input.clone();
        // Retain the program's original SSA equalities for the concrete
        // evaluator. The interval premise itself fixes the chosen index.
        part.hyps.push(ukehi::Hyp {
            term: h,
            origin: "integer join case".into(),
        });
        defs.evaluate_encodings(&mut part);
        defs.evaluate_context(&mut part);
        result.push(part);
    }
    Some(result)
}

#[cfg(test)]
mod tests {
    use super::*;
    use ukehi::term::{app, app1, imp, le, Bv, Pat};
    use ukehi::{GoalBinder, Hyp};
    #[test]
    fn join_must_be_an_observed_outer_integer_with_both_standalone_bounds() {
        let index = Bv::new("join");
        let other = Bv::new("join");
        let source = Bv::new("result");
        let caller = app(
            Term::SpecFn {
                module: "m".into(),
                name: "arbitrary".into(),
            },
            vec![index.var()],
        );
        let h = |term| Hyp {
            term,
            origin: "example".into(),
        };
        let mut g = Goal {
            binders: vec![
                GoalBinder {
                    bv: index.clone(),
                    carrier: Carrier::Int,
                    source: "index".into(),
                },
                GoalBinder {
                    bv: other.clone(),
                    carrier: Carrier::Int,
                    source: "other".into(),
                },
                GoalBinder {
                    bv: source.clone(),
                    carrier: Carrier::Option(Box::new(Carrier::Int)),
                    source: "option".into(),
                },
            ],
            hyps: vec![
                h(Term::Match(
                    Box::new(source.var()),
                    vec![
                        (Pat::Some(None), eq(caller, int(4))),
                        (Pat::None, Term::True),
                    ],
                )),
                h(le(int(3), index.var())),
                h(le(index.var(), int(8))),
            ],
            claim: eq(source.var(), app1("some", int(17))),
        };
        assert_eq!(argument_cases(&g), Some((index.id, 3, 8)));
        let bound = app1("Makoto.toBool", le(index.var(), int(8)));
        g.hyps[2] = h(eq(Term::BTrue, bound.clone()));
        assert_eq!(argument_cases(&g), Some((index.id, 3, 8)));
        g.hyps[2] = h(eq(bound, Term::BFalse));
        assert!(argument_cases(&g).is_none());
        g.hyps[2] = h(le(other.var(), int(8)));
        assert!(argument_cases(&g).is_none());
        g.hyps[2] = h(imp(Term::False, le(index.var(), int(8))));
        assert!(argument_cases(&g).is_none());
        g.hyps[2] = h(le(index.var(), int(64)));
        assert!(argument_cases(&g).is_none());
    }
}
