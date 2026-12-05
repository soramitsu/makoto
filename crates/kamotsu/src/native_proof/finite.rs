//! Exhaust an observed integer interval around a word operation. Both
//! unbounded tails remain proof obligations, as does each individual value.
use super::{cases, context, frames};
#[path = "finite_calls.rs"]
mod calls;
#[path = "finite_stride.rs"]
mod stride;
use std::collections::BTreeSet;
use ukehi::term::{eq, infix, int, Bid, Carrier, Op, Term};
use ukehi::{DefinitionBodies, Goal};

fn candidates(goal: &Goal) -> Option<(Bid, i128)> {
    let integers: BTreeSet<_> = goal
        .binders
        .iter()
        .filter(|b| b.carrier == Carrier::Int)
        .map(|b| b.bv.id)
        .collect();
    let mut work = 12_000usize;
    let mut todo = vec![&goal.claim];
    let mut end = 0;
    while let Some(t) = todo.pop() {
        work = work.checked_sub(1)?;
        if let Term::Int(n) = t {
            if let Ok(v) = i128::try_from(n) {
                if (2..=64).contains(&v) {
                    end = end.max(v);
                }
            }
        }
        todo.extend(cases::children(t));
    }
    if end == 0 {
        return None;
    }
    todo.extend(goal.hyps.iter().map(|h| &h.term));
    while let Some(t) = todo.pop() {
        work = work.checked_sub(1)?;
        if let Term::App(f, xs) = t {
            if matches!(
                f.as_ref(),
                Term::Const("Makoto.band" | "Makoto.bor" | "Makoto.bxor")
            ) && xs.len() == 4
            {
                let mut vars = BTreeSet::new();
                let mut visit = vec![&xs[2], &xs[3]];
                while let Some(x) = visit.pop() {
                    work = work.checked_sub(1)?;
                    if let Term::Var(id) = x {
                        vars.insert(*id);
                    }
                    visit.extend(cases::children(x));
                }
                if vars.len() == 1 {
                    let id = *vars.first()?;
                    if integers.contains(&id) {
                        return Some((id, end));
                    }
                }
            }
        }
        todo.extend(cases::children(t));
    }
    None
}
/// A positive constant stride in an outer integer equality means the shift
/// exponent is a multiple of that stride. Keep both unbounded tails explicit.
fn shift_cases(goal: &Goal) -> Option<Vec<(Term, Option<(Term, i128)>)>> {
    if goal.binders.len() > 4096 || goal.hyps.len() > 384 {
        return None;
    }
    let mut todo = vec![&goal.claim];
    // A bound expressed through a specification function can depend on a shift
    // computed earlier in the SSA trace (e.g. the capacity of a packed word).
    let old_call = matches!(&goal.claim,Term::App(f,_) if matches!(f.as_ref(),Term::SpecFn{..}) && goal.hyps.iter().any(|h|matches!(&h.term,Term::App(old,_) if old==f)));
    if old_call
        || matches!(&goal.claim,Term::Infix(Op::Lt,_,limit) if matches!(limit.as_ref(),Term::App(f,_) if matches!(f.as_ref(),Term::SpecFn{..})))
    {
        todo.extend(goal.hyps.iter().map(|h| &h.term));
    }
    let mut left = 8192usize;
    let mut exponent = None;
    while let Some(t) = todo.pop() {
        left = left.checked_sub(1)?;
        match t {
            Term::App(f, args) if f.as_ref() == &Term::Const("Makoto.pow2") => {
                if let [Term::Var(x)] = args.as_slice() {
                    exponent = Some(*x);
                    break;
                }
            }
            Term::Infix(_, a, b) => todo.extend([a.as_ref(), b.as_ref()]),
            _ => {}
        }
    }
    let x = exponent?;
    let ints = goal
        .binders
        .iter()
        .filter(|b| b.carrier == Carrier::Int)
        .map(|b| b.bv.id)
        .collect::<BTreeSet<_>>();
    if !ints.contains(&x) {
        return None;
    }
    let candidate = Term::Var(x);
    fn integer(t: &Term, ints: &BTreeSet<Bid>, left: &mut usize) -> bool {
        if *left == 0 {
            return false;
        }
        *left -= 1;
        match t {
            Term::Int(_) => true,
            Term::Var(x) => ints.contains(x),
            Term::Infix(Op::Sub | Op::Add, a, b) => {
                integer(a, ints, left) && integer(b, ints, left)
            }
            _ => false,
        }
    }
    let mut stride = None;
    let mut hi = None;
    let mut pending = goal.hyps.iter().map(|h| &h.term).collect::<Vec<_>>();
    let mut work = 1024usize;
    while let Some(t) = pending.pop() {
        work = work.checked_sub(1)?;
        match t {
            Term::Infix(Op::And, a, b) => pending.extend([a.as_ref(), b.as_ref()]),
            Term::Infix(Op::Eq, a, b) => {
                for (lhs, rhs) in [(a, b), (b, a)] {
                    if **lhs != candidate {
                        continue;
                    }
                    let Term::Infix(Op::Mul, m, n) = rhs.as_ref() else {
                        continue;
                    };
                    for (term, factor) in [(m, n), (n, m)] {
                        if let Term::Int(c) = factor.as_ref() {
                            if let Ok(s) = i128::try_from(c) {
                                if (2..=64).contains(&s) && integer(term, &ints, &mut 32) {
                                    stride = Some((s, term.as_ref().clone()));
                                }
                            }
                        }
                    }
                }
            }
            Term::Infix(Op::Le, a, b) if **a == candidate => {
                if let Term::Int(n) = b.as_ref() {
                    if let Ok(v) = i128::try_from(n) {
                        if (0..=127).contains(&v) {
                            hi = Some(hi.map_or(v, |k: i128| v.min(k)));
                        }
                    }
                }
            }
            _ => {}
        }
    }
    let (step, index) = stride?;
    let max = hi?;
    if max / step > 12 {
        return None;
    }
    let mut cases = vec![
        (infix(Op::Lt, candidate.clone(), int(0)), None),
        (infix(Op::Gt, candidate.clone(), int(max)), None),
    ];
    for i in 0..=max / step {
        cases.push((
            eq(candidate.clone(), int(i * step)),
            Some((index.clone(), i)),
        ));
    }
    Some(cases)
}

pub(super) fn goals(g: &Goal, defs: &DefinitionBodies) -> Result<Vec<Goal>, String> {
    if let Some(parts) = calls::goals(g, defs) {
        return Ok(parts);
    }
    let mut src = super::quantifiers::open_frames(g)?;
    frames::simplify_guards(&mut src);
    cases::simplify(&mut src, &[])?;
    if let Some(p) = defs.unfold_head(&src.claim)? {
        src.claim = p;
    }
    let stride_cases = shift_cases(g);
    let fixed_stride = stride_cases.is_some();
    let alternatives = if let Some(cases) = stride_cases {
        // Use the original equality when selecting the exponent. The normalizer
        // may have already eliminated that SSA variable in the other goal.
        src = g.clone();
        cases
    } else {
        let (x, end) =
            candidates(&src).ok_or("no small boundary and single-variable word operation")?;
        let mut cases = vec![
            (infix(Op::Lt, Term::Var(x), int(0)), None),
            (infix(Op::Ge, Term::Var(x), int(end)), None),
        ];
        cases.extend((0..end).map(|i| (eq(Term::Var(x), int(i)), None)));
        cases
    };
    let mut out = Vec::with_capacity(alternatives.len());
    for (h, index) in alternatives {
        let mut part = src.clone();
        cases::simplify(&mut part, &[h])?;
        if let Some((base, value)) = index {
            context::simplify(&mut part)?;
            stride::specialize(&mut part, &base, value)?;
            if let Term::Infix(Op::Sub, lhs, rhs) = &base {
                if matches!(lhs.as_ref(), Term::Var(_)) && matches!(rhs.as_ref(), Term::Var(_)) {
                    let at_offset = if value == 0 {
                        *rhs.clone()
                    } else {
                        infix(Op::Add, *rhs.clone(), int(value))
                    };
                    part.hyps.insert(
                        0,
                        ukehi::Hyp {
                            term: eq(*lhs.clone(), at_offset),
                            origin: "position in the selected integer stride".into(),
                        },
                    );
                }
            }
            // Keep the original relation available across positions outside a
            // matching affine expression, such as the base of a sequence read.
            part.hyps.push(ukehi::Hyp {
                term: eq(base, int(value)),
                origin: "exact quotient of the selected positive stride".into(),
            });
        }
        defs.compute(&mut part);
        frames::simplify_guards(&mut part);
        cases::simplify(&mut part, &[])?;
        if fixed_stride {
            context::simplify(&mut part)?;
        }
        out.push(part);
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use ukehi::term::{and, app, nat, not, Bv};
    use ukehi::{GoalBinder, Hyp};
    #[test]
    fn exponent_classes_require_an_unconditional_integer_stride_and_cover_both_tails() {
        let (x, q) = (Bv::new("exponent"), Bv::new("index"));
        let stride = eq(x.var(), infix(Op::Mul, q.var(), int(7)));
        let mut g = Goal {
            binders: [&x, &q]
                .iter()
                .map(|v| GoalBinder {
                    bv: (**v).clone(),
                    carrier: Carrier::Int,
                    source: "test".into(),
                })
                .collect(),
            hyps: vec![
                Hyp {
                    term: stride.clone(),
                    origin: "stride".into(),
                },
                Hyp {
                    term: ukehi::term::le(x.var(), int(17)),
                    origin: "upper".into(),
                },
            ],
            claim: eq(app(Term::Const("Makoto.pow2"), vec![x.var()]), int(0)),
        };
        let actual = shift_cases(&g)
            .unwrap()
            .into_iter()
            .map(|(h, _)| h)
            .collect::<Vec<_>>();
        assert_eq!(
            actual,
            vec![
                infix(Op::Lt, x.var(), int(0)),
                infix(Op::Gt, x.var(), int(17)),
                eq(x.var(), int(0)),
                eq(x.var(), int(7)),
                eq(x.var(), int(14))
            ]
        );
        for k in -10..20 {
            let n = 7 * k;
            assert!(n < 0 || n > 17 || [0, 7, 14].contains(&n));
        }
        g.hyps[0].term = ukehi::term::imp(Term::False, stride);
        assert!(shift_cases(&g).is_none());
        g.hyps[0].term = eq(x.var(), infix(Op::Mul, q.var(), int(-7)));
        assert!(shift_cases(&g).is_none());
    }

    #[test]
    fn a_word_mask_interval_keeps_its_endpoints_and_all_interior_values() {
        let x = Bv::new("x");
        let mask = app(
            Term::Const("Makoto.band"),
            vec![nat(8), Term::BFalse, x.var(), int(3)],
        );
        let defs = DefinitionBodies::default();
        let mut g = Goal {
            binders: vec![GoalBinder {
                bv: x.clone(),
                carrier: Carrier::Int,
                source: String::new(),
            }],
            hyps: vec![Hyp {
                term: eq(mask, int(0)),
                origin: String::new(),
            }],
            claim: not(and(
                infix(Op::Lt, int(0), x.var()),
                infix(Op::Lt, x.var(), int(4)),
            )),
        };
        let verify = |p: &Goal| {
            let parts = goals(p, &defs).unwrap();
            assert_eq!(parts.len(), 6);
            parts.iter().all(|p| {
                [
                    super::super::Translation::Congruence,
                    super::super::Translation::ArithmeticClasses,
                    super::super::Translation::Direct,
                ]
                .into_iter()
                .any(|t| super::super::witness(t, &defs, p).is_ok())
            })
        };
        assert!(verify(&g));
        g.claim = not(and(
            infix(Op::Lt, int(0), x.var()),
            infix(Op::Le, x.var(), int(4)),
        ));
        assert!(!verify(&g));
    }
}
