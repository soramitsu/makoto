//! Present a small scalar-only implication to the evidence checker before
//! lowering its surrounding list or record context. Selection affects only
//! which rows are presented. The certificate must refute every returned case.
use super::{lower, Branches};
use std::collections::BTreeSet;
use ukehi::term::{Bid, Carrier, Op, Term};
use ukehi::{Goal, Hyp};

fn variables(t: &Term, ints: &BTreeSet<Bid>, out: &mut BTreeSet<Bid>, left: &mut usize) -> bool {
    if *left == 0 {
        return false;
    }
    *left -= 1;
    match t {
        Term::Int(_) => true,
        Term::Var(id) if ints.contains(id) => {
            out.insert(*id);
            true
        }
        Term::Infix(Op::Add | Op::Sub, a, b) => {
            variables(a, ints, out, left) && variables(b, ints, out, left)
        }
        Term::Neg(x) => variables(x, ints, out, left),
        _ => false,
    }
}
fn comparison(t: &Term, ints: &BTreeSet<Bid>, out: &mut BTreeSet<Bid>) -> bool {
    let t = if let Term::Not(q) = t { q.as_ref() } else { t };
    let Term::Infix(Op::Lt | Op::Le | Op::Gt | Op::Ge | Op::Eq | Op::Ne, l, r) = t else {
        return false;
    };
    let mut left = 48;
    variables(l, ints, out, &mut left) && variables(r, ints, out, &mut left)
}
fn scalar(t: &Term) -> Term {
    if let Term::Infix(Op::Eq, l, r) = t {
        for (wrapped, value) in [(l, r), (r, l)] {
            let Term::App(f, xs) = wrapped.as_ref() else {
                continue;
            };
            let [p] = xs.as_slice() else { continue };
            if !matches!(f.as_ref(), Term::Const("decide" | "Makoto.toBool")) {
                continue;
            }
            if value.as_ref() == &Term::BTrue {
                return p.clone();
            }
            if value.as_ref() == &Term::BFalse {
                return Term::Not(Box::new(p.clone()));
            }
        }
    }
    t.clone()
}
pub(super) fn branches(g: &Goal) -> Option<Branches> {
    let ints: BTreeSet<_> = g
        .binders
        .iter()
        .filter(|b| b.carrier == Carrier::Int)
        .map(|b| b.bv.id)
        .collect();
    let mut relevant = BTreeSet::new();
    if !comparison(&g.claim, &ints, &mut relevant) || relevant.len() > 8 {
        return None;
    }
    let mut sub = Goal {
        binders: g
            .binders
            .iter()
            .filter(|b| relevant.contains(&b.bv.id))
            .cloned()
            .collect(),
        hyps: vec![],
        claim: g.claim.clone(),
    };
    for h in &g.hyps {
        if !super::prefix_copy::bounded(&h.term, &mut 64) {
            continue;
        }
        let term = scalar(&h.term);
        let mut used = BTreeSet::new();
        if comparison(&term, &ints, &mut used) && used.is_subset(&relevant) && sub.hyps.len() < 64 {
            sub.hyps.push(Hyp {
                term,
                origin: h.origin.clone(),
            });
        }
    }
    let (rows, _) = lower::lower_with_notes(&sub).ok()?;
    // Cheap deterministic preference for a matrix with an immediately
    // opposing pair. This does not discharge anything; replay checks weights.
    rows.iter()
        .all(|case| {
            case.iter().enumerate().any(|(i, a)| {
                a[0] < 0 && a[1..].iter().all(|v| *v == 0)
                    || case[..i].iter().any(|b| {
                        a[0] <= -1 - b[0]
                            && a[1..]
                                .iter()
                                .zip(&b[1..])
                                .all(|(&x, &y)| x.checked_neg() == Some(y))
                    })
            })
        })
        .then_some(rows)
}

#[cfg(test)]
mod tests {
    use super::*;
    use ukehi::term::{infix, int, le, lt, Bv};
    use ukehi::GoalBinder;
    #[test]
    fn shifted_loop_endpoint_needs_its_covering_premise() {
        let (pos, i, end) = (Bv::new("pos"), Bv::new("i"), Bv::new("end"));
        let mut goal = Goal {
            binders: [&pos, &i, &end]
                .iter()
                .map(|b| GoalBinder {
                    bv: (*b).clone(),
                    carrier: Carrier::Int,
                    source: "test".into(),
                })
                .collect(),
            hyps: vec![],
            claim: lt(
                infix(Op::Add, pos.var(), infix(Op::Sub, i.var(), int(1))),
                end.var(),
            ),
        };
        assert!(branches(&goal).is_none());
        goal.hyps.push(Hyp {
            term: le(i.var(), infix(Op::Sub, end.var(), pos.var())),
            origin: "bound".into(),
        });
        assert!(branches(&goal).is_some());
        goal.claim = lt(infix(Op::Add, pos.var(), i.var()), end.var());
        assert!(branches(&goal).is_none());
    }
}
