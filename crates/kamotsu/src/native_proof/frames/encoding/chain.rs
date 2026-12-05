//! Compose positive agreements outside half-open write ranges. Every link is
//! regenerated from a universal hypothesis or a positive declaration body.
use super::{agreement, app, bin, conjuncts, Agreement};
use crate::native_proof::cases::closed_outer;
use std::collections::BTreeSet;
use ukehi::term::{and, conj, infix, int, le, seq_len, Bid, Carrier, Op, Term};
use ukehi::{DefinitionBodies, Goal};

fn outer_agreement<'a>(t: &'a Term, outer: &BTreeSet<Bid>) -> Option<Agreement<'a>> {
    let a = agreement(t)?;
    [a.before, a.after, a.start, a.end]
        .into_iter()
        .all(|x| closed_outer(x, outer, None, &mut 96))
        .then_some(a)
}

fn other<'a>(a: &Agreement<'a>, x: &Term) -> Option<&'a Term> {
    if a.before == x {
        Some(a.after)
    } else if a.after == x {
        Some(a.before)
    } else {
        None
    }
}

fn conditions(target: &Agreement<'_>, links: &[&Agreement<'_>]) -> Term {
    let mut conds = Vec::new();
    // The target is quantified up to len(target.before). Require the length
    // bound of every universal in the chain to include all those indices.
    for a in links {
        if target.before != a.before {
            conds.push(le(
                seq_len(target.before.clone()),
                seq_len(a.before.clone()),
            ));
        }
        conds.push(le(target.start.clone(), a.start.clone()));
        conds.push(le(a.end.clone(), target.end.clone()));
    }
    conj(conds)
}

// A contiguous slice invariant can also cover the untouched range, including
// the common case where the write starts at zero. Each of the two untouched
// intervals must be empty or covered by the positive agreement.
fn contiguous(t: &Term, target: &Agreement<'_>, outer: &BTreeSet<Bid>) -> Option<Term> {
    let Term::Forall(b, Carrier::Int, body) = t else {
        return None;
    };
    let (bounds, same) = bin(body, Op::Imp)?;
    let (lo, hi) = bin(bounds, Op::And)?;
    let (start, i) = bin(lo, Op::Le)?;
    let (j, end) = bin(hi, Op::Lt)?;
    if i != &b.var() || j != i {
        return None;
    }
    let (left, right) = bin(same, Op::Eq)?;
    let [s, ix] = app(left, "Makoto.Seq.get")? else {
        return None;
    };
    let [r, jx] = app(right, "Makoto.Seq.get")? else {
        return None;
    };
    if ix != i
        || jx != i
        || !((s == target.before && r == target.after) || (r == target.before && s == target.after))
        || ![start, end]
            .iter()
            .all(|t| closed_outer(t, outer, None, &mut 96))
    {
        return None;
    }
    let n = seq_len(target.before.clone());
    let left = infix(
        Op::Or,
        le(target.start.clone(), int(0)),
        and(
            le(start.clone(), int(0)),
            le(target.start.clone(), end.clone()),
        ),
    );
    let right = infix(
        Op::Or,
        le(n.clone(), target.end.clone()),
        and(le(start.clone(), target.end.clone()), le(n, end.clone())),
    );
    Some(and(left, right))
}

pub(in crate::native_proof::frames) fn sufficient(
    g: &Goal,
    claim: &Term,
    defs: &DefinitionBodies,
) -> Option<Term> {
    if !matches!(claim, Term::Forall(..)) || g.hyps.len() > 1024 {
        return None;
    }
    let outer = g.binders.iter().map(|b| b.bv.id).collect();
    let target = outer_agreement(claim, &outer)?;
    if target.before == target.after {
        return Some(Term::True);
    }
    let mut facts = Vec::new();
    let mut bodies = Vec::new();
    let mut interval = None;
    for h in &g.hyps {
        let mut leaves = Vec::new();
        conjuncts(&h.term, &mut leaves);
        for t in leaves {
            if interval.is_none() {
                interval = contiguous(t, &target, &outer);
            }
            if let Some(a) = outer_agreement(t, &outer) {
                facts.push(a);
            } else if bodies.len() < 24 {
                if let Term::App(f, xs) = t {
                    if xs.len() == 4
                        && matches!(f.as_ref(), Term::SpecFn { .. })
                        && (xs.contains(target.before) || xs.contains(target.after))
                    {
                        if let Some(body) = defs.unfold_head(t).ok()? {
                            bodies.push(body);
                        }
                    }
                }
            }
        }
        if facts.len() >= 48 {
            break;
        }
    }
    for t in &bodies {
        let mut leaves = Vec::new();
        conjuncts(t, &mut leaves);
        facts.extend(
            leaves
                .into_iter()
                .filter_map(|p| outer_agreement(p, &outer)),
        );
        if facts.len() >= 48 {
            break;
        }
    }
    let edges = facts.iter().take(48);
    for a in edges.clone() {
        if other(a, target.before) == Some(target.after) {
            return Some(conditions(&target, &[a]));
        }
    }
    for a in edges.clone() {
        let Some(via) = other(a, target.before) else {
            continue;
        };
        for b in edges.clone() {
            if other(b, via) == Some(target.after) {
                return Some(conditions(&target, &[a, b]));
            }
        }
    }
    interval
}
