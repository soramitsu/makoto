//! At one locally chosen index, compose guarded equalities between observed
//! reads. The arithmetic proof must justify every index guard of the path.
use super::{
    app, bounded, case, context, guards, lengths, lower, predicate_body, premises, quantifiers,
    remove_decide, scalar_logic, R,
};
use crate::native_proof::{cases::closed_outer, instantiate::instance, Branches};
use std::collections::{BTreeSet, HashSet, VecDeque};
use ukehi::term::{conj, infix, Bid, Carrier, Op, Term};
use ukehi::{DefinitionBodies, Goal};

struct Edge {
    a: Term,
    b: Term,
    guards: Vec<Term>,
}

fn reads(t: &Term) -> Option<(&Term, &Term, &Term)> {
    let Term::Infix(Op::Eq, a, b) = t else {
        return None;
    };
    let [a, i] = app(a, "Makoto.Seq.get")? else {
        return None;
    };
    let [b, j] = app(b, "Makoto.Seq.get")? else {
        return None;
    };
    (i == j).then_some((a, b, i))
}

fn collect(
    t: &Term,
    idx: &Term,
    outer: &BTreeSet<Bid>,
    edges: &mut Vec<Edge>,
    budget: &mut usize,
) -> R<()> {
    if edges.len() >= 64 || *budget == 0 {
        return Ok(());
    }
    *budget -= 1;
    if let Term::Infix(Op::And, a, b) = t {
        collect(a, idx, outer, edges, budget)?;
        return collect(b, idx, outer, edges, budget);
    }
    let Term::Forall(b, Carrier::Int, body) = t else {
        return Ok(());
    };
    if outer.contains(&b.id) {
        return Ok(());
    }
    let mut cur = body.as_ref();
    let mut conditions = Vec::new();
    while let Term::Infix(Op::Imp, p, q) = cur {
        if conditions.len() >= 6 {
            return Ok(());
        }
        conditions.push(p.as_ref());
        cur = q;
    }
    let Some((left, right, probe)) = reads(cur) else {
        return Ok(());
    };
    if probe != &b.var()
        || left == right
        || ![left, right]
            .into_iter()
            .all(|x| closed_outer(x, outer, None, &mut 192))
    {
        return Ok(());
    }
    let mut guards = Vec::new();
    for p in conditions {
        let Some(g) = instance(p, &[(b.id, idx)], outer, 0, budget)? else {
            return Ok(());
        };
        guards.push(g);
    }
    edges.push(Edge {
        a: left.clone(),
        b: right.clone(),
        guards,
    });
    Ok(())
}

fn store_edges(t: &Term, i: &Term, stores: &mut Vec<Edge>) {
    let mut list = t;
    while let Some([base, slot, _]) = app(list, "Makoto.Seq.update") {
        if stores.len() >= 48 || stores.iter().any(|e| &e.a == list) {
            break;
        }
        stores.push(Edge {
            a: list.clone(),
            b: base.clone(),
            guards: vec![infix(Op::Ne, i.clone(), slot.clone())],
        });
        list = base;
    }
}

fn path(a: &Term, b: &Term, edges: &[Edge]) -> Option<Vec<Term>> {
    let mut todo = VecDeque::from([(a, Vec::<usize>::new())]);
    let mut seen = HashSet::from([a]);
    while let Some((x, p)) = todo.pop_front() {
        if x == b {
            return Some(
                p.into_iter()
                    .flat_map(|k| edges[k].guards.iter().cloned())
                    .collect(),
            );
        }
        if p.len() >= 8 {
            continue;
        }
        for (k, e) in edges.iter().enumerate() {
            let y = if &e.a == x {
                &e.b
            } else if &e.b == x {
                &e.a
            } else {
                continue;
            };
            if seen.insert(y) {
                let mut next = p.clone();
                next.push(k);
                todo.push_back((y, next));
            }
        }
    }
    None
}

pub(super) fn conditions(goal: &Goal, defs: &DefinitionBodies) -> R<(Goal, bool)> {
    let err = "no guarded read-equality path";
    let mut shape = &goal.claim;
    let mut disjunctive_guard = false;
    for _ in 0..32 {
        shape = match shape {
            Term::Forall(_, _, body) => body,
            Term::Infix(Op::Imp, guard, body) => {
                disjunctive_guard |= matches!(guard.as_ref(), Term::Infix(Op::Or, _, _));
                body
            }
            _ => break,
        };
    }
    if reads(shape).is_none() {
        return Err(err.into());
    }
    let mut fuel = 65536;
    if goal.hyps.len() > 1024
        || goal.binders.len() > 1024
        || !bounded(&goal.claim, &mut fuel, 0)
        || !goal.hyps.iter().all(|h| bounded(&h.term, &mut fuel, 0))
    {
        return Err(err.into());
    }
    let mut g = quantifiers::open_frames(goal)?;
    guards::simplify(&mut g);
    context::simplify(&mut g)?;
    let mut fuel = 65536;
    lengths(&mut g.claim, &mut fuel, 0)?;
    for h in &mut g.hyps {
        lengths(&mut h.term, &mut fuel, 0)?;
    }
    let (left, right, i) = reads(&g.claim).ok_or(err)?;
    let outer = g.binders.iter().map(|b| b.bv.id).collect();
    if ![left, right, i]
        .into_iter()
        .all(|x| closed_outer(x, &outer, None, &mut 256))
    {
        return Err(err.into());
    }
    let mut edges = Vec::new();
    let mut unfolded = 0;
    for h in &g.hyps {
        collect(&h.term, i, &outer, &mut edges, &mut fuel)?;
        if unfolded < 16
            && matches!(&h.term,Term::App(f,_) if matches!(f.as_ref(),Term::SpecFn{..}))
        {
            if let Some(body) = predicate_body(&h.term, defs) {
                collect(&body, i, &outer, &mut edges, &mut fuel)?;
                unfolded += 1;
            }
        }
    }
    let mut stores = Vec::new();
    for x in [left, right]
        .into_iter()
        .chain(edges.iter().flat_map(|e| [&e.a, &e.b]))
    {
        store_edges(x, i, &mut stores);
    }
    edges.extend(stores);
    g.claim = conj(path(left, right, &edges).ok_or(err)?);
    Ok((g, disjunctive_guard))
}

pub(in crate::native_proof) fn matrices(
    goal: &Goal,
    defs: &DefinitionBodies,
) -> R<(Branches, Option<String>)> {
    let (mut g, disjunctive_guard) = conditions(goal, defs)?;
    if disjunctive_guard {
        // An arbitrary untouched index may be on either side of a write.
        // Preserve the complete disjunction when checking the path conditions.
        let types = g
            .binders
            .iter()
            .map(|b| (b.bv.id, b.carrier.clone()))
            .collect();
        g.hyps.retain_mut(|h| {
            if let Some(t) = remove_decide(&h.term) {
                h.term = t;
            }
            scalar_logic(&h.term, &types, &mut 128)
        });
        premises::select(&mut g, 64, 64)?;
        return lower::lower_with_notes(&g);
    }
    case(&g, defs)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::native_proof::{kernel, search};
    use ukehi::term::{and, app, eq, imp, int, le, lt, seq_get, Bv};
    use ukehi::{GoalBinder, Hyp};

    #[test]
    fn a_read_path_requires_the_full_ranges_and_each_store_to_miss() {
        let [a, b, c] = [Bv::new("list"), Bv::new("list"), Bv::new("list")];
        let i = Bv::new("index");
        let same = |from: Term, to: Term, end: i128| {
            let j = Bv::new("index");
            let bounds = and(le(int(0), j.var()), lt(j.var(), int(end)));
            let equality = eq(seq_get(from, j.var()), seq_get(to, j.var()));
            Term::Forall(j, Carrier::Int, Box::new(imp(bounds, equality)))
        };
        for (slot, end, take_second, valid) in [
            (1, 4, true, true),
            (3, 4, true, false),
            (1, 3, true, false),
            (1, 4, false, false),
        ] {
            let store = app(
                Term::Const("Makoto.Seq.update"),
                vec![a.var(), int(slot), int(7)],
            );
            let next = same(b.var(), c.var(), end);
            let g = Goal {
                binders: [&a, &b, &c]
                    .into_iter()
                    .map(|v| GoalBinder {
                        bv: v.clone(),
                        carrier: Carrier::List(Box::new(Carrier::Int)),
                        source: String::new(),
                    })
                    .chain([GoalBinder {
                        bv: i.clone(),
                        carrier: Carrier::Int,
                        source: String::new(),
                    }])
                    .collect(),
                hyps: [
                    same(a.var(), b.var(), 4),
                    if take_second {
                        next
                    } else {
                        Term::Not(Box::new(next))
                    },
                    eq(i.var(), int(3)),
                ]
                .into_iter()
                .map(|term| Hyp {
                    term,
                    origin: String::new(),
                })
                .collect(),
                claim: eq(seq_get(store, i.var()), seq_get(c.var(), i.var())),
            };
            let rows = matrices(&g, &DefinitionBodies::default());
            let accepted = rows.is_ok_and(|(rs, _)| {
                rs.iter()
                    .all(|r| search::refute(r).is_some_and(|w| kernel::check(r, &w).unwrap()))
            });
            assert_eq!(
                accepted, valid,
                "slot {slot}, end {end}, second {take_second}"
            );
        }
    }
    #[test]
    fn both_sides_of_an_untouched_interval_survive_until_arithmetic_replay() {
        use ukehi::term::seq_len;
        let s = Bv::new("list");
        let m = Bv::new("list");
        let q = |i: &Bv, end: i128, lhs: Term| {
            let range = and(le(int(0), i.var()), lt(i.var(), seq_len(s.var())));
            let outside = infix(Op::Or, lt(i.var(), int(2)), le(int(end), i.var()));
            let same = eq(seq_get(lhs, i.var()), seq_get(s.var(), i.var()));
            Term::Forall(
                i.clone(),
                Carrier::Int,
                Box::new(imp(range, imp(outside, same))),
            )
        };
        for (slot, good) in [(4, true), (5, false)] {
            let after = app(
                Term::Const("Makoto.Seq.update"),
                vec![m.var(), int(slot), int(9)],
            );
            let g = Goal {
                binders: [&s, &m]
                    .into_iter()
                    .map(|b| GoalBinder {
                        bv: b.clone(),
                        carrier: Carrier::List(Box::new(Carrier::Int)),
                        source: String::new(),
                    })
                    .collect(),
                hyps: vec![Hyp {
                    term: q(&Bv::new("index"), 4, m.var()),
                    origin: String::new(),
                }],
                claim: q(&Bv::new("index"), 5, after),
            };
            let (rows, _) = matrices(&g, &DefinitionBodies::default()).unwrap();
            assert_eq!(
                rows.iter()
                    .all(|r| search::refute(r).is_some_and(|w| kernel::check(r, &w).unwrap())),
                good
            );
        }
    }
}
