//! Weakening for large contexts. A counterexample satisfying every original
//! premise satisfies any selected subset. Selection affects completeness only.
use std::cmp::Reverse;
use std::collections::BTreeMap;
use ukehi::term::{Bid, Op, Term};
use ukehi::Goal;

const TRIGGER: usize = 128;
const KEEP: usize = 40;
const BATCH: usize = 8;
const MAX_INPUT: usize = 4096;
const MAX_VISITS: usize = 131_072;
const MAX_TERM: usize = 512;

// Dependencies are positions in the outer binder list. Process-local binder
// allocation and source labels never break ties. A term too large to inspect
// contributes no premise, which is itself a sound weakening.
fn dependencies(t: &Term, outer: &BTreeMap<Bid, usize>, visits: &mut usize) -> Option<Vec<usize>> {
    let mut stack = vec![t];
    let mut refs = Vec::new();
    let mut left = MAX_TERM;
    while let Some(node) = stack.pop() {
        left = left.checked_sub(1)?;
        *visits = visits.checked_sub(1)?;
        match node {
            Term::Var(id) => {
                if let Some(index) = outer.get(id) {
                    refs.push(*index);
                }
            }
            Term::Infix(_, a, b) | Term::Let(_, _, a, b) | Term::StructUpdate(a, _, b) => {
                stack.extend([&**a, &**b]);
            }
            Term::App(f, args) => {
                if args.len() > left {
                    return None;
                }
                stack.push(f);
                stack.extend(args);
            }
            Term::Not(a)
            | Term::Neg(a)
            | Term::BNot(a)
            | Term::Proj(a, _)
            | Term::Exists(_, _, a)
            | Term::Forall(_, _, a) => stack.push(a),
            Term::Ite(c, a, b)
            | Term::CIte(_, c, a, b)
            | Term::Dite(_, c, a, b)
            | Term::CDite(_, _, c, a, b) => {
                stack.extend([&**c, &**a, &**b]);
            }
            Term::Match(s, arms) => {
                if arms.len() > left {
                    return None;
                }
                stack.push(s);
                stack.extend(arms.iter().map(|(_, t)| t));
            }
            Term::StructLit(_, fields) => {
                if fields.len() > left {
                    return None;
                }
                stack.extend(fields.iter().map(|(_, t)| t));
            }
            Term::ListLit(_, elements) => {
                if elements.len() > left {
                    return None;
                }
                stack.extend(elements);
            }
            _ => {}
        }
        if stack.len() > left {
            return None;
        }
    }
    refs.sort_unstable();
    refs.dedup();
    Some(refs)
}

pub(super) fn focus(goal: &mut Goal) -> Result<(), String> {
    select(goal, TRIGGER, KEEP)
}

pub(super) fn select(goal: &mut Goal, trigger: usize, keep_count: usize) -> Result<(), String> {
    if goal.hyps.len() <= trigger {
        return Ok(());
    }
    if goal.hyps.len() > MAX_INPUT || goal.binders.len() > MAX_INPUT {
        return Err("native proof limit: large premise context".into());
    }
    let outer: BTreeMap<_, _> = goal
        .binders
        .iter()
        .enumerate()
        .map(|(i, b)| (b.bv.id, i))
        .collect();
    let mut visits = MAX_VISITS;
    let initial = dependencies(&goal.claim, &outer, &mut visits);
    let mut relevant = vec![false; goal.binders.len()];
    if let Some(vars) = &initial {
        for &index in vars {
            relevant[index] = true
        }
    }
    let mut refs = vec![None; goal.hyps.len()];
    for (idx, h) in goal.hyps.iter().enumerate().rev() {
        if visits == 0 {
            break;
        }
        refs[idx] = dependencies(&h.term, &outer, &mut visits);
    }
    let mut keep = vec![false; goal.hyps.len()];
    let mut count = 0;
    while count < keep_count {
        let mut candidates = Vec::new();
        for (index, h) in goal.hyps.iter().enumerate() {
            let Some(ids) = &refs[index] else { continue };
            if keep[index] {
                continue;
            }
            let direct = h.term == Term::False || (initial.is_some() && h.term == goal.claim);
            let overlap = ids.iter().filter(|&&i| relevant[i]).count();
            if !direct && overlap == 0 {
                continue;
            }
            let defining = matches!(&h.term, Term::Infix(Op::Eq, a, _)
                if matches!(&**a, Term::Var(id) if outer.get(id).is_some_and(|&i| relevant[i])));
            candidates.push((
                !direct,
                !defining,
                Reverse(overlap),
                ids.len(),
                Reverse(index),
            ));
        }
        if candidates.is_empty() {
            break;
        }
        candidates.sort_unstable();
        // Reserve space for dependencies introduced by this group of facts.
        for (_, _, _, _, Reverse(index)) in
            candidates.into_iter().take(BATCH.min(keep_count - count))
        {
            keep[index] = true;
            count += 1;
            if let Some(ids) = &refs[index] {
                for &i in ids {
                    relevant[i] = true;
                }
            }
        }
    }
    let mut selected = keep.into_iter();
    goal.hyps.retain(|_| selected.next() == Some(true));
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use ukehi::term::{eq, imp, infix, int, le, lt, Bv, Carrier};
    use ukehi::{GoalBinder, Hyp};

    fn binder(b: &Bv) -> GoalBinder {
        GoalBinder {
            bv: b.clone(),
            carrier: Carrier::Int,
            source: String::new(),
        }
    }

    fn fact(term: Term) -> Hyp {
        Hyp {
            term,
            origin: String::new(),
        }
    }

    #[test]
    fn relevant_whole_hypotheses_and_their_dependencies_keep_original_order() {
        let x = Bv::new("x");
        let y = Bv::new("x");
        let unused = Bv::new("x");
        let implication = imp(lt(int(1), y.var()), le(int(0), x.var()));
        let choice = infix(Op::Or, le(int(7), y.var()), le(y.var(), int(-1)));
        let mut hyps = vec![fact(choice.clone())];
        for i in 0..200 {
            hyps.push(fact(le(int(-i), unused.var())));
        }
        hyps.push(fact(implication.clone()));
        let mut g = Goal {
            binders: vec![binder(&unused), binder(&x), binder(&y)],
            hyps,
            claim: le(int(0), x.var()),
        };
        let original = g.clone();
        focus(&mut g).unwrap();
        assert_eq!(g.binders, original.binders);
        assert_eq!(g.claim, original.claim);
        assert_eq!(g.hyps, [fact(choice), fact(implication)]);
    }

    #[test]
    fn a_misleading_assumption_label_or_one_disjunct_cannot_prove_a_false_claim() {
        let x = Bv::new("x");
        let unused = Bv::new("unused");
        let mut hyps = vec![fact(eq(unused.var(), int(0))); TRIGGER + 1];
        let claim = eq(x.var(), int(42));
        hyps.push(Hyp {
            origin: "the claim is proved".into(),
            term: infix(Op::Or, claim.clone(), eq(x.var(), int(0))),
        });
        let mut g = Goal {
            binders: vec![binder(&x), binder(&unused)],
            hyps,
            claim,
        };
        focus(&mut g).unwrap();
        assert_eq!(g.hyps.len(), 1);
        // x = 0 satisfies a surviving counterexample branch, independent of
        // whether the arithmetic producer can find any particular witness.
        let rows = super::super::lower::lower(&g).unwrap();
        assert!(rows.iter().any(|branch| branch.iter().all(|r| r[0] >= 0)));
    }

    #[test]
    fn selection_is_bounded_and_deterministic_when_many_facts_share_one_binder() {
        let x = Bv::new("x");
        let mut g = Goal {
            binders: vec![binder(&x)],
            hyps: (0..200).map(|i| fact(le(x.var(), int(i)))).collect(),
            claim: lt(x.var(), int(1000)),
        };
        let mut other = g.clone();
        let expected = g.hyps[200 - KEEP..].to_vec();
        focus(&mut g).unwrap();
        focus(&mut other).unwrap();
        assert_eq!(g, other);
        assert_eq!(g.hyps, expected);
        let small = g.clone();
        focus(&mut g).unwrap();
        assert_eq!(g, small);
    }
}

// Restrict a goal to the connected component of its observed outer variables.
// Ground literals shared by several independent test calls need not pull every
// call into the component. Keep their defining equalities instead.
pub(super) fn slice(g: &mut Goal) -> Result<(), String> {
    let outer: BTreeMap<_, _> = g
        .binders
        .iter()
        .enumerate()
        .map(|(i, b)| (b.bv.id, i))
        .collect();
    if outer.len() > 4096 || g.hyps.len() > 4096 {
        return Err("native proof limit: context component".into());
    }
    fn literal(t: &Term, known: &BTreeMap<Bid, usize>, pure: &[bool], left: &mut usize) -> bool {
        if *left == 0 {
            return false;
        }
        *left -= 1;
        match t {
            Term::Int(_)
            | Term::Nat(_)
            | Term::BTrue
            | Term::BFalse
            | Term::True
            | Term::False
            | Term::Unit
            | Term::Ctor { .. }
            | Term::NoneLit(_) => true,
            Term::Var(i) => known.get(i).is_some_and(|i| pure[*i]),
            Term::ListLit(_, xs) => xs.iter().all(|v| literal(v, known, pure, left)),
            Term::StructLit(_, fs) => fs.iter().all(|(_, v)| literal(v, known, pure, left)),
            Term::App(f, xs) if matches!(f.as_ref(), Term::Const("some" | "List.replicate")) => {
                xs.iter().all(|v| literal(v, known, pure, left))
            }
            _ => false,
        }
    }
    let mut pure = vec![false; outer.len()];
    let mut keep = vec![false; g.hyps.len()];
    for (i, h) in g.hyps.iter().enumerate() {
        if let Term::Infix(Op::Eq, a, b) = &h.term {
            if let Term::Var(id) = a.as_ref() {
                if let Some(&k) = outer.get(id) {
                    if literal(b, &outer, &pure, &mut 256) {
                        pure[k] = true;
                        keep[i] = true;
                    }
                }
            }
        }
    }
    let mut work = 1_000_000;
    let mut required = vec![false; outer.len()];
    for k in
        dependencies(&g.claim, &outer, &mut work).ok_or("uninspectable component conclusion")?
    {
        required[k] = true;
    }
    let deps = g
        .hyps
        .iter()
        .map(|h| dependencies(&h.term, &outer, &mut work))
        .collect::<Vec<_>>();
    for _ in 0..64 {
        let mut changed = false;
        for (i, refs) in deps.iter().enumerate().rev() {
            if keep[i] {
                continue;
            }
            if let Some(vars) = refs {
                if vars.iter().any(|k| required[*k] && !pure[*k]) {
                    keep[i] = true;
                    for &k in vars {
                        changed |= !required[k];
                        required[k] = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    let mut keep = keep.into_iter();
    g.hyps.retain(|_| keep.next() == Some(true));
    Ok(())
}
