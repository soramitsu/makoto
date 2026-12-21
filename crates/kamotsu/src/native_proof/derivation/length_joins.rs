//! Producer-only fallback for a list length after a control-flow join.
//! Select the disjunction guarding the returned version first. Normalizing
//! each arm then exposes the option matches inside it. A fixed traversal
//! can close these with bounds witnesses without spending the general tree
//! search budget on permutations of the same splits. Replay still expands
//! every premise and constructor and checks every leaf.
use super::{
    expand, split_candidates, witness, DefinitionBodies, Goal, Op, Step, Term, Translation,
    MAX_STEPS,
};
use ukehi::term::{Bid, Carrier};

fn length(t: &Term) -> Option<Bid> {
    let Term::App(f, args) = t else { return None };
    let [Term::Var(id)] = args.as_slice() else {
        return None;
    };
    (f.as_ref() == &Term::Const("Makoto.Seq.len")).then_some(*id)
}

fn outer(g: &Goal) -> Option<Step> {
    let Term::Infix(Op::Eq, a, b) = &g.claim else {
        return None;
    };
    let result = Term::Var(length(a).or_else(|| length(b))?);
    let guard = g.hyps.iter().find_map(|h| {
        let Term::Infix(Op::Imp, guard, assignment) = &h.term else {
            return None;
        };
        let Term::Infix(Op::Eq, dst, _) = assignment.as_ref() else {
            return None;
        };
        (dst.as_ref() == &result).then_some(guard)
    })?;
    let i = g.hyps.iter().position(
        |h| matches!(&h.term, Term::Infix(Op::Or, left, right) if left == guard || right == guard),
    )?;
    Some(Step::Premise(i.try_into().ok()?))
}

pub(super) fn produce(g: &Goal, defs: &DefinitionBodies) -> Option<(Vec<Step>, Vec<Vec<u64>>)> {
    let first = outer(g)?;
    if !g
        .binders
        .iter()
        .any(|b| matches!(b.carrier, Carrier::Option(_)))
    {
        return None;
    }
    let mut steps = Vec::new();
    let mut weights = Vec::new();
    let mut todo = vec![(g.clone(), 0)];
    while let Some((part, depth)) = todo.pop() {
        if steps.len() + todo.len() >= MAX_STEPS || depth > 8 {
            return None;
        }
        let step = if depth == 0 {
            first
        } else if let Ok(found) = witness(Translation::Bounds, defs, &part) {
            steps.push(Step::By(Translation::Bounds));
            weights.extend(found);
            continue;
        } else {
            let i = split_candidates(&part, defs)
                .into_iter()
                .find(|&i| matches!(part.binders[usize::from(i)].carrier, Carrier::Option(_)))?;
            Step::Split(i)
        };
        steps.push(step);
        let parts = expand(step, &part, defs).ok()?;
        todo.extend(parts.into_iter().rev().map(|p| (p, depth + 1)));
    }
    Some((steps, weights))
}
