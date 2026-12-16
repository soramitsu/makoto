//! Two writes at distinct keys commute. At one key the final write wins.
//! Removing an absent key is the identity. Check precisely these equations
//! on outer variables of the regenerated goal. No equation, case selection
//! or side condition is supplied by the producer.
use super::map_cancel::{absent, carrier};
use super::{applied, Carrier, Goal, Term, LIMIT, MAX_FACTS, R};
use std::collections::BTreeSet;
use ukehi::term::Op;

#[derive(Clone, Copy, PartialEq)]
struct Write<'a> {
    key: &'a Term,
    // None is a removal. An insertion always carries the exact written value.
    value: Option<&'a Term>,
}

fn peel(term: &Term) -> Option<(&Term, Write<'_>)> {
    if let Some([m, k, v]) = applied(term, "Makoto.V2.Map.insert") {
        Some((
            m,
            Write {
                key: k,
                value: Some(v),
            },
        ))
    } else if let Some([m, k]) = applied(term, "Makoto.V2.Map.remove") {
        Some((
            m,
            Write {
                key: k,
                value: None,
            },
        ))
    } else {
        None
    }
}

fn typed(goal: &Goal, base: &Term, write: Write<'_>) -> bool {
    let Some(Carrier::Map(k, v)) = carrier(goal, base) else {
        return false;
    };
    carrier(goal, write.key) == Some(k.as_ref())
        && write
            .value
            .is_none_or(|x| carrier(goal, x) == Some(v.as_ref()))
}

fn matches(goal: &Goal, lhs: &Term, rhs: &Term) -> Option<()> {
    let (prefix, last) = peel(lhs)?;
    let Some((base, first)) = peel(prefix) else {
        if prefix != rhs || last.value.is_some() || !typed(goal, prefix, last) {
            return None;
        }
        let missing = absent(prefix, last.key);
        return goal.hyps.iter().any(|h| h.term == missing).then_some(());
    };
    if !typed(goal, base, first) || !typed(goal, base, last) {
        return None;
    }
    let (right, end) = peel(rhs)?;
    if first.key == last.key {
        return (right == base && end == last).then_some(());
    }
    let (original, start) = peel(right)?;
    if original != base || start != last || end != first {
        return None;
    }
    // Different binder IDs alone never establish a disequality. Only
    // accept a whole positive premise for exactly the two updated keys.
    goal.hyps
        .iter()
        .any(|h| {
            matches!(&h.term, Term::Infix(Op::Ne, a, b)
            if (a.as_ref() == first.key && b.as_ref() == last.key)
            || (a.as_ref() == last.key && b.as_ref() == first.key))
        })
        .then_some(())
}

pub(super) fn prepare(goal: &Goal) -> R<Goal> {
    if goal.binders.len() > MAX_FACTS || goal.hyps.len() > MAX_FACTS {
        return Err(LIMIT.into());
    }
    let Term::Infix(Op::Eq, a, b) = &goal.claim else {
        return Err("no map equation".into());
    };
    if goal
        .binders
        .iter()
        .map(|b| b.bv.id)
        .collect::<BTreeSet<_>>()
        .len()
        != goal.binders.len()
        || matches(goal, a, b)
            .or_else(|| matches(goal, b, a))
            .is_none()
    {
        return Err("no checked map update law".into());
    }
    Ok(Goal {
        binders: vec![],
        hyps: vec![],
        claim: Term::True,
    })
}
