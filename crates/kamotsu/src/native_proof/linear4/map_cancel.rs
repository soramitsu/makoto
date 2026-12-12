//! Inverse updates for the mathematical maps of Makoto.V2. At any key
//! different from k both writes leave m unchanged. At k the last write
//! returns exactly the option supplied by the checked lookup premise.
//! Thus the two functions agree pointwise, including for an absent key.
//! In the option case this argument must hold in *both* arms.
use super::{applied, Bid, Carrier, DefinitionBodies, Goal, Pat, Term, LIMIT, MAX_FACTS, R};
use std::collections::BTreeSet;
use ukehi::term::{app, app1, eq, not, Op};

const INSERT: &str = "Makoto.V2.Map.insert";
const REMOVE: &str = "Makoto.V2.Map.remove";

pub(super) fn prepare(goal: &Goal, definitions: &DefinitionBodies) -> R<Goal> {
    if goal.binders.len() > MAX_FACTS || goal.hyps.len() > MAX_FACTS {
        return Err(LIMIT.into());
    }
    if cancellation(goal, definitions).is_none() {
        return Err("no inverse map update".into());
    }
    Ok(Goal {
        binders: vec![],
        hyps: vec![],
        claim: Term::True,
    })
}

pub(super) fn carrier<'a>(goal: &'a Goal, term: &Term) -> Option<&'a Carrier> {
    let Term::Var(id) = term else { return None };
    Some(&goal.binders.iter().find(|b| b.bv.id == *id)?.carrier)
}

pub(super) fn absent(map: &Term, key: &Term) -> Term {
    let dom = app1("Makoto.V2.Map.dom", map.clone());
    not(eq(
        app(
            Term::Const("Makoto.V2.Set.contains"),
            vec![dom, key.clone()],
        ),
        Term::BTrue,
    ))
}

/// Match a complete option case split on exactly the saved option. Its
/// payload must be local to the Some arm, distinct from all outer names.
fn split<'a>(
    term: &'a Term,
    prev: &Term,
    outer: &BTreeSet<Bid>,
) -> Option<(Term, &'a Term, &'a Term)> {
    let Term::Match(subject, arms) = term else {
        return None;
    };
    let [(Pat::Some(Some(x)), some), (Pat::None, none)] = arms.as_slice() else {
        return None;
    };
    if subject.as_ref() != prev || outer.contains(&x.id) {
        return None;
    }
    Some((Term::Proj(Box::new(x.var()), "elems".into()), some, none))
}

fn cancellation(goal: &Goal, definitions: &DefinitionBodies) -> Option<()> {
    let Term::Infix(Op::Eq, lhs, m) = &goal.claim else {
        return None;
    };
    let map = carrier(goal, m)?;
    let Carrier::Map(k, v) = map else {
        return None;
    };
    let Term::App(head, args) = lhs.as_ref() else {
        return None;
    };
    let [first, key, ..] = args.as_slice() else {
        return None;
    };
    if carrier(goal, key)? != k.as_ref() {
        return None;
    }
    // A single arbitrary write, on this very map and key. Only typed
    // variables can occur in its arguments, so unfolding stays shallow.
    let original = match (applied(first, INSERT), applied(first, REMOVE)) {
        (Some([base, at, new]), None) if carrier(goal, new)? == v.as_ref() => (base, at),
        (None, Some([base, at])) => (base, at),
        _ => return None,
    };
    if original != (m.as_ref(), key) {
        return None;
    }
    let outer = goal
        .binders
        .iter()
        .map(|b| b.bv.id)
        .collect::<BTreeSet<_>>();
    if outer.len() != goal.binders.len() {
        return None;
    }
    let lookup = app(
        Term::Const("Makoto.V2.Map.get"),
        vec![m.as_ref().clone(), key.clone()],
    );
    // Only whole, positive hypotheses are premises. No search inside a
    // guard, disjunction, negation or an unrelated match.
    let proved = match (head.as_ref(), args.as_slice()) {
        (Term::Const(INSERT), [_, _, saved]) if carrier(goal, saved)? == v.as_ref() => {
            let expected = eq(lookup, app1("some", saved.clone()));
            goal.hyps.iter().any(|h| h.term == expected)
        }
        (Term::Const(REMOVE), [_, _]) => {
            let missing = absent(m, key);
            goal.hyps.iter().any(|h| match &h.term {
                Term::Infix(Op::Eq, a, b) if a.as_ref() == &lookup => {
                    matches!(b.as_ref(), Term::NoneLit(c) if c == v.as_ref())
                }
                term => term == &missing,
            })
        }
        (Term::SpecFn { module, name }, [_, _, prev]) => {
            let option = carrier(goal, prev)?;
            let Carrier::Option(payload) = option else {
                return None;
            };
            let (Carrier::Vector(elem), Carrier::List(item)) = (payload.as_ref(), v.as_ref())
            else {
                return None;
            };
            let (params, result, _) = definitions.admitted_equation(module, name)?;
            let [(_, a), (_, b), (_, c)] = params else {
                return None;
            };
            if elem != item || a != map || b != k.as_ref() || c != option || result != map {
                return None;
            }
            // Regenerate the admitted body for the actual arguments. A
            // helper's name or a claimed equation never suffices.
            let body = definitions.observed_body(lhs, &outer)?;
            let (elems, present, missing) = split(&body, prev, &outer)?;
            if present != &app(Term::Const(INSERT), vec![first.clone(), key.clone(), elems])
                || missing != &app(Term::Const(REMOVE), vec![first.clone(), key.clone()])
            {
                return None;
            }
            let no_key = absent(m, key);
            goal.hyps.iter().any(|h| {
                let Some((saved, yes, no)) = split(&h.term, prev, &outer) else {
                    return false;
                };
                *yes == eq(lookup.clone(), app1("some", saved)) && *no == no_key
            })
        }
        _ => false,
    };
    proved.then_some(())
}
