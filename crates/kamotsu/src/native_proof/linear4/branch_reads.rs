//! Prove a read unchanged through nested joins. Follow only assignments
//! to the requested version. Each split requires a disjunction in the
//! current context, and both guarded paths must reach the same old root.
use super::joined_reads::{assignment, collect, framed};
use super::{applied, conjuncts, Prep, LIMIT, MAX_FACTS, R};
use ukehi::term::{eq, seq_get, Op, Term};

/// Activate one layer of guarded premises. Retain implications under other
/// guards so an earlier join can still be followed from this branch.
fn select<'a>(facts: &[&'a Term], guard: &Term) -> R<Vec<&'a Term>> {
    let mut arm = Vec::new();
    for &fact in facts {
        match fact {
            Term::Infix(Op::Imp, g, body) if g.as_ref() == guard => collect(body, &mut arm)?,
            _ => collect(fact, &mut arm)?,
        }
    }
    Ok(arm)
}

fn assigns(facts: &[&Term], guard: &Term, version: &Term) -> bool {
    facts.iter().any(|fact| {
        matches!(fact, Term::Infix(Op::Imp, g, body)
        if g.as_ref() == guard && assignment(body).is_some_and(|(v, _)| v == version))
    })
}

pub(super) type Framed = fn(&[&Term], &Term, &Term, &Term, &Term, &Term) -> bool;

/// If this succeeds, these facts imply get(version, j) = get(old, j).
/// Each splice uses bounds, width, and disjointness from its own path.
/// Cyclic aliases and exhausted bounds cannot justify an equation.
fn preserves(
    facts: &[&Term],
    version: &Term,
    old: &Term,
    j: &Term,
    depth: usize,
    budget: &mut usize,
    check: Framed,
) -> R<bool> {
    *budget = budget.checked_sub(1).ok_or(LIMIT)?;
    if version == old {
        return Ok(true);
    }
    if depth == 0 {
        return Err(LIMIT.into());
    }
    if let Some((_, value)) = facts
        .iter()
        .filter_map(|h| assignment(h))
        .find(|(v, _)| *v == version)
    {
        if matches!(value, Term::Var(_)) {
            return preserves(facts, value, old, j, depth - 1, budget, check);
        }
        let Some([prev, lo, hi, reply]) = applied(value, "Makoto.V2.list_splice") else {
            return Ok(false);
        };
        if !matches!(prev, Term::Var(_)) || !check(facts, prev, lo, hi, reply, j) {
            return Ok(false);
        }
        return preserves(facts, prev, old, j, depth - 1, budget, check);
    }
    for h in facts {
        let Term::Infix(Op::Or, yes, no) = h else {
            continue;
        };
        if assigns(facts, yes, version) && assigns(facts, no, version) {
            return Ok(
                preserves(&select(facts, yes)?, version, old, j, depth - 1, budget, check)?
                    && preserves(&select(facts, no)?, version, old, j, depth - 1, budget, check)?,
            );
        }
    }
    Ok(false)
}

pub(super) fn normalize(p: &mut Prep) -> R<()> {
    let facts = conjuncts(&p.goal);
    if facts.len() > MAX_FACTS * 3 {
        return Err(LIMIT.into());
    }
    if !facts.iter().any(|h| matches!(h, Term::Infix(Op::Or, ..))) {
        return Err("no branch cover".into());
    }
    let mut earlier = Vec::new();
    let mut derived = Vec::new();
    let mut budget = MAX_FACTS * 8;
    for (_, read) in facts.iter().filter_map(|h| assignment(h)) {
        let Some([current @ Term::Var(_), j]) = applied(read, "Makoto.Seq.get") else {
            continue;
        };
        if !p.closed(read) || p.list_carrier(current).is_none() {
            continue;
        }
        for &old in &earlier {
            if current != old
                && p.list_carrier(current) == p.list_carrier(old)
                && preserves(&facts, current, old, j, 32, &mut budget, framed)?
            {
                let fact = eq(read.clone(), seq_get(old.clone(), j.clone()));
                if !derived.contains(&fact) {
                    if derived.len() >= MAX_FACTS {
                        return Err(LIMIT.into());
                    }
                    derived.push(fact);
                }
            }
        }
        if !earlier.contains(&current) {
            earlier.push(current);
        }
    }
    if derived.is_empty() {
        return Err("no preserved read through branches".into());
    }
    for h in derived {
        p.fact(h, "branch slice read")?;
    }
    Ok(())
}

/// A loop invariant often compares a read directly to a snapshot. The
/// goal identifies the requested read but supplies no equations. Recover
/// its pre-head version from an unconditional invariant and prove the
/// frame equation from the guarded updates alone.
pub(super) fn frame(p: &mut Prep) -> R<()> {
    let fact = frame_equation(p, framed)?;
    p.fact(fact, "loop frame read")
}

pub(super) fn frame_equation(p: &Prep, check: Framed) -> R<Term> {
    let Term::Infix(Op::Eq, left, right) = &p.goal.claim else {
        return Err("no read equality".into());
    };
    let facts = conjuncts(&p.goal);
    if facts.len() > MAX_FACTS * 3 {
        return Err(LIMIT.into());
    }
    let mut budget = MAX_FACTS * 8;
    for (read, snapshot) in [(left, right), (right, left)] {
        let Some([current @ Term::Var(_), j]) = applied(read, "Makoto.Seq.get") else {
            continue;
        };
        if !p.closed(read) || p.list_carrier(current).is_none() {
            continue;
        }
        for h in &facts {
            let Term::Infix(Op::Eq, a, b) = h else {
                continue;
            };
            let previous = if a == snapshot {
                b
            } else if b == snapshot {
                a
            } else {
                continue;
            };
            let Some([old @ Term::Var(_), k]) = applied(previous, "Makoto.Seq.get") else {
                continue;
            };
            if j == k
                && current != old
                && p.list_carrier(current) == p.list_carrier(old)
                && preserves(&facts, current, old, j, 32, &mut budget, check)?
            {
                return Ok(eq((**read).clone(), (**previous).clone()));
            }
        }
    }
    Err("no preserved loop read".into())
}
