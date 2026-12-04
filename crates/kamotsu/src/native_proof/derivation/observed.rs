//! Select an actual application or conditional outside any local binder.
//! A call can be replaced by its exact guarded declaration body. A condition
//! and its negation cover all models; both children retain the chosen premise.
use super::{cases, DefinitionBodies, Goal, Term, R};
use std::collections::HashSet;
use ukehi::{
    term::{not, Op},
    Hyp,
};
#[derive(Clone, Copy)]
pub(super) enum Kind {
    Call,
    Condition,
}
pub(super) fn collect<'a>(g: &'a Goal, kind: Kind) -> Vec<&'a Term> {
    let mut todo: Vec<_> = g.hyps.iter().map(|h| &h.term).collect();
    todo.push(&g.claim);
    let mut seen = HashSet::new();
    let mut found = Vec::new();
    let mut budget = 12_000;
    while let Some(t) = todo.pop() {
        if budget == 0 || found.len() == 96 {
            break;
        }
        budget -= 1;
        let selected = match (kind, t) {
            (Kind::Call, Term::App(h, _)) if matches!(h.as_ref(), Term::SpecFn { .. }) => Some(t),
            (Kind::Condition, Term::Ite(c, ..) | Term::CIte(_, c, ..)) => Some(c.as_ref()),
            (Kind::Condition, Term::Infix(Op::Imp, c, _)) => Some(c.as_ref()),
            _ => None,
        };
        if let Some(v) = selected {
            if !matches!(v, Term::True | Term::False) && seen.insert(v) {
                found.push(v);
            }
        }
        todo.extend(cases::children(t).into_iter().rev());
    }
    found
}
// The matcher never enters a binder. Each new expression therefore occurs in
// the same scope as the observed expression from which it was obtained.
fn replace(t: &mut Term, old: &Term, new: &Term, depth: usize, fuel: &mut usize) -> R<()> {
    if depth > 128 {
        return Err(super::LIMIT.into());
    }
    *fuel = fuel.checked_sub(1).ok_or(super::LIMIT)?;
    if t == old {
        *t = new.clone();
        return Ok(());
    }
    let mut child = |p: &mut Term| replace(p, old, new, depth + 1, fuel);
    match t {
        Term::App(_, xs) | Term::ListLit(_, xs) => {
            for x in xs {
                child(x)?;
            }
        }
        Term::Infix(_, a, b) | Term::StructUpdate(a, _, b) => {
            child(a)?;
            child(b)?;
        }
        Term::Ite(c, a, b) | Term::CIte(_, c, a, b) => {
            child(c)?;
            child(a)?;
            child(b)?;
        }
        Term::Neg(x) | Term::Not(x) | Term::BNot(x) | Term::Proj(x, _) => child(x)?,
        Term::StructLit(_, fields) => {
            for (_, v) in fields {
                child(v)?;
            }
        }
        _ => {}
    }
    Ok(())
}
pub(super) fn apply(g: &Goal, kind: Kind, index: u16, defs: &DefinitionBodies) -> R<Vec<Goal>> {
    let t = *collect(g, kind)
        .get(index as usize)
        .ok_or("unobserved proof term")?;
    let alts = match kind {
        Kind::Call => {
            let outer = g.binders.iter().map(|b| b.bv.id).collect();
            vec![(
                defs.observed_body(t, &outer)
                    .ok_or("ineligible observed declaration")?,
                None,
            )]
        }
        Kind::Condition => vec![
            (Term::True, Some(t.clone())),
            (Term::False, Some(not(t.clone()))),
        ],
    };
    alts.into_iter()
        .map(|(term, h)| {
            let mut p = g.clone();
            let mut fuel = 65_536;
            replace(&mut p.claim, t, &term, 0, &mut fuel)?;
            for hyp in &mut p.hyps {
                replace(&mut hyp.term, t, &term, 0, &mut fuel)?;
            }
            if let Some(term) = h {
                p.hyps.push(Hyp {
                    origin: "truth value of observed condition".into(),
                    term,
                });
            }
            Ok(p)
        })
        .collect()
}
