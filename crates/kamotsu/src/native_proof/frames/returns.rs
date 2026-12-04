//! Eliminate a return match using an established option constructor.
use super::{app, R};
use ukehi::term::{Carrier, Op, Term};
use ukehi::{DefinitionBodies, Goal, Hyp};

// A completed None return can expose a negated specification predicate.
// Its full definition becomes a counterexample assumption. Every conjunct
// of that assumption must hold in a counterexample.
pub(super) fn negative_return(goal: &mut Goal, defs: &DefinitionBodies) -> R<Option<Term>> {
    if let Term::Match(subject, arms) = &mut goal.claim {
        let known = match subject.as_ref() {
            Term::NoneLit(_) => true,
            Term::Var(id) => goal.hyps.iter().any(|h| {
                let Term::Infix(Op::Eq, left, right) = &h.term else {
                    return false;
                };
                let (i, c) = match (left.as_ref(), right.as_ref()) {
                    (Term::Var(i), Term::NoneLit(c)) | (Term::NoneLit(c), Term::Var(i)) => (i, c),
                    _ => return false,
                };
                i == id
                    && goal.binders.iter().any(|v| {
                        v.bv.id == *i
                            && matches!(&v.carrier,Carrier::Option(payload) if payload.as_ref()==c)
                    })
            }),
            _ => false,
        };
        if known {
            if let Some((_, body)) = arms
                .iter_mut()
                .find(|(p, _)| matches!(p, ukehi::term::Pat::None | ukehi::term::Pat::Wild))
            {
                goal.claim = std::mem::replace(body, Term::True);
            }
        }
    }
    if let Term::Not(p) = &goal.claim {
        if let Some(body) = defs.unfold_head(p)? {
            goal.hyps.push(Hyp {
                term: body.clone(),
                origin: "negated predicate counterexample".into(),
            });
            goal.claim = Term::False;
            return Ok(Some(body));
        }
    }
    Ok(None)
}

// Introduce the actual Some payload through an ordinary typed universal
// and equality guard. The existing right-introduction pass checks its scope.
pub(super) fn selected_some(g: &Goal) -> Option<Goal> {
    let Term::Match(subject, arms) = &g.claim else {
        return None;
    };
    let Term::Var(id) = subject.as_ref() else {
        return None;
    };
    let Carrier::Option(elem) = &g.binders.iter().find(|v| v.bv.id == *id)?.carrier else {
        return None;
    };
    let payload = g.hyps.iter().find_map(|h| {
        let Term::Infix(Op::Eq, a, b) = &h.term else {
            return None;
        };
        for (s, v) in [(a, b), (b, a)] {
            if s.as_ref() == subject.as_ref() {
                if let Some([v]) = app(v, "some") {
                    return Some(v);
                }
            }
        }
        None
    })?;
    for (pat, body) in arms {
        let claim = match pat {
            ukehi::term::Pat::None => continue,
            ukehi::term::Pat::Wild | ukehi::term::Pat::Some(None) => body.clone(),
            ukehi::term::Pat::Some(Some(b)) => Term::Forall(
                b.clone(),
                (**elem).clone(),
                Box::new(ukehi::term::imp(
                    ukehi::term::eq(b.var(), payload.clone()),
                    body.clone(),
                )),
            ),
            _ => return None,
        };
        let mut out = g.clone();
        out.claim = claim;
        return Some(out);
    }
    None
}
