//! Projection of guarded vector and enum equalities under A1 §11.
//!
//! Only a hypothesis of shape `a = b` or `G → a = b` can be weakened here.
//! Equality implies equality of lengths or tags. For a sequence push its
//! length is one more than the old length. The exact guard remains in place,
//! even when the value at a join is named by several intermediate binders.
//! Neither the conclusion nor a guard is eligible for these projections.
//! Every counterexample therefore still satisfies all prepared hypotheses.
use super::{Prep, LIMIT, MAX_FACTS, R};
use ukehi::term::{app1, eq, infix, int, seq_len, Carrier, Op, Term};

fn vector<'a>(p: &'a Prep, t: &Term) -> Option<&'a Carrier> {
    let Term::Var(id) = t else { return None };
    p.carriers
        .get(id)
        .filter(|ty| matches!(ty, Carrier::Vector(_)))
}

fn elements<'a>(p: &'a Prep, t: &Term) -> Option<&'a Carrier> {
    let Term::Proj(v, field) = t else { return None };
    if field != "elems" {
        return None;
    }
    vector(p, v)
}

fn length(v: &Term) -> Term {
    seq_len(Term::Proj(Box::new(v.clone()), "elems".into()))
}

fn projection(p: &Prep, a: &Term, b: &Term) -> Option<(Term, bool)> {
    if let Some(ty) = elements(p, a) {
        let Term::App(head, args) = b else {
            return None;
        };
        let (Term::Const("Makoto.Seq.push"), [old, _]) = (head.as_ref(), args.as_slice()) else {
            return None;
        };
        if elements(p, old)? != ty {
            return None;
        }
        let len = infix(Op::Add, seq_len(old.clone()), int(1));
        return Some((eq(seq_len(a.clone()), len), true));
    }
    if let Some(ty) = vector(p, a) {
        return (vector(p, b)? == ty).then(|| (eq(length(a), length(b)), false));
    }
    let Term::Var(id) = a else { return None };
    let ty = p.carriers.get(id)?;
    let defs = p.definitions.datatypes();
    let helper = defs.enum_tag(ty)?;
    let tag = match b {
        Term::Var(other) if p.carriers.get(other)? == ty => app1(helper, b.clone()),
        _ => int(defs.constructor_tag(ty, b)?),
    };
    Some((eq(app1(helper, a.clone()), tag), false))
}

pub(super) fn normalize(p: &mut Prep) -> R<()> {
    let mut guarded_push = false;
    let mut hyps = std::mem::take(&mut p.goal.hyps);
    if hyps.len() > MAX_FACTS {
        return Err(LIMIT.into());
    }
    for h in &mut hyps {
        let (rhs, guarded) = match &mut h.term {
            Term::Infix(Op::Imp, _, body) => (body.as_mut(), true),
            t => (t, false),
        };
        let Term::Infix(Op::Eq, a, b) = rhs else {
            continue;
        };
        if let Some((term, push)) = projection(p, a, b) {
            *rhs = term;
            guarded_push |= guarded && push;
        }
    }
    if !guarded_push {
        return Err("no guarded vector push".into());
    }
    p.goal.hyps = hyps;
    p.changed = true;
    Ok(())
}
