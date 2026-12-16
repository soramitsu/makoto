//! A1 §11.2. Reduce observations of explicit payload constructors in
//! the conclusion. A complete top-level hypothesis may name the constructor.
//! Guarded, quantified and partial equations cannot discharge an observation.
use super::{Prep, LIMIT, MAX_FACTS, R};
use std::collections::BTreeMap;
use ukehi::term::{Bid, Op, Term};

// Only outer equalities enter the table. A chain may end in a literal
// constructor or record. Cyclic and long chains are left uninterpreted.
fn resolve<'a>(p: &'a Prep, equations: &BTreeMap<Bid, usize>, mut t: &'a Term) -> Option<&'a Term> {
    for _ in 0..16 {
        let Term::Var(id) = t else { return Some(t) };
        let Term::Infix(Op::Eq, _, value) = &p.goal.hyps[*equations.get(id)?].term else {
            return None;
        };
        t = value;
    }
    None
}

// Inactive projectors are total but their values are irrelevant only under
// their actual guard. Fold the guard before asking the scalar checker to
// reason about the remaining claim.
fn fold(t: &Term) -> Option<Term> {
    use Term::{False, True};
    Some(match t {
        Term::Infix(Op::Eq, a, b) => match (a.as_ref(), b.as_ref()) {
            (Term::Int(i), Term::Int(j)) => if i == j { True } else { False },
            _ => return None,
        },
        Term::Infix(Op::Imp, a, b) => match (a.as_ref(), b.as_ref()) {
            (False, _) | (_, True) => True,
            (True, v) => v.clone(),
            _ => return None,
        },
        Term::Infix(Op::And, a, b) => match (a.as_ref(), b.as_ref()) {
            (False, _) | (_, False) => False,
            (True, v) | (v, True) => v.clone(),
            _ => return None,
        },
        Term::Not(a) if **a == True => False,
        Term::Not(a) if **a == False => True,
        _ => return None,
    })
}

pub(super) fn prepare(p: &mut Prep) -> R<()> {
    if p.goal.hyps.len() > MAX_FACTS {
        return Err(LIMIT.into());
    }
    let mut equations = BTreeMap::new();
    for (i, h) in p.goal.hyps.iter().enumerate() {
        if let Term::Infix(Op::Eq, lhs, rhs) = &h.term {
            if let Term::Var(id) = lhs.as_ref() {
                if p.carriers.contains_key(id) && p.closed(rhs) {
                    equations.insert(*id, i);
                }
            }
        }
    }
    let mut reductions = 0;
    let mut reduce = |v| {
        reductions += 1;
        if reductions > MAX_FACTS {
            return Err(LIMIT.into());
        }
        Ok(Some(v))
    };
    let claim = std::mem::replace(&mut p.goal.claim, Term::True);
    p.goal.claim = p.map(claim, &mut |p, t| {
        let declarations = p.definitions.datatypes();
        if let Some(v) = super::closed_vector::normalize(t) {
            return reduce(v);
        }
        if let Term::App(f, args) = t {
            if let (Term::Const(helper), [arg]) = (f.as_ref(), args.as_slice()) {
                if let Some(value) = resolve(p, &equations, arg) {
                    if let Some(reduced) = declarations.constructor_observation(helper, value) {
                        return reduce(reduced);
                    }
                }
            }
        }
        if let Term::Proj(base, field) = t {
            if let Some(Term::StructLit(ty, fields)) = resolve(p, &equations, base) {
                if let Some(declared) = declarations.fields(ty) {
                    if declared.iter().map(|f| &f.0).eq(fields.iter().map(|f| &f.0)) {
                        if let Some((_, v)) = fields.iter().find(|(f, _)| f == field) {
                            return reduce(v.clone());
                        }
                    }
                }
            }
        }
        Ok(fold(t))
    })?;
    if reductions == 0 {
        return Err("no closed constructor observation".into());
    }
    Ok(())
}

/// For a positive equality with a fully applied constructor, it suffices
/// to prove the matching tag and *every* active field. The untrusted
/// certificate cannot choose the constructor, the projectors or their order.
/// Keep this separate from folding observations of concrete constructors.
pub(super) fn equality(p: &mut Prep) -> R<()> {
    use ukehi::term::{and, app1, eq, int};
    let Term::Infix(Op::Eq, a, b) = &p.goal.claim else {
        return Err("expected a constructor equality".into());
    };
    let (id, value) = match (a.as_ref(), b.as_ref()) {
        (Term::Var(id), value) | (value, Term::Var(id)) => (id, value),
        _ => return Err("expected an enum variable".into()),
    };
    let carrier = p.carriers.get(id).ok_or("unknown enum variable")?;
    let decl = p.definitions.datatypes();
    let tag = decl.enum_tag(carrier).ok_or("expected a payload enum")?;
    let index = decl.constructor_tag(carrier, value).ok_or("wrong constructor or arity")?;
    let fields = decl.constructor_fields(carrier, value).ok_or("unknown constructor fields")?;
    if fields.len() > MAX_FACTS || !p.closed(value) {
        return Err(LIMIT.into());
    }
    let mut claim = eq(app1(tag, Term::Var(*id)), int(index));
    for field in fields {
        let arg = decl.constructor_observation(field, value).ok_or("inactive constructor field")?;
        claim = and(claim, eq(app1(field, Term::Var(*id)), arg));
    }
    p.goal.claim = claim;
    p.changed = true;
    Ok(())
}
