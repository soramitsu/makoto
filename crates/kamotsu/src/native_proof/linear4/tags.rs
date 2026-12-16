//! [0.2] Tags (A3 §5). `tag_<E> e` is defined by a `match` returning the constructor index
//! (A1 §11.2), so its value lies in `0 ≤ tag < variants`. Each distinct closed tag term
//! becomes one fresh integer binder with that range. Projector terms
//! (`field_<E>_<k>_<i> e`) stay opaque: version 3 abstracts them as observed atoms, related
//! to a variant only by the goal's own premises.
use super::{Prep, R};
use ukehi::term::{and, int, le, lt, Carrier, Term};

pub(super) fn prepare(p: &mut Prep) -> R<()> {
    let mut named: Vec<(Term, Term, usize)> = Vec::new();
    p.rewrite(&mut |p, t| {
        let Term::App(head, args) = t else {
            return Ok(None);
        };
        let (Term::Const(helper), [_]) = (head.as_ref(), args.as_slice()) else {
            return Ok(None);
        };
        let Some(variants) = p.definitions.datatypes().tag_variants(helper) else {
            return Ok(None);
        };
        if let Some((_, v, _)) = named.iter().find(|(s, _, _)| s == t) {
            return Ok(Some(v.clone()));
        }
        if !p.closed(t) {
            return Ok(None);
        }
        let v = p.fresh("l4_tag", Carrier::Int, "enum tag")?;
        named.push((t.clone(), v.clone(), variants));
        Ok(Some(v))
    })?;
    for (_, v, variants) in named {
        p.fact(and(le(int(0), v.clone()), lt(v, int(variants))), "tag range")?;
    }
    Ok(())
}
