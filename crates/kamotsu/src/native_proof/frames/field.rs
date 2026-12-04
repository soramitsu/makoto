//! A positive length-prefixed byte-field predicate survives a tag update
//! outside the field. Match every conjunct of the emitted wrapper.
use super::{app, bounded, R};
use crate::native_proof::Branches;
use ukehi::term::{infix, int, le, lt, seq_len, Op, Term};
use ukehi::{DefinitionBodies, Goal};
const NO: &str = "no preserved byte-field predicate";
fn pair(t: &Term, op: Op) -> Option<(&Term, &Term)> {
    let Term::Infix(o, a, b) = t else { return None };
    (*o == op).then_some((a, b))
}
fn components(t: &Term) -> Option<(&Term, &Term, &Term)> {
    let (a, b) = pair(t, Op::And)?;
    if let Some((p, q)) = pair(b, Op::And) {
        Some((a, p, q))
    } else {
        let (bounds, p) = pair(a, Op::And)?;
        Some((bounds, p, b))
    }
}
pub(super) fn preserve(g: &Goal, defs: &DefinitionBodies) -> Option<R<Branches>> {
    let Term::App(f, args) = &g.claim else {
        return None;
    };
    let [changed, at, end, mode, bytes] = args.as_slice() else {
        return None;
    };
    let [old, k, value] = app(changed, "Makoto.Seq.update")? else {
        return None;
    };
    if !matches!(old, Term::Var(_)) || !matches!(f.as_ref(), Term::SpecFn { .. }) {
        return None;
    }
    let orig = Term::App(
        f.clone(),
        vec![
            old.clone(),
            at.clone(),
            end.clone(),
            mode.clone(),
            bytes.clone(),
        ],
    );
    if !g.hyps.iter().any(|h| h.term == orig)
        && !crate::native_proof::congruence::establish(&Goal {
            claim: orig.clone(),
            ..g.clone()
        })
    {
        return None;
    }
    // If another argument is the same list, it is held constant in both
    // applications. Reject the alias here to keep occurrence checks exact.
    if args.iter().skip(1).any(|x| x == old) {
        return None;
    }
    let body = defs.unfold_head(&orig).ok()??;
    let (bounds, prefix, bytes_eq) = components(&body)?;
    let after = defs.unfold_head(&g.claim).ok()??;
    let (new_bounds, new_prefix, new_bytes) = components(&after)?;
    // Compare both independently regenerated actual applications. An alias
    // inside a caller's other arguments cannot hide a changed read.
    let simplify_lengths = |v: &Term| -> Option<Term> {
        if !bounded(v, &mut 256, 0) {
            return None;
        }
        let mut v = v.clone();
        super::lengths(&mut v, &mut 2048, 0).ok()?;
        Some(v)
    };
    if simplify_lengths(bounds)? != simplify_lengths(new_bounds)? {
        return None;
    }
    let middle = infix(Op::Sub, end.clone(), seq_len(bytes.clone()));
    let Term::App(p, vs) = prefix else {
        return None;
    };
    let Term::SpecFn { module, name } = p.as_ref() else {
        return None;
    };
    if vs
        != &[
            old.clone(),
            at.clone(),
            middle.clone(),
            mode.clone(),
            seq_len(bytes.clone()),
        ]
    {
        return None;
    }
    let Term::App(new_head, new_args) = new_prefix else {
        return None;
    };
    let mut expected = vs.clone();
    expected[0] = changed.clone();
    if new_head != p || new_args != &expected {
        return None;
    }
    let (new_src, new_rhs) = pair(new_bytes, Op::Eq)?;
    if new_rhs != bytes
        || app(new_src, "Makoto.Seq.subrange")? != [changed.clone(), middle.clone(), end.clone()]
    {
        return None;
    }
    let ranges = defs.encoded_prefix_ranges(module, name)?;
    let (a, b) = pair(bytes_eq, Op::Eq)?;
    if b != bytes || app(a, "Makoto.Seq.subrange")? != [old.clone(), middle.clone(), end.clone()] {
        return None;
    }
    let mut kept = vec![
        le(int(0), at.clone()),
        le(at.clone(), middle.clone()),
        le(middle.clone(), end.clone()),
        le(end.clone(), seq_len(old.clone())),
        infix(
            Op::Or,
            lt(k.clone(), at.clone()),
            le(end.clone(), k.clone()),
        ),
    ];
    for (lo, hi) in ranges {
        if !g
            .hyps
            .iter()
            .filter_map(|h| ukehi::element_range(&h.term))
            .any(|(s, l, h)| s == old && lo <= l && h <= hi)
        {
            return Some(Err(NO.into()));
        }
        kept.push(le(int(lo), value.clone()));
        kept.push(le(value.clone(), int(hi)));
    }
    // True original bounds are available without re-proving them from
    // weakened context. Its remaining conjuncts are used only as premises.
    let mut sub = g.clone();
    sub.hyps.push(ukehi::Hyp {
        term: bounds.clone(),
        origin: "positive byte-field domain".into(),
    });
    super::context::simplify(&mut sub).ok()?;
    Some((|| {
        let mut out = Vec::new();
        for t in kept {
            sub.claim = t;
            if crate::native_proof::congruence::ordered(&sub) {
                out.push(vec![vec![-1]]);
            } else {
                out.extend(super::accepted::scalar_rows(&sub, defs)?);
            }
        }
        Ok(out)
    })())
}
