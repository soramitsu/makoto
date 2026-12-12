//! A3 §5. Under *unconditional* hypotheses that partition the entire old
//! list, taking a half of the final list recovers exactly that call output.
//! Keep all hypotheses intact. Only the conclusion is normalized.
//! See audit/NativeProof/ContiguousSplice.lean for the list equalities.
use super::{applied, conjuncts, Prep, LIMIT, MAX_FACTS, R};
use ukehi::term::{app, infix, int, le, seq_len, Op, Term};

const SPLICE: &str = "Makoto.V2.list_splice";
const SLICE: &str = "Makoto.V2.list_slice";

struct Split<'a> {
    old: &'a Term,
    new: &'a Term,
    lo: &'a Term,
    end_left: &'a Term,
    start_right: &'a Term,
    hi: &'a Term,
    left: &'a Term,
    right: &'a Term,
}

struct Facts<'a>(Vec<&'a Term>);

impl Facts<'_> {
    // No recursive descent into implications, disjunctions or quantifiers.
    fn same(&self, a: &Term, b: &Term) -> bool {
        a == b
            || self.0.iter().any(|f| match f {
                Term::Infix(Op::Eq, x, y) => {
                    (x.as_ref() == a && y.as_ref() == b) || (x.as_ref() == b && y.as_ref() == a)
                }
                _ => false,
            })
    }

    // Two independently named endpoints may both be equal to the written cut.
    fn linked(&self, a: &Term, b: &Term) -> bool {
        self.same(a, b)
            || self.0.iter().any(|f| match f {
                Term::Infix(Op::Eq, x, y) => {
                    (x.as_ref() == a && self.same(y, b)) || (y.as_ref() == a && self.same(x, b))
                }
                _ => false,
            })
    }

    fn split<'a>(&self, p: &Prep, fact: &'a Term) -> Option<Split<'a>> {
        let Term::Infix(Op::Eq, new, body) = fact else {
            return None;
        };
        let [inner, c, d, right] = applied(body, SPLICE)? else {
            return None;
        };
        let [old, a, b, left] = applied(inner, SPLICE)? else {
            return None;
        };
        let width = |x: &Term, i: &Term, j: &Term| {
            self.same(&seq_len(x.clone()), &infix(Op::Sub, j.clone(), i.clone()))
        };
        if !p.closed(fact)
            || !self.same(a, &int(0))
            || !self.linked(b, c)
            || !self.linked(d, &seq_len(old.clone()))
            || !self.0.contains(&&le(a.clone(), b.clone()))
            || !self.0.contains(&&le(c.clone(), d.clone()))
            || !width(left, a, b)
            || !width(right, c, d)
        {
            return None;
        }
        Some(Split {
            old,
            new,
            lo: a,
            end_left: b,
            start_right: c,
            hi: d,
            left,
            right,
        })
    }

    fn half(&self, split: &Split, s: &Term, i: &Term, j: &Term) -> Option<Term> {
        let (lo, hi, out) = if i == &int(0) && self.same(j, split.end_left) {
            (split.lo, split.end_left, split.left)
        } else if self.same(i, split.start_right) && j == &seq_len(s.clone()) {
            (split.start_right, split.hi, split.right)
        } else {
            return None;
        };
        if self.same(s, split.new) {
            Some(out.clone())
        } else if self.same(s, split.old) {
            Some(app(
                Term::Const(SLICE),
                vec![split.old.clone(), lo.clone(), hi.clone()],
            ))
        } else {
            None
        }
    }
}

pub(super) fn normalize(p: &mut Prep) -> R<()> {
    let facts = conjuncts(&p.goal);
    if facts.len() > MAX_FACTS {
        return Err(LIMIT.into());
    }
    if !facts.iter().any(|f| {
        matches!(f, Term::Infix(Op::Eq, _, body)
        if matches!(applied(body, SPLICE), Some([inner, ..]) if applied(inner, SPLICE).is_some()))
    }) {
        return Err("no nested write-back".into());
    }
    // Borrow all guards from an immutable snapshot. A rewritten observation
    // cannot itself authorize a second rewrite.
    let original = p.goal.clone();
    let facts = Facts(conjuncts(&original));
    let splits: Vec<_> = facts.0.iter().filter_map(|f| facts.split(p, f)).collect();
    if splits.is_empty() {
        return Err("no established contiguous write-back".into());
    }
    let claim = std::mem::replace(&mut p.goal.claim, Term::True);
    p.goal.claim = p.map(claim, &mut |p, t| {
        let Some([s, i, j]) = applied(t, "Makoto.Seq.subrange") else {
            return Ok(None);
        };
        if !p.closed(t) {
            return Ok(None);
        }
        Ok(splits.iter().find_map(|split| facts.half(split, s, i, j)))
    })?;
    if p.goal.claim == original.claim {
        return Err("no closed half observed in the claim".into());
    }
    Ok(())
}
