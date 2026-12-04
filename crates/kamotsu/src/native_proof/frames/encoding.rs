//! Preserve a true variable- or fixed-width encoding across a disjoint write.
//! Match the entire quantified read-agreement premise, including its list bounds.
pub(super) mod chain;
use super::app;
use std::collections::BTreeSet;
use ukehi::term::{
    and, conj, eq, imp, infix, int, le, lt, seq_get, seq_len, Bid, Bv, Carrier, Op, Term,
};
use ukehi::{DefinitionBodies, Goal, Hyp};

fn bin(t: &Term, op: Op) -> Option<(&Term, &Term)> {
    match t {
        Term::Infix(o, a, b) if *o == op => Some((a, b)),
        _ => None,
    }
}
struct Agreement<'a> {
    before: &'a Term,
    after: &'a Term,
    start: &'a Term,
    end: &'a Term,
}
fn agreement(t: &Term) -> Option<Agreement<'_>> {
    let Term::Forall(i, Carrier::Int, body) = t else {
        return None;
    };
    let (domain, body) = bin(body, Op::Imp)?;
    let (lo, hi) = bin(domain, Op::And)?;
    let (zero, j) = bin(lo, Op::Le)?;
    let (k, n) = bin(hi, Op::Lt)?;
    if *zero != int(0) || *j != i.var() || j != k {
        return None;
    }
    let [source] = app(n, "Makoto.Seq.len")? else {
        return None;
    };
    let (outside, pair) = bin(body, Op::Imp)?;
    let (left, right) = bin(outside, Op::Or)?;
    let (l, start) = bin(left, Op::Lt)?;
    let (r, end) = bin(right, Op::Ge)?;
    if l != j || r != j {
        return None;
    }
    let (a, b) = bin(pair, Op::Eq)?;
    let [sa, ia] = app(a, "Makoto.Seq.get")? else {
        return None;
    };
    let [sb, ib] = app(b, "Makoto.Seq.get")? else {
        return None;
    };
    if ia != j || ib != j {
        return None;
    }
    let after = if sa == source {
        sb
    } else if sb == source {
        sa
    } else {
        return None;
    };
    Some(Agreement {
        before: source,
        after,
        start,
        end,
    })
}
fn conjuncts<'a>(t: &'a Term, out: &mut Vec<&'a Term>) {
    if out.len() >= 64 {
        return;
    }
    if let Term::Infix(Op::And, a, b) = t {
        conjuncts(a, out);
        conjuncts(b, out);
    } else {
        out.push(t);
    }
}
fn within(s: &Term, lo: i128, hi: i128) -> Term {
    let i = Bv::new("element");
    let read = seq_get(s.clone(), i.var());
    Term::Forall(
        i.clone(),
        Carrier::Int,
        Box::new(imp(
            le(int(0), i.var()),
            imp(
                lt(i.var(), seq_len(s.clone())),
                and(le(int(lo), read.clone()), le(read, int(hi))),
            ),
        )),
    )
}
fn guard(
    old: &[Term],
    new: &[Term],
    fact: &Agreement<'_>,
    outer: &BTreeSet<Bid>,
    ranges: &BTreeSet<(i128, i128)>,
    known: &[(&Term, i128, i128)],
) -> Option<Term> {
    let [s, at, end, _, value] = old else {
        return None;
    };
    let [r, ..] = new else {
        return None;
    };
    if !((s == fact.before && r == fact.after) || (r == fact.before && s == fact.after)) {
        return None;
    }
    // The frame's endpoints are outside the locally bound index.
    if ![fact.start, fact.end, fact.before, fact.after]
        .iter()
        .all(|t| crate::native_proof::cases::closed_outer(t, outer, None, &mut 96))
    {
        return None;
    }
    let mut conds = vec![
        le(int(0), at.clone()),
        le(at.clone(), end.clone()),
        le(end.clone(), seq_len(s.clone())),
        le(int(0), value.clone()),
        eq(seq_len(s.clone()), seq_len(r.clone())),
        infix(
            Op::Or,
            le(end.clone(), fact.start.clone()),
            le(fact.end.clone(), at.clone()),
        ),
    ];
    for (x, y) in old.iter().zip(new).skip(1) {
        if x != y {
            conds.push(eq(x.clone(), y.clone()));
        }
    }
    for list in [s, r] {
        for &(lo, hi) in ranges {
            if !known
                .iter()
                .any(|(t, a, b)| *t == list && lo <= *a && *b <= hi)
            {
                conds.push(within(list, lo, hi));
            }
        }
    }
    Some(conj(conds))
}
// If these sufficient guards hold, the original positive call and the
// agreement entail exactly the current claim. No certificate supplies terms.
pub(super) fn sufficient(g: &Goal, claim: &Term, defs: &DefinitionBodies) -> Option<Term> {
    let Term::App(head, new) = claim else {
        return None;
    };
    let Term::SpecFn { module, name } = head.as_ref() else {
        return None;
    };
    if new.len() != 5 || g.hyps.len() > 1024 {
        return None;
    }
    let ranges = defs.encoded_prefix_ranges(module, name)?;
    let outer = g.binders.iter().map(|b| b.bv.id).collect();
    if !crate::native_proof::cases::closed_outer(claim, &outer, None, &mut 192) {
        return None;
    }
    let mut facts = Vec::new();
    for Hyp { term, .. } in &g.hyps {
        if facts.len() >= 2048 {
            return None;
        }
        let mut local = Vec::new();
        conjuncts(term, &mut local);
        facts.extend(local);
    }
    let known: Vec<_> = facts
        .iter()
        .filter_map(|p| ukehi::element_range(p))
        .filter(|(s, _, _)| crate::native_proof::cases::closed_outer(s, &outer, None, &mut 96))
        .collect();
    let old: Vec<_> = facts
        .iter()
        .filter_map(|t| match t {
            Term::App(f, xs)
                if *f == *head
                    && xs.len() == new.len()
                    && xs[0] != new[0]
                    && crate::native_proof::cases::closed_outer(t, &outer, None, &mut 192) =>
            {
                Some(xs.as_slice())
            }
            _ => None,
        })
        .take(12)
        .collect();
    if old.is_empty() {
        return None;
    }
    let mut extras = Vec::new();
    for t in &facts {
        if let Term::App(f, args) = t {
            if !matches!(f.as_ref(), Term::SpecFn { .. })
                || args.len() != 4
                || !old.iter().any(|xs| args.contains(&xs[0]))
                || !args.contains(&new[0])
            {
                continue;
            }
            if let Some(body) = defs.unfold_head(t).ok()? {
                extras.push(body);
            }
            if extras.len() >= 12 {
                break;
            }
        }
    }
    for t in &extras {
        let mut local = Vec::new();
        conjuncts(t, &mut local);
        facts.extend(local);
    }
    for t in facts {
        if let Some(a) = agreement(t) {
            for xs in &old {
                if let Some(c) = guard(xs, new, &a, &outer, &ranges, &known) {
                    return Some(c);
                }
            }
        }
    }
    None
}

#[cfg(test)]
mod tests;
