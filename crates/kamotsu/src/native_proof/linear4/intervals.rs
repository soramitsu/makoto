//! Signed endpoint bounds and offsets relative to a watched cell.
//! Use only the conjunction active on this path. In particular, neither
//! a guard's opposite arm nor the claim may supply an operand bound.
use super::joined_reads::{assignment, splice_ok};
use super::{branch_reads, conjuncts, Prep, LIMIT, MAX_FACTS, R};
use ukehi::term::{and, int, le, Carrier, Op, Term};

type Range = (i128, i128);

fn literal(t: &Term) -> Option<i128> {
    let Term::Int(n) = t else { return None };
    n.try_into().ok()
}

// Bounds on t, or on t - base when a shared base is specified. Exactly
// one summand carries the base. Intersect direct bounds with the
// interval of an equal expression. Each success follows from a finite
// derivation even if the input equations contain cycles.
fn span(facts: &[&Term], t: &Term, base: Option<&Term>, fuel: &mut usize) -> Option<Range> {
    *fuel = fuel.checked_sub(1)?;
    if base == Some(t) {
        return Some((0, 0));
    }
    match t {
        Term::Int(_) if base.is_none() => Some((literal(t)?, literal(t)?)),
        Term::Infix(op @ (Op::Add | Op::Sub), x, y) => {
            let ((l, h), (a, b)) = if let Some(left) = span(facts, x, base, fuel) {
                (left, span(facts, y, None, fuel)?)
            } else if base.is_some() && *op == Op::Add {
                (span(facts, x, None, fuel)?, span(facts, y, base, fuel)?)
            } else {
                return None;
            };
            if *op == Op::Add {
                Some((l.checked_add(a)?, h.checked_add(b)?))
            } else {
                Some((l.checked_sub(b)?, h.checked_sub(a)?))
            }
        }
        // A quotient or remainder can itself feed another operation.
        // Derive its interval from the original equation, never from
        // facts supplied by the witness.
        Term::App(f, args) if base.is_none() => {
            let (Term::Const(op @ ("Int.tdiv" | "Int.tmod")), [x, y]) = (&**f, args.as_slice())
            else {
                return None;
            };
            truncate(
                span(facts, x, None, fuel)?,
                span(facts, y, None, fuel)?,
                *op == "Int.tmod",
            )
        }
        Term::Var(_) => {
            let mut low = None;
            let mut high = None;
            if base.is_none() {
                for f in facts {
                    if let Term::Infix(Op::Le, x, y) = f {
                        if **x == *t {
                            if let Some(n) = literal(y) {
                                high = Some(n.min(high.unwrap_or(n)));
                            }
                        }
                        if **y == *t {
                            if let Some(n) = literal(x) {
                                low = Some(n.max(low.unwrap_or(n)));
                            }
                        }
                    }
                }
            }
            let rhs = facts
                .iter()
                .filter_map(|h| assignment(h))
                .find(|(v, _)| *v == t);
            if let Some((a, b)) = rhs.and_then(|(_, rhs)| span(facts, rhs, base, fuel)) {
                low = Some(a.max(low.unwrap_or(a)));
                high = Some(b.min(high.unwrap_or(b)));
            }
            low.zip(high).filter(|(a, b)| a <= b)
        }
        _ => None,
    }
}

fn outside(facts: &[&Term], old: &Term, lo: &Term, hi: &Term, reply: &Term, j: &Term) -> bool {
    let (base, offset) = match j {
        Term::Infix(Op::Add, b, c) => {
            let Some(k) = literal(c) else { return false };
            (b.as_ref(), k)
        }
        Term::Var(_) => (j, 0),
        _ => return false,
    };
    splice_ok(facts, old, lo, hi, reply)
        && (span(facts, lo, Some(base), &mut 48).is_some_and(|(l, _)| offset < l)
            || span(facts, hi, Some(base), &mut 48).is_some_and(|(_, h)| h <= offset))
}

pub(super) fn offset_frames(p: &mut Prep) -> R<()> {
    let fact = branch_reads::frame_equation(p, outside)?;
    p.fact(fact, "loop frame read at bounded offset")
}

// With a divisor of one strict sign, the extrema of x / y on a
// rectangle occur at corners. Truncation toward zero is monotone.
// A truncating remainder has the dividend's sign and is smaller in
// magnitude than the divisor, and never larger than the dividend.
fn truncate((l, h): Range, (a, b): Range, rem: bool) -> Option<Range> {
    if a <= 0 && 0 <= b {
        return None;
    }
    if rem {
        let m = a.checked_abs()?.max(b.checked_abs()?) - 1;
        return Some((l.min(0).max(-m), h.max(0).min(m)));
    }
    let qs = [
        l.checked_div(a)?,
        l.checked_div(b)?,
        h.checked_div(a)?,
        h.checked_div(b)?,
    ];
    Some((*qs.iter().min()?, *qs.iter().max()?))
}

pub(super) fn signed_ranges(p: &mut Prep) -> R<()> {
    let facts = conjuncts(&p.goal);
    if facts.len() > MAX_FACTS * 3 {
        return Err(LIMIT.into());
    }
    let mut extra = Vec::new();
    for (name, rhs) in facts.iter().filter_map(|h| assignment(h)) {
        let Term::Var(id) = name else { continue };
        let Term::App(f, args) = rhs else { continue };
        if !matches!(&**f, Term::Const("Int.tdiv" | "Int.tmod"))
            || args.len() != 2
            || p.carriers.get(id) != Some(&Carrier::Int)
            || !p.closed(rhs)
        {
            continue;
        }
        if let Some((lo, hi)) = span(&facts, rhs, None, &mut 96) {
            extra.push(and(le(int(lo), name.clone()), le(name.clone(), int(hi))));
        }
    }
    if extra.is_empty() {
        return Err("no bounded truncating operation".into());
    }
    for fact in extra {
        p.fact(fact, "signed division or remainder bounds")?;
    }
    Ok(())
}

#[test]
fn signed_rectangles_enclose_truncation() {
    for l in -6..=6 {
        for h in l..=6 {
            for a in -5..=5 {
                for b in a..=5 {
                    for rem in [false, true] {
                        let r = truncate((l, h), (a, b), rem);
                        if a <= 0 && b >= 0 {
                            assert!(r.is_none());
                            continue;
                        }
                        let (lo, hi) = r.unwrap();
                        for x in l..=h {
                            for y in a..=b {
                                let z = if rem { x % y } else { x / y };
                                assert!((lo..=hi).contains(&z));
                            }
                        }
                    }
                }
            }
        }
    }
    assert_eq!(truncate((i128::MIN, 1), (-1, -1), false), None);
    assert_eq!(truncate((-7, -5), (2, 2), true), Some((-1, 0)));
}
