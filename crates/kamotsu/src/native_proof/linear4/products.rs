//! [0.2] Products (A3 §5). Each closed product `x · y` of two outer integer binders with
//! constant bounds `x_L ≤ x ≤ x_U` and `y_L ≤ y ≤ y_U` becomes one fresh binder `p`, shared
//! by its occurrences, with
//!
//! - the four McCormick inequalities, each the product of two non-negative factors such as
//!   `(x − x_L)(y − y_L) ≥ 0`, and
//! - the interval bounds `min ≤ p ≤ max` over the four corner products, which follow from
//!   them and the bounds. The evidence format caps each combination weight at `2^63 − 1`,
//!   while deriving the corner bound of a `u64 × u64` product from the McCormick
//!   inequalities alone needs a weight near `2^64`, so the corner bounds are stated.
//!
//! A bound is a top-level premise conjunct `c ≤ x`, `x ≤ c`, `c < x` or `x < c` with a
//! literal `c`, for `x` or for a binder equal to `x` by a top-level premise `x = y` between
//! binders (a cast `t = x` and the operand's own `wf` range). Every bound holds in every
//! counterexample, so every added fact does. The rule fires only when every bound and corner
//! product is below `2^129` in magnitude; otherwise the product is left in place and the
//! goal may stay open.
use super::{conjuncts, Prep, R};
use num_bigint::BigInt;
use std::collections::BTreeMap;
use ukehi::term::{and, infix, le, Bid, Carrier, Op, Term};

const MAX_BITS: usize = 129;

pub(super) fn prepare(p: &mut Prep) -> R<()> {
    let bounds = Bounds::collect(p);
    let limit = BigInt::from(1) << MAX_BITS;
    let small = |n: &BigInt| *n < limit && *n > -limit.clone();
    let mut named: Vec<((Bid, Bid), Term, [BigInt; 4])> = Vec::new();
    p.rewrite(&mut |p, t| {
        let Term::Infix(Op::Mul, a, b) = t else {
            return Ok(None);
        };
        // A call summary can contain a literal product, e.g. u64::MAX squared.
        // Compute it over mathematical integers before wide::prepare splits it into
        // small coefficients. Do not expand the bit budget for nested products.
        if let (Term::Int(x), Term::Int(y)) = (a.as_ref(), b.as_ref()) {
            if small(x) && small(y) {
                let product = x * y;
                if small(&product) {
                    return Ok(Some(Term::Int(product)));
                }
            }
            return Ok(None);
        }
        let (Term::Var(x), Term::Var(y)) = (a.as_ref(), b.as_ref()) else {
            return Ok(None);
        };
        if p.carriers.get(x) != Some(&Carrier::Int) || p.carriers.get(y) != Some(&Carrier::Int) {
            return Ok(None);
        }
        if let Some((_, v, _)) = named.iter().find(|((u, w), _, _)| (u, w) == (x, y) || (u, w) == (y, x)) {
            return Ok(Some(v.clone()));
        }
        let (Some((xl, xu)), Some((yl, yu))) = (bounds.of(*x), bounds.of(*y)) else {
            return Ok(None);
        };
        let corners = [&xl * &yl, &xl * &yu, &xu * &yl, &xu * &yu];
        if ![&xl, &xu, &yl, &yu].into_iter().chain(corners.iter()).all(small) {
            return Ok(None);
        }
        let v = p.fresh("l4_mul", Carrier::Int, "product")?;
        named.push(((*x, *y), v.clone(), [xl, xu, yl, yu]));
        Ok(Some(v))
    })?;
    for ((x, y), v, [xl, xu, yl, yu]) in named {
        let (x, y) = (Term::Var(x), Term::Var(y));
        // a·y + b·x − c
        let plane = |a: &BigInt, b: &BigInt| {
            infix(
                Op::Sub,
                infix(
                    Op::Add,
                    infix(Op::Mul, Term::Int(a.clone()), y.clone()),
                    infix(Op::Mul, Term::Int(b.clone()), x.clone()),
                ),
                Term::Int(a * b),
            )
        };
        p.fact(le(plane(&xl, &yl), v.clone()), "McCormick (x − x_L)(y − y_L) ≥ 0")?;
        p.fact(le(plane(&xu, &yu), v.clone()), "McCormick (x_U − x)(y_U − y) ≥ 0")?;
        p.fact(le(v.clone(), plane(&xu, &yl)), "McCormick (x_U − x)(y − y_L) ≥ 0")?;
        p.fact(le(v.clone(), plane(&xl, &yu)), "McCormick (x − x_L)(y_U − y) ≥ 0")?;
        let corners = [&xl * &yl, &xl * &yu, &xu * &yl, &xu * &yu];
        let low = corners.iter().min().unwrap().clone();
        let high = corners.iter().max().unwrap().clone();
        p.fact(and(le(Term::Int(low), v.clone()), le(v, Term::Int(high))), "product corner bounds")?;
    }
    Ok(())
}

/// The tightest literal bounds of each outer binder, joined over binder equalities.
struct Bounds {
    class: BTreeMap<Bid, Bid>,
    low: BTreeMap<Bid, BigInt>,
    high: BTreeMap<Bid, BigInt>,
}

impl Bounds {
    fn collect(p: &Prep) -> Self {
        let mut out = Self { class: BTreeMap::new(), low: BTreeMap::new(), high: BTreeMap::new() };
        let facts = conjuncts(&p.goal);
        for c in &facts {
            if let Term::Infix(Op::Eq, a, b) = c {
                if let (Term::Var(a), Term::Var(b)) = (a.as_ref(), b.as_ref()) {
                    if p.carriers.get(a) == Some(&Carrier::Int) && p.carriers.get(b) == Some(&Carrier::Int) {
                        let (ra, rb) = (out.root(*a), out.root(*b));
                        if ra != rb {
                            out.class.insert(ra.max(rb), ra.min(rb));
                        }
                    }
                }
            }
        }
        let one = BigInt::from(1);
        for c in &facts {
            let Term::Infix(op @ (Op::Le | Op::Lt), a, b) = c else { continue };
            let strict = if *op == Op::Lt { one.clone() } else { BigInt::from(0) };
            match (a.as_ref(), b.as_ref()) {
                (Term::Int(n), Term::Var(x)) if p.carriers.get(x) == Some(&Carrier::Int) => {
                    let r = out.root(*x);
                    let n = n + &strict;
                    let e = out.low.entry(r).or_insert_with(|| n.clone());
                    if n > *e {
                        *e = n;
                    }
                }
                (Term::Var(x), Term::Int(n)) if p.carriers.get(x) == Some(&Carrier::Int) => {
                    let r = out.root(*x);
                    let n = n - &strict;
                    let e = out.high.entry(r).or_insert_with(|| n.clone());
                    if n < *e {
                        *e = n;
                    }
                }
                _ => {}
            }
        }
        out
    }

    fn root(&self, mut x: Bid) -> Bid {
        while let Some(&up) = self.class.get(&x) {
            x = up;
        }
        x
    }

    fn of(&self, x: Bid) -> Option<(BigInt, BigInt)> {
        let r = self.root(x);
        Some((self.low.get(&r)?.clone(), self.high.get(&r)?.clone()))
    }
}
