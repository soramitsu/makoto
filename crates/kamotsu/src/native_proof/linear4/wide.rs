//! [0.2] 128-bit constants (A3 §5). The host matrices hold `i128` cells, which cannot hold
//! the `u128` bounds of `wf` (`2^128 - 1`), and the kernel's cells hold at most `2^128 - 1`
//! in magnitude, which the negated bound (`2^128`) exceeds. Every integer literal `n` with
//! `|n| > 2^126` is re-expressed as `q·K + r` with `0 ≤ r < K`, over one fresh binder `K`
//! and the premises `2^120 ≤ K` and `K ≤ 2^120`. Assigning `K := 2^120` preserves every value, so the
//! rewrite is an equivalence. The coefficients stay small (`|q| ≤ 2^9` for 129-bit
//! literals) and the kernel and its cell encoding are unchanged. A literal past 129 bits
//! is left in place and fails closed in the lowering.
use super::{Prep, R};
use num_bigint::BigInt;
use ukehi::term::{infix, le, Carrier, Op, Term};

const UNIT_BITS: usize = 120;
const WIDE_BITS: usize = 126;
const MAX_QUOTIENT_BITS: usize = 9;

pub(super) fn prepare(p: &mut Prep) -> R<()> {
    let unit = BigInt::from(1) << UNIT_BITS;
    let wide = BigInt::from(1) << WIDE_BITS;
    let quotient = BigInt::from(1) << MAX_QUOTIENT_BITS;
    let mut k: Option<Term> = None;
    p.rewrite(&mut |p, t| {
        let Term::Int(n) = t else {
            return Ok(None);
        };
        if *n <= wide && *n >= -wide.clone() {
            return Ok(None);
        }
        let mut q = n / &unit;
        let mut r = n - &q * &unit;
        if r < BigInt::from(0) {
            q -= 1;
            r += &unit;
        }
        if q > quotient || q < -quotient.clone() {
            return Ok(None);
        }
        let k = match &k {
            Some(k) => k.clone(),
            None => {
                let v = p.fresh("l4_k", Carrier::Int, "2^120")?;
                k = Some(v.clone());
                v
            }
        };
        Ok(Some(infix(Op::Add, infix(Op::Mul, Term::Int(q), k), Term::Int(r))))
    })?;
    if let Some(k) = k {
        // Two inequalities, not an equation: context simplification would substitute an
        // equation's literal back into every `q·K` and fold it past the `i128` range.
        p.fact(le(Term::Int(unit.clone()), k.clone()), "the constant 2^120")?;
        p.fact(le(k, Term::Int(unit)), "the constant 2^120")?;
    }
    Ok(())
}
