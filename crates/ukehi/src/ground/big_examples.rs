//! Exact scalar subterms of closed 0.2 BigInt and BigUint examples. The
//! ordinary computed selector still checks the surrounding propositions.
use crate::term::{Op, Term};
use crate::{Class, Goal};
use makoto_base::Diagnostic;
use makoto_core::Program;
use num_traits::{Euclid, Zero};
use std::collections::HashSet;

#[derive(Clone, Debug, Default)]
pub(crate) struct BigExamples(HashSet<Term>);

impl BigExamples {
    // The carrier alone cannot distinguish an arbitrary-precision value from a
    // machine integer. Select the original claims by their typed source examples.
    pub(crate) fn from_program(p: &Program) -> Result<Self, Diagnostic> {
        let mut claims = HashSet::new();
        for x in &p.examples {
            if x.args.iter().any(|a| a.before.ty.is_big())
                || x.outcome.as_ref().is_some_and(|o| o.ty.is_big())
            {
                for d in crate::enumerate::example(p, x)? {
                    if d.class == Class::Example
                        && d.goal.hyps.is_empty()
                        && d.goal.binders.is_empty()
                    {
                        claims.insert(d.goal.claim);
                    }
                }
            }
        }
        Ok(Self(claims))
    }

    pub(crate) fn fold(&self, g: &mut Goal) {
        if self.0.is_empty()
            || !g.binders.is_empty()
            || !g.hyps.is_empty()
            || !self.0.contains(&g.claim)
        {
            return;
        }
        let mut claim = g.claim.clone();
        if fold(&mut claim, 0, &mut 4096).is_some() {
            g.claim = claim;
        }
    }
}

const MAX_BITS: u64 = 65_536;

fn fold(t: &mut Term, depth: usize, fuel: &mut usize) -> Option<()> {
    if depth >= 128 {
        return None;
    }
    *fuel = fuel.checked_sub(1)?;
    let prop = |b| if b { Term::True } else { Term::False };
    match t {
        Term::Int(_) | Term::True | Term::False => {}
        Term::Not(a) => fold(a, depth + 1, fuel)?,
        Term::Neg(a) => {
            fold(a, depth + 1, fuel)?;
            let Term::Int(n) = a.as_ref() else {
                return None;
            };
            *t = Term::Int(-n);
        }
        Term::Infix(op, a, b) => {
            fold(a, depth + 1, fuel)?;
            fold(b, depth + 1, fuel)?;
            let (Term::Int(x), Term::Int(y)) = (a.as_ref(), b.as_ref()) else {
                // Connectives are evaluated by the ordinary ground evaluator.
                return Some(());
            };
            *t = match op {
                Op::Add => Term::Int(x + y),
                Op::Sub => Term::Int(x - y),
                Op::Mul => Term::Int(x * y),
                // Specification division is Euclidean even on negative operands.
                // Int.tdiv and Int.tmod calls from executable code are excluded.
                Op::Div if !y.is_zero() => Term::Int(x.div_euclid(y)),
                Op::Mod if !y.is_zero() => Term::Int(x.rem_euclid(y)),
                Op::Eq => prop(x == y),
                Op::Ne => prop(x != y),
                Op::Lt => prop(x < y),
                Op::Le => prop(x <= y),
                Op::Gt => prop(x > y),
                Op::Ge => prop(x >= y),
                _ => return None,
            };
        }
        Term::Ite(c, a, b) | Term::CIte(_, c, a, b) => {
            fold(c, depth + 1, fuel)?;
            let arm = match c.as_ref() {
                Term::True => a,
                Term::False => b,
                _ => return None,
            };
            fold(arm, depth + 1, fuel)?;
            *t = std::mem::replace(arm.as_mut(), Term::True);
        }
        _ => return None,
    }
    (!matches!(t, Term::Int(n) if n.bits() > MAX_BITS)).then_some(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::term::{app, infix, int};
    use num_bigint::BigInt;

    #[test]
    fn signed_spec_division_is_euclidean_and_invalid_divisors_are_not_folded() {
        for (x, y, q, r) in [(-7, 3, -3, 2), (7, -3, -2, 1), (-7, -3, 3, 2)] {
            let k = BigInt::from(1) << 256usize;
            for (op, expected) in [(Op::Div, int(q)), (Op::Mod, int(&k * r))] {
                let mut expr = infix(op, int(&k * x), int(&k * y));
                assert_eq!(fold(&mut expr, 0, &mut 4), Some(()));
                assert_eq!(expr, expected);
                assert!(fold(&mut infix(op, int(x), int(0)), 0, &mut 4).is_none());
            }
        }
        for op in ["Int.tdiv", "Int.tmod"] {
            let mut expr = app(Term::Const(op), vec![int(-7), int(3)]);
            assert!(fold(&mut expr, 0, &mut 4).is_none());
        }
    }

    #[test]
    fn exact_reduction_requires_the_original_closed_claim_and_bounded_operands() {
        let n = BigInt::from(1) << 256usize;
        let mut g = Goal {
            binders: vec![],
            hyps: vec![],
            claim: infix(
                Op::Eq,
                infix(Op::Mul, int(&n + 1), int(&n - 1)),
                int(&n * &n - 1),
            ),
        };
        let raw = g.clone();
        BigExamples::default().fold(&mut g);
        assert_eq!(g, raw);
        BigExamples(HashSet::from([g.claim.clone()])).fold(&mut g);
        assert_eq!(g.claim, Term::True);

        let mut huge = int(BigInt::from(1) << MAX_BITS);
        assert!(fold(&mut huge, 0, &mut 1).is_none());
        let mut expr = infix(Op::Add, int(1), int(1));
        assert!(fold(&mut expr, 0, &mut 2).is_none());
        assert!(fold(&mut expr, 128, &mut 3).is_none());
    }
}
