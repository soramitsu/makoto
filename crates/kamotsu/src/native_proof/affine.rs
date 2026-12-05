//! Canonicalize affine integer expressions inside reads and opaque calls so
//! that equal argument positions can use ordinary first-order congruence.
use super::cases;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use ukehi::term::{infix, int, Bid, Op, Term};
use ukehi::{DefinitionBodies, Goal};
struct Pass {
    outer: BTreeSet<Bid>,
    ids: HashMap<Term, usize>,
    terms: Vec<Term>,
    fuel: usize,
}
impl Pass {
    fn flatten(
        &mut self,
        t: &Term,
        w: i128,
        c: &mut i128,
        expr: &mut BTreeMap<usize, i128>,
        d: usize,
    ) -> Option<()> {
        if d > 24 || expr.len() > 24 {
            return None;
        }
        self.fuel = self.fuel.checked_sub(1)?;
        match t {
            Term::Int(n) => *c = c.checked_add(w.checked_mul(i128::try_from(n).ok()?)?)?,
            Term::Infix(Op::Add | Op::Sub, a, b) => {
                self.flatten(a, w, c, expr, d + 1)?;
                let right = if matches!(t, Term::Infix(Op::Sub, ..)) {
                    w.checked_neg()?
                } else {
                    w
                };
                self.flatten(b, right, c, expr, d + 1)?;
            }
            Term::Neg(x) => self.flatten(x, w.checked_neg()?, c, expr, d + 1)?,
            Term::Infix(Op::Mul, a, b)
                if matches!(a.as_ref(), Term::Int(_)) || matches!(b.as_ref(), Term::Int(_)) =>
            {
                let (n, x) = if let Term::Int(n) = a.as_ref() {
                    (n, b)
                } else if let Term::Int(n) = b.as_ref() {
                    (n, a)
                } else {
                    return None;
                };
                self.flatten(x, w.checked_mul(i128::try_from(n).ok()?)?, c, expr, d + 1)?;
            }
            Term::Nat(_) => return None,
            _ => {
                if !cases::closed_outer(t, &self.outer, None, &mut 64) {
                    return None;
                }
                let id = if let Some(i) = self.ids.get(t) {
                    *i
                } else {
                    if self.terms.len() >= 512 {
                        return None;
                    }
                    let i = self.terms.len();
                    self.terms.push(t.clone());
                    self.ids.insert(t.clone(), i);
                    i
                };
                let v = expr.entry(id).or_default();
                *v = v.checked_add(w)?;
            }
        }
        Some(())
    }
    fn walk(&mut self, t: &mut Term, d: usize) -> Option<()> {
        if d >= 128 {
            return None;
        }
        self.fuel = self.fuel.checked_sub(1)?;
        let mut child = |x: &mut Term| self.walk(x, d + 1);
        match t {
            Term::App(_, xs) | Term::ListLit(_, xs) => {
                for x in xs {
                    child(x)?;
                }
            }
            Term::Infix(_, a, b) | Term::StructUpdate(a, _, b) => {
                child(a)?;
                child(b)?;
            }
            Term::Ite(p, a, b) | Term::CIte(_, p, a, b) => {
                child(p)?;
                child(a)?;
                child(b)?;
            }
            Term::Not(x) | Term::Neg(x) | Term::BNot(x) | Term::Proj(x, _) => child(x)?,
            Term::StructLit(_, fs) => {
                for (_, x) in fs {
                    child(x)?;
                }
            }
            _ => {}
        }
        if !matches!(
            t,
            Term::Infix(Op::Add | Op::Sub | Op::Mul, ..) | Term::Neg(_)
        ) {
            return Some(());
        }
        let mut constant = 0;
        let mut linear = BTreeMap::new();
        if self.flatten(t, 1, &mut constant, &mut linear, 0).is_none() {
            // Preserve the original expression when a single opaque argument
            // or coefficient exceeds the normalizer's fragment. Other offsets
            // in the same goal can still be normalized independently.
            return (self.fuel != 0).then_some(());
        }
        *t = self.expression(linear, constant);
        Some(())
    }
    fn expression(&self, linear: BTreeMap<usize, i128>, constant: i128) -> Term {
        let mut sum = None;
        for (id, k) in linear {
            if k == 0 {
                continue;
            }
            let x = self.terms[id].clone();
            let part = if k == 1 {
                x
            } else if k == -1 {
                Term::Neg(Box::new(x))
            } else {
                infix(Op::Mul, int(k), x)
            };
            sum = Some(sum.map_or_else(|| part.clone(), |r| infix(Op::Add, r, part.clone())));
        }
        match sum {
            Some(x) if constant == 0 => x,
            Some(x) => infix(Op::Add, x, int(constant)),
            None => int(constant),
        }
    }
}
/// Return an exact integer expression for (a + sign*b)/k only when every
/// affine coefficient, including the constant, is divisible.
pub(super) fn multiple(g: &Goal, a: &Term, b: &Term, sign: i128, k: i128) -> Option<Term> {
    if k <= 0 {
        return None;
    }
    let mut p = Pass {
        outer: g.binders.iter().map(|b| b.bv.id).collect(),
        ids: HashMap::new(),
        terms: vec![],
        fuel: 512,
    };
    let mut constant = 0;
    let mut coefficients = BTreeMap::new();
    p.flatten(a, 1, &mut constant, &mut coefficients, 0)?;
    p.flatten(b, sign, &mut constant, &mut coefficients, 0)?;
    if constant % k != 0 || coefficients.values().any(|n| n % k != 0) {
        return None;
    }
    for n in coefficients.values_mut() {
        *n /= k;
    }
    Some(p.expression(coefficients, constant / k))
}
pub(super) fn prepare(g: &Goal) -> Option<Goal> {
    // Ukehi mathematical operations use Int. Nat literals are reserved for
    // fixed prelude parameters. No normalization crosses a binding operator.
    let mut p = Pass {
        outer: g.binders.iter().map(|b| b.bv.id).collect(),
        ids: HashMap::new(),
        terms: Vec::new(),
        fuel: 100_000,
    };
    let mut g = g.clone();
    p.walk(&mut g.claim, 0)?;
    for h in &mut g.hyps {
        p.walk(&mut h.term, 0)?;
    }
    Some(g)
}
pub(super) fn establish(g: &Goal, defs: &DefinitionBodies) -> bool {
    let Some(g) = prepare(g) else {
        return false;
    };
    super::congruence::ordered(&g) || super::integers::establish(&g, defs)
}
#[cfg(test)]
mod tests {
    use super::*;
    use ukehi::term::{app1, eq, Bv, Carrier};
    use ukehi::GoalBinder;
    #[test]
    fn congruent_indices_cancel_only_opposite_integer_offsets() {
        let x = Bv::new("x");
        let y = Bv::new("y");
        let a = infix(Op::Add, x.var(), int(1));
        let b = infix(Op::Sub, y.var(), int(1));
        let mut g = Goal {
            binders: [&x, &y]
                .map(|v| GoalBinder {
                    bv: v.clone(),
                    carrier: Carrier::Int,
                    source: String::new(),
                })
                .into(),
            hyps: vec![],
            claim: eq(
                app1("f", infix(Op::Add, a.clone(), b)),
                app1("f", infix(Op::Add, y.var(), x.var())),
            ),
        };
        assert!(establish(&g, &DefinitionBodies::default()));
        g.claim = eq(
            app1("f", infix(Op::Add, a, y.var())),
            app1("f", infix(Op::Add, x.var(), y.var())),
        );
        assert!(!establish(&g, &DefinitionBodies::default()));
    }
}
