//! Observed instances of Euclidean division laws. Retain the positive-divisor
//! guards as propositions. Only the range checker may establish one outright.
use super::{cases, congruence, ranges};
use std::collections::HashSet;
use ukehi::term::{and, eq, imp, infix, int, le, lt, Op, Term};
use ukehi::{DefinitionBodies, Goal, Hyp};

pub(super) fn facts(g: &mut Goal) -> Result<(), String> {
    let outer = g.binders.iter().map(|b| b.bv.id).collect();
    let mut todo: Vec<_> = g.hyps.iter().rev().map(|h| &h.term).collect();
    todo.push(&g.claim);
    let mut seen = HashSet::new();
    let mut guards = Vec::new();
    let mut laws = Vec::new();
    let mut fuel = 32_768usize;
    while let Some(t) = todo.pop() {
        fuel = fuel
            .checked_sub(1)
            .ok_or("native proof limit: integer identities")?;
        todo.extend(cases::children(t));
        let Term::Infix(op @ (Op::Mod | Op::Div), n, d) = t else {
            continue;
        };
        if laws.len() >= 48 || !cases::closed_outer(t, &outer, None, &mut 96) || !seen.insert(t) {
            continue;
        }
        let pos = lt(int(0), d.as_ref().clone());
        guards.push(pos.clone());
        if *op == Op::Mod {
            laws.push(imp(
                pos.clone(),
                and(le(int(0), t.clone()), lt(t.clone(), d.as_ref().clone())),
            ));
            laws.push(imp(
                and(
                    le(int(0), n.as_ref().clone()),
                    lt(n.as_ref().clone(), d.as_ref().clone()),
                ),
                eq(t.clone(), n.as_ref().clone()),
            ));
        } else {
            let quotient_product = infix(Op::Mul, t.clone(), d.as_ref().clone());
            let sum = infix(
                Op::Add,
                quotient_product,
                infix(Op::Mod, n.as_ref().clone(), d.as_ref().clone()),
            );
            laws.push(imp(pos.clone(), eq(n.as_ref().clone(), sum)));
            laws.push(imp(
                and(
                    le(int(0), n.as_ref().clone()),
                    lt(n.as_ref().clone(), d.as_ref().clone()),
                ),
                eq(t.clone(), int(0)),
            ));
            if let Term::Infix(Op::Div, x, a) = n.as_ref() {
                // x = ((x/a)/d)*(a*d) + ((x/a)%d)*a + x%a;
                // the final two summands are in [0,a*d) for positive a,d.
                let first_pos = lt(int(0), a.as_ref().clone());
                guards.push(first_pos.clone());
                let product = infix(Op::Mul, a.as_ref().clone(), d.as_ref().clone());
                laws.push(imp(
                    and(first_pos, pos),
                    eq(t.clone(), infix(Op::Div, x.as_ref().clone(), product)),
                ));
            }
        }
    }
    let mut established = HashSet::new();
    let mut check = g.clone();
    for p in guards.into_iter().take(24) {
        if !established.insert(p.clone()) {
            continue;
        }
        check.claim = p.clone();
        if ranges::establish(&check) {
            laws.push(p);
        }
    }
    g.hyps.extend(laws.into_iter().map(|term| Hyp {
        origin: "Euclidean division identity".into(),
        term,
    }));
    Ok(())
}
pub(super) fn establish(goal: &Goal, defs: &DefinitionBodies) -> bool {
    let mut g = goal.clone();
    if cases::simplify(&mut g, &[]).is_err() {
        return false;
    }
    if facts(&mut g).is_err() {
        return false;
    }
    if congruence::ordered(&g) {
        return true;
    }
    defs.compute(&mut g);
    congruence::ordered(&g)
}

#[cfg(test)]
mod tests {
    use super::*;
    use ukehi::term::{Bv, Carrier};
    use ukehi::GoalBinder;
    #[test]
    fn nested_quotients_need_the_divisor_guard_and_the_exact_denominator() {
        let x = Bv::new("x");
        let a = Bv::new("a");
        let b = Bv::new("b");
        let c = Bv::new("c");
        let binders = [&x, &a, &b, &c]
            .into_iter()
            .map(|v| GoalBinder {
                bv: v.clone(),
                carrier: Carrier::Int,
                source: String::new(),
            })
            .collect();
        let q = |x, y| infix(Op::Div, x, y);
        let left = q(q(x.var(), a.var()), b.var());
        let fact = |term| Hyp {
            origin: String::new(),
            term,
        };
        let mut g = Goal {
            binders,
            hyps: vec![
                fact(lt(int(0), a.var())),
                fact(lt(int(0), b.var())),
                fact(eq(c.var(), infix(Op::Mul, a.var(), b.var()))),
            ],
            claim: eq(left.clone(), q(x.var(), c.var())),
        };
        let defs = DefinitionBodies::default();
        assert!(establish(&g, &defs));
        g.hyps.pop();
        assert!(!establish(&g, &defs));
        // For x=2,a=-2,b=2 the two denominators agree but the quotients differ.
        g.hyps.remove(0);
        g.claim = eq(left, q(x.var(), infix(Op::Mul, a.var(), b.var())));
        assert!(!establish(&g, &defs));
    }
}
