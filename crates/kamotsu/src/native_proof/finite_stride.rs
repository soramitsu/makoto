//! Within a fixed integer stride case, replace only expressions with the
//! same affine coefficients as the selected index, plus a known offset.
use std::collections::{BTreeMap, BTreeSet};
use ukehi::term::{int, Bid, Carrier, Op, Term};
use ukehi::Goal;

#[derive(Default)]
struct Linear {
    terms: BTreeMap<Bid, i128>,
    constant: i128,
}
fn affine(
    t: &Term,
    ints: &BTreeSet<Bid>,
    w: i128,
    form: &mut Linear,
    fuel: &mut usize,
) -> Option<()> {
    *fuel = fuel.checked_sub(1)?;
    match t {
        Term::Var(k) if ints.contains(k) => {
            let new = form.terms.get(k).unwrap_or(&0).checked_add(w)?;
            if new == 0 {
                form.terms.remove(k);
            } else {
                form.terms.insert(*k, new);
            }
        }
        Term::Int(c) => {
            form.constant = form
                .constant
                .checked_add(i128::try_from(c).ok()?.checked_mul(w)?)?
        }
        Term::Infix(op @ (Op::Add | Op::Sub), l, r) => {
            affine(l, ints, w, form, fuel)?;
            affine(
                r,
                ints,
                if *op == Op::Add { w } else { w.checked_neg()? },
                form,
                fuel,
            )?;
        }
        Term::Neg(a) => affine(a, ints, w.checked_neg()?, form, fuel)?,
        _ => return None,
    };
    Some(())
}
fn write(
    t: &mut Term,
    ints: &BTreeSet<Bid>,
    base: &Linear,
    value: i128,
    budget: &mut usize,
) -> Result<(), String> {
    *budget = budget
        .checked_sub(1)
        .ok_or("native proof limit: fixed stride arithmetic")?;
    if matches!(
        t,
        Term::Var(_) | Term::Neg(_) | Term::Infix(Op::Add | Op::Sub, ..)
    ) {
        let mut cmp = Linear::default();
        if affine(t, ints, 1, &mut cmp, &mut 64).is_some() && cmp.terms == base.terms {
            if let Some(n) = cmp
                .constant
                .checked_sub(base.constant)
                .and_then(|n| n.checked_add(value))
            {
                *t = int(n);
                return Ok(());
            }
        }
    }
    match t {
        Term::App(_, args) => {
            for x in args {
                write(x, ints, base, value, budget)?
            }
        }
        Term::Infix(_, a, b) => {
            write(a, ints, base, value, budget)?;
            write(b, ints, base, value, budget)?
        }
        Term::Ite(c, a, b) | Term::CIte(_, c, a, b) => {
            write(c, ints, base, value, budget)?;
            write(a, ints, base, value, budget)?;
            write(b, ints, base, value, budget)?
        }
        Term::Neg(x) | Term::BNot(x) | Term::Not(x) | Term::Proj(x, _) => {
            write(x, ints, base, value, budget)?
        }
        _ => {}
    }
    Ok(())
}
pub(super) fn specialize(g: &mut Goal, index: &Term, value: i128) -> Result<(), String> {
    let ints = g
        .binders
        .iter()
        .filter(|b| b.carrier == Carrier::Int)
        .map(|b| b.bv.id)
        .collect();
    let mut base = Linear::default();
    if affine(index, &ints, 1, &mut base, &mut 64).is_none() || base.terms.is_empty() {
        return Ok(());
    }
    let mut budget = 8192;
    write(&mut g.claim, &ints, &base, value, &mut budget)?;
    for h in &mut g.hyps {
        write(&mut h.term, &ints, &base, value, &mut budget)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use ukehi::term::{eq, infix, Bv};
    use ukehi::{GoalBinder, Hyp};
    #[test]
    fn replacing_a_fixed_difference_checks_both_variables_and_preserves_local_scope() {
        let (x, y, z, b) = (Bv::new("pos"), Bv::new("at"), Bv::new("at"), Bv::new("pos"));
        let sub = |a, v| infix(Op::Sub, a, v);
        let add = |a, v| infix(Op::Add, a, v);
        let base = sub(x.var(), y.var());
        let local = Term::Forall(
            b.clone(),
            Carrier::Int,
            Box::new(eq(sub(b.var(), y.var()), int(3))),
        );
        let mut g = Goal {
            binders: [&x, &y, &z]
                .into_iter()
                .map(|v| GoalBinder {
                    bv: v.clone(),
                    carrier: Carrier::Int,
                    source: "test".into(),
                })
                .collect(),
            hyps: vec![Hyp {
                term: local.clone(),
                origin: "test".into(),
            }],
            claim: eq(sub(add(x.var(), int(1)), y.var()), sub(x.var(), z.var())),
        };
        specialize(&mut g, &base, 3).unwrap();
        assert_eq!(g.claim, eq(int(4), sub(x.var(), z.var())));
        assert_eq!(g.hyps[0].term, local);
    }
}
