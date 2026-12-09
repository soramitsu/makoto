//! Bounded elimination of actual canonical equations at a literal countdown.
//! The decreasing argument only bounds expansion. No inductive assumption enters
//! a goal; a branch is kept just as in the regenerated predicate's body.
use crate::native_proof::{congruence, context, linear_slice, ranges, Branches};
use std::collections::BTreeSet;
use ukehi::term::{and, imp, infix, int, not, Bid, Carrier, Op, Term};
use ukehi::{DefinitionBodies, Goal, Hyp};
#[path = "finite_word_fields.rs"]
pub(super) mod fields;

fn number(t: &Term) -> Option<i128> {
    if let Term::Int(n) = t {
        i128::try_from(n).ok()
    } else {
        None
    }
}
fn simplify(t: &mut Term) {
    if let Term::Infix(op, a, b) = t {
        if let (Some(x), Some(y)) = (number(a), number(b)) {
            let z = match op {
                Op::Add => x.checked_add(y),
                Op::Sub => x.checked_sub(y),
                Op::Mul => x.checked_mul(y),
                Op::Div if y > 0 => Some(x.div_euclid(y)),
                Op::Mod if y > 0 => Some(x.rem_euclid(y)),
                _ => None,
            };
            if let Some(z) = z {
                *t = int(z);
                return;
            }
            let truth = match op {
                Op::Eq => Some(x == y),
                Op::Ne => Some(x != y),
                Op::Le => Some(x <= y),
                Op::Lt => Some(x < y),
                Op::Gt => Some(x > y),
                Op::Ge => Some(x >= y),
                _ => None,
            };
            if let Some(p) = truth {
                *t = if p { Term::True } else { Term::False };
                return;
            }
        }
        if *op == Op::Div && number(b) == Some(1) {
            *t = *a.clone();
            return;
        }
        if *op == Op::Div {
            if let Term::Infix(Op::Div, base, d) = a.as_ref() {
                if let (Some(d), Some(k)) = (number(d), number(b)) {
                    if d > 0 && k > 0 {
                        if let Some(v) = d.checked_mul(k) {
                            *t = infix(Op::Div, *base.clone(), int(v));
                            return;
                        }
                    }
                }
            }
        }
        if *op == Op::Add {
            if let Term::Infix(Op::Add, base, k) = a.as_ref() {
                if let (Some(i), Some(j)) = (number(k), number(b)) {
                    if let Some(n) = i.checked_add(j) {
                        *t = infix(Op::Add, *base.clone(), int(n));
                        return;
                    }
                }
            }
        }
    }
    if let Term::Ite(c, y, n) | Term::CIte(Carrier::Prop, c, y, n) = t {
        if c.is_true() {
            *t = *y.clone();
            return;
        }
        if **c == Term::False {
            *t = *n.clone();
            return;
        }
        if **n == Term::False {
            *t = and(*c.clone(), *y.clone());
            return;
        }
        if **n == Term::True {
            *t = imp(*c.clone(), *y.clone());
            return;
        }
        if **y == Term::True {
            *t = infix(Op::Or, *c.clone(), *n.clone());
            return;
        }
        if **y == Term::False {
            *t = and(not(*c.clone()), *n.clone());
        }
    }
}
struct Expand<'a> {
    defs: &'a DefinitionBodies,
    outer: BTreeSet<Bid>,
    head: &'a Term,
    count: usize,
    left: usize,
    calls: usize,
}
impl Expand<'_> {
    fn write(&mut self, t: &mut Term, previous: i128, depth: usize) -> Option<()> {
        if depth > 160 {
            return None;
        }
        self.left = self.left.checked_sub(1)?;
        match t {
            Term::Ite(c, y, n) | Term::CIte(_, c, y, n) => {
                self.write(c, previous, depth + 1)?;
                if matches!(c.as_ref(), Term::True | Term::False) {
                    let taken = if c.is_true() { y } else { n };
                    let mut out = *taken.clone();
                    self.write(&mut out, previous, depth + 1)?;
                    *t = out;
                    return Some(());
                }
                self.write(y, previous, depth + 1)?;
                self.write(n, previous, depth + 1)?;
            }
            Term::Infix(_, l, r) => {
                self.write(l, previous, depth + 1)?;
                self.write(r, previous, depth + 1)?;
            }
            Term::App(f, xs) => {
                for x in xs.iter_mut() {
                    self.write(x, previous, depth + 1)?;
                }
                if f.as_ref() == self.head {
                    let current = number(xs.get(self.count)?)?;
                    if !(0..previous).contains(&current) || self.calls >= 24 {
                        return None;
                    }
                    self.calls += 1;
                    let mut body = self.defs.observed_body(t, &self.outer)?;
                    self.write(&mut body, current, depth + 1)?;
                    *t = body;
                    return Some(());
                }
            }
            Term::Not(x) | Term::Neg(x) => self.write(x, previous, depth + 1)?,
            // The quantified cell-type premise remains exactly as regenerated.
            _ => {}
        }
        simplify(t);
        Some(())
    }
}
fn flatten(t: Term) -> Option<Vec<Term>> {
    let mut result = vec![];
    let mut pending = vec![t];
    while let Some(t) = pending.pop() {
        if result.len() + pending.len() > 100 {
            return None;
        }
        if let Term::Infix(Op::And, l, r) = t {
            pending.extend([*r, *l]);
        } else if t != Term::True && !result.contains(&t) {
            result.push(t)
        }
    }
    Some(result)
}

pub(super) fn matrices(src: &Goal, defs: &DefinitionBodies) -> Option<Branches> {
    let Term::App(f, new) = &src.claim else {
        return None;
    };
    let Term::SpecFn { module, name } = f.as_ref() else {
        return None;
    };
    if src.binders.len() > 384
        || src.hyps.len() > 256
        || new.len() > 12
        || defs.recursive_refusal(module, name).is_some()
        || defs.datatypes().signature(module, name)?.1 != &Carrier::Prop
    {
        return None;
    }
    let (old,index)=src.hyps.iter().find_map(|h|{
        let Term::App(other,args)=&h.term else{return None};
        if other!=f || args.len()!=new.len(){return None}
        let i=new.iter().zip(args).position(|(next,last)|matches!((number(next),number(last)),(Some(n @ 1..=10),Some(k)) if k.checked_add(1)==Some(n)))?;
        Some((&h.term,i))
    })?;
    let mut pass = Expand {
        defs,
        outer: src.binders.iter().map(|b| b.bv.id).collect(),
        head: f,
        count: index,
        left: 65_536,
        calls: 0,
    };
    let mut claim = src.claim.clone();
    pass.write(&mut claim, 11, 0)?;
    let mut before = old.clone();
    pass.write(&mut before, 11, 0)?;
    let parts = flatten(claim)?;
    let mut g = src.clone();
    for fact in flatten(before)? {
        g.hyps.push(Hyp {
            term: fact,
            origin: "fixed-count predicate equation".into(),
        });
    }
    let mut result = vec![];
    for claim in parts {
        let mut part = g.clone();
        part.claim = claim;
        context::simplify(&mut part).ok()?;
        let mut equalities = Goal {
            binders: part.binders.clone(),
            hyps: vec![],
            claim: part.claim.clone(),
        };
        equalities.hyps.extend(
            part.hyps
                .iter()
                .filter(|h| {
                    h.origin == "fixed-count predicate equation"
                        && matches!(h.term, Term::Infix(Op::Eq, ..))
                })
                .cloned(),
        );
        for mut term in fields::facts(&part.claim) {
            if let Term::Infix(Op::Imp, guard, value) = &term {
                let scope = Goal {
                    binders: part.binders.clone(),
                    hyps: part.hyps.clone(),
                    claim: *guard.clone(),
                };
                if ranges::establish(&scope) {
                    term = *value.clone();
                }
            }
            let fact = Hyp {
                term,
                origin: "integer digit of an aligned unsigned word".into(),
            };
            if matches!(fact.term, Term::Infix(Op::Eq, ..)) {
                equalities.hyps.push(fact.clone());
            }
            part.hyps.push(fact);
        }
        if congruence::establish(&equalities)
            || ranges::establish(&part)
            || congruence::ordered(&part)
        {
            // All directly established conjuncts share the same closed
            // contradiction. Other branches still require their own weights.
            if result.is_empty() {
                result.push(vec![vec![-1]]);
            }
        } else if let Some(mut m) = linear_slice::branches(&part) {
            result.append(&mut m);
        } else {
            let (mut m, _) = congruence::arithmetic::matrices(&part, defs).ok()?;
            result.append(&mut m);
        }
        if result.len() > 128 {
            return None;
        }
    }
    Some(result)
}

#[cfg(test)]
mod simplification {
    use super::*;
    use ukehi::term::{eq, Bv};

    fn folded(mut value: Term) -> Term {
        simplify(&mut value);
        value
    }

    #[test]
    fn folding_a_countdown_uses_euclidean_remainders_and_never_wraps_constants() {
        for n in -8i128..=8 {
            for d in 1i128..=4 {
                let rem = n.rem_euclid(d);
                let quot = (n - rem) / d;
                assert_eq!(folded(infix(Op::Div, int(n), int(d))), int(quot));
                assert_eq!(folded(infix(Op::Mod, int(n), int(d))), int(rem));
                for (op, yes) in [
                    (Op::Eq, n == d),
                    (Op::Ne, n != d),
                    (Op::Lt, n < d),
                    (Op::Le, n <= d),
                    (Op::Gt, n > d),
                    (Op::Ge, n >= d),
                ] {
                    assert_eq!(
                        folded(infix(op, int(n), int(d))),
                        if yes { Term::True } else { Term::False }
                    );
                }
            }
        }
        let n = Bv::new("n").var();
        let nested = |op, a, b| infix(op, infix(op, n.clone(), int(a)), int(b));
        assert_eq!(
            folded(nested(Op::Div, 3, 4)),
            infix(Op::Div, n.clone(), int(12))
        );
        assert_eq!(
            folded(nested(Op::Add, -3, 4)),
            infix(Op::Add, n.clone(), int(1))
        );
        for stuck in [
            infix(Op::Add, int(i128::MAX), int(1)),
            infix(Op::Mul, int(i128::MAX), int(2)),
            infix(Op::Div, int(1), int(0)),
            infix(Op::Mod, int(1), int(-2)),
            nested(Op::Div, 0, 2),
            nested(Op::Div, -1, 2),
            nested(Op::Div, i128::MAX, 2),
            nested(Op::Add, i128::MIN, -1),
        ] {
            assert_eq!(folded(stuck.clone()), stuck);
        }
    }

    #[test]
    fn simplifying_a_conditional_with_a_constant_arm_preserves_its_truth_table() {
        let prop = |b| if b { Term::True } else { Term::False };
        for guard in [false, true] {
            for value in [false, true] {
                for constant in [false, true] {
                    let test = eq(int(guard as i32), int(1));
                    let other = eq(int(value as i32), int(1));
                    for (yes, no, expected) in [
                        (
                            prop(constant),
                            other.clone(),
                            if guard { constant } else { value },
                        ),
                        (
                            other.clone(),
                            prop(constant),
                            if guard { value } else { constant },
                        ),
                    ] {
                        let original = Term::CIte(
                            Carrier::Prop,
                            Box::new(test.clone()),
                            Box::new(yes),
                            Box::new(no),
                        );
                        let claim = folded(original.clone());
                        assert_ne!(claim, original);
                        let mut g = Goal {
                            binders: vec![],
                            hyps: vec![],
                            claim,
                        };
                        DefinitionBodies::default().compute(&mut g);
                        assert_eq!(g.claim, prop(expected));
                    }
                }
            }
        }
    }
}
