//! For a positive integer d, the Euclidean quotient is the unique integer q
//! such that d*q ≤ n < d*q+d. Introduce that q as a fresh universal variable
//! and put its defining inequalities in the hypotheses. The original
//! valuation always extends to the new one by taking q = n div d.
use std::collections::{BTreeSet, HashMap};
use ukehi::term::{and, infix, int, le, lt, Bid, Bv, Carrier, Op, Term};
use ukehi::{Goal, GoalBinder, Hyp};

const MAX_QUOTIENTS: usize = 32;
const MAX_VISITS: usize = 4096;
const MAX_DEPTH: usize = 128;

struct Division {
    integers: BTreeSet<Bid>,
    lists: BTreeSet<Bid>,
    quotients: HashMap<(Term, i128), Bv>,
    binders: Vec<GoalBinder>,
    facts: Vec<Hyp>,
    visits: usize,
}

impl Division {
    fn quotient(&mut self, n: &Term, d: i128) -> Result<Bv, String> {
        let key = (n.clone(), d);
        if let Some(binder) = self.quotients.get(&key) {
            return Ok(binder.clone());
        }
        if self.quotients.len() >= MAX_QUOTIENTS {
            return Err("native proof limit: Euclidean quotients".into());
        }
        let q = Bv::new("quotient");
        let product = infix(Op::Mul, int(d), q.var());
        let range = and(
            le(product.clone(), n.clone()),
            lt(n.clone(), infix(Op::Add, product, int(d))),
        );
        self.facts.push(Hyp {
            term: range,
            origin: "Euclidean quotient with positive divisor".into(),
        });
        self.binders.push(GoalBinder {
            bv: q.clone(),
            carrier: Carrier::Int,
            source: "Euclidean quotient".into(),
        });
        self.integers.insert(q.id);
        self.quotients.insert(key, q.clone());
        Ok(q)
    }

    // Return whether the resulting term is an integer expression over
    // top-level binders that the linear checker can interpret. Never lift a
    // quotient out of a local binder, match arm or dependent conditional.
    fn rewrite(&mut self, t: &mut Term, depth: usize) -> Result<bool, String> {
        self.visits += 1;
        if depth > MAX_DEPTH || self.visits > MAX_VISITS {
            return Err("native proof limit: Euclidean division traversal".into());
        }
        match t {
            Term::Var(id) => Ok(self.integers.contains(id)),
            Term::Int(n) => Ok(i128::try_from(&*n).is_ok()),
            Term::Infix(op @ (Op::Div | Op::Mod), n, divisor) => {
                let Term::Int(literal) = divisor.as_ref() else {
                    return Ok(false);
                };
                let d = i128::try_from(literal)
                    .map_err(|_| "positive literal divisor outside the native integer range")?;
                if d <= 0 || !self.rewrite(n, depth + 1)? {
                    return Ok(false);
                }
                *t = if let Term::Int(literal) = n.as_ref() {
                    let value = i128::try_from(literal)
                        .map_err(|_| "dividend outside the native integer range")?;
                    int(if *op == Op::Div {
                        value.div_euclid(d)
                    } else {
                        value.rem_euclid(d)
                    })
                } else if d == 1 {
                    if *op == Op::Div {
                        (**n).clone()
                    } else {
                        int(0)
                    }
                } else {
                    let q = self.quotient(n, d)?;
                    if *op == Op::Div {
                        q.var()
                    } else {
                        infix(Op::Sub, (**n).clone(), infix(Op::Mul, int(d), q.var()))
                    }
                };
                Ok(true)
            }
            Term::Infix(op, a, b) => {
                let left = self.rewrite(a, depth + 1)?;
                let right = self.rewrite(b, depth + 1)?;
                let affine = matches!(op, Op::Add | Op::Sub)
                    || (*op == Op::Mul
                        && (matches!(a.as_ref(), Term::Int(_))
                            || matches!(b.as_ref(), Term::Int(_))));
                Ok(left && right && affine)
            }
            Term::Neg(x) => self.rewrite(x, depth + 1),
            Term::Not(x) | Term::BNot(x) => {
                self.rewrite(x, depth + 1)?;
                Ok(false)
            }
            Term::App(f, args) => {
                for a in args.iter_mut() {
                    self.rewrite(a, depth + 1)?;
                }
                Ok(matches!((f.as_ref(), args.as_slice()),
                    (Term::Const("Makoto.Seq.len"), [Term::Var(s)]) if self.lists.contains(s)))
            }
            _ => Ok(false),
        }
    }
}

pub(super) fn normalize(goal: &mut Goal) -> Result<(), String> {
    let mut pass = Division {
        integers: BTreeSet::new(),
        lists: BTreeSet::new(),
        quotients: HashMap::new(),
        binders: Vec::new(),
        facts: Vec::new(),
        visits: 0,
    };
    for binder in &goal.binders {
        match &binder.carrier {
            Carrier::Int => {
                pass.integers.insert(binder.bv.id);
            }
            Carrier::List(_) => {
                pass.lists.insert(binder.bv.id);
            }
            _ => {}
        }
    }
    for hyp in &mut goal.hyps {
        pass.rewrite(&mut hyp.term, 0)?;
    }
    pass.rewrite(&mut goal.claim, 0)?;
    goal.binders.extend(pass.binders);
    goal.hyps.extend(pass.facts);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use ukehi::term::{app, eq};

    fn goal(x: &Bv, claim: Term) -> Goal {
        Goal {
            binders: vec![GoalBinder {
                bv: x.clone(),
                carrier: Carrier::Int,
                source: "x".into(),
            }],
            hyps: vec![],
            claim,
        }
    }

    #[test]
    fn negative_numerators_use_euclidean_division_and_remainder() {
        let x = Bv::new("x");
        for (op, result) in [(Op::Div, -3), (Op::Mod, 2)] {
            let mut g = goal(&x, eq(infix(op, int(-7), int(3)), int(result)));
            normalize(&mut g).unwrap();
            assert_eq!(g.claim, eq(int(result), int(result)));
            assert!(g.hyps.is_empty());
        }
    }

    #[test]
    fn symbolic_quotient_and_remainder_share_one_guarded_integer() {
        let x = Bv::new("x");
        let div = infix(Op::Div, x.var(), int(3));
        let rem = infix(Op::Mod, x.var(), int(3));
        let mut g = goal(
            &x,
            eq(infix(Op::Add, infix(Op::Mul, int(3), div), rem), x.var()),
        );
        normalize(&mut g).unwrap();
        assert_eq!(g.binders.len(), 2);
        assert_eq!(g.hyps.len(), 1);
        let q = g.binders[1].bv.var();
        let product = infix(Op::Mul, int(3), q);
        assert_eq!(
            g.hyps[0].term,
            and(
                le(product.clone(), x.var()),
                lt(x.var(), infix(Op::Add, product, int(3)))
            )
        );
        let branches = super::super::lower::lower(&g).unwrap();
        assert!(branches
            .iter()
            .all(|rows| super::super::search::refute(rows).is_some()));

        let mut wrong = goal(&x, le(int(0), infix(Op::Div, x.var(), int(3))));
        normalize(&mut wrong).unwrap();
        let branches = super::super::lower::lower(&wrong).unwrap();
        // The genuine negative valuation x=-7 and q=-3 refutes 0 ≤ x/3.
        assert!(branches
            .iter()
            .any(|rows| rows.iter().all(|r| r[0] - 7 * r[1] - 3 * r[2] >= 0)));
    }

    #[test]
    fn xor_of_a_quotient_preserves_concrete_counterexamples() {
        use ukehi::term::nat;
        let x = Bv::new("x");
        for (width, signed, divisor) in [(1, true, 2), (3, false, 2), (3, true, 3), (8, false, 3)] {
            let xor = app(
                Term::Const("Makoto.bxor"),
                vec![
                    nat(width),
                    if signed { Term::BTrue } else { Term::BFalse },
                    infix(Op::Div, x.var(), int(divisor)),
                    int(5),
                ],
            );
            let mut g = goal(&x, eq(xor, int(0)));
            normalize(&mut g).unwrap();
            super::super::words::normalize(&mut g).unwrap();
            let branches = super::super::lower::lower(&g).unwrap();
            // Binder order is x, its Euclidean quotient, then the signed or
            // unsigned XOR result. Every genuine counterexample extends to a
            // counterexample of the independently lowered linear constraints.
            assert_eq!(g.binders.len(), 3);
            let modulus = 1i128 << width;
            for n in -20i128..=20 {
                let q = n.div_euclid(divisor);
                let raw = (q ^ 5).rem_euclid(modulus);
                let word = if signed && raw >= modulus / 2 {
                    raw - modulus
                } else {
                    raw
                };
                if word != 0 {
                    assert!(
                        branches.iter().any(|rows| rows
                            .iter()
                            .all(|r| { r[0] + n * r[1] + q * r[2] + word * r[3] >= 0 })),
                        "n={n}, q={q}, width={width}, signed={signed}"
                    );
                }
            }
        }
    }

    #[test]
    fn skips_other_division_semantics_and_local_scopes() {
        let x = Bv::new("x");
        for expr in [
            infix(Op::Div, x.var(), x.var()),
            infix(Op::Mod, x.var(), int(0)),
            infix(Op::Div, x.var(), int(-2)),
            app(Term::Const("Int.tdiv"), vec![x.var(), int(3)]),
            app(Term::Const("Int.tmod"), vec![x.var(), int(3)]),
            Term::Let(
                x.clone(),
                Carrier::Int,
                Box::new(int(-7)),
                Box::new(infix(Op::Div, x.var(), int(3))),
            ),
        ] {
            let original = goal(&x, eq(expr, int(0)));
            let mut normalized = original.clone();
            normalize(&mut normalized).unwrap();
            assert_eq!(normalized, original);
        }
    }

    #[test]
    fn coefficient_overflow_and_excessive_quotient_counts_leave_the_goal_open() {
        let x = Bv::new("x");
        let large = infix(Op::Mul, int(i128::MAX), x.var());
        let n = infix(Op::Add, large.clone(), large);
        let mut g = goal(&x, eq(infix(Op::Div, n, int(2)), int(0)));
        normalize(&mut g).unwrap();
        assert!(super::super::lower::lower(&g).is_err());
        let mut g = goal(&x, Term::True);
        for d in 2..=(MAX_QUOTIENTS + 2) {
            g.hyps.push(Hyp {
                term: eq(infix(Op::Div, x.var(), int(d)), int(0)),
                origin: String::new(),
            });
        }
        assert!(normalize(&mut g).is_err());
    }
}
