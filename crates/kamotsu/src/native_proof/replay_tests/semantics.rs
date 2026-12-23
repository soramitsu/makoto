//! Random integer goals and an evaluator for the semantic tests. It implements the logic's
//! total functions directly and shares no code with the preparations it checks.
use num_bigint::{BigInt, Sign};
use std::collections::HashMap;
use ukehi::term::{app, app1, imp, infix, int, not, Bid, Bv, Carrier, Op, Term};
use ukehi::{Goal, GoalBinder, Hyp};

fn power(bits: usize) -> BigInt {
    BigInt::from(1) << bits
}

#[derive(Clone, Debug, PartialEq)]
pub(in crate::native_proof) enum Value {
    Int(BigInt),
    Prop(bool),
}

/// The logic's total functions, including division by zero.
fn euclid(n: &BigInt, d: &BigInt) -> (BigInt, BigInt) {
    if d.sign() == Sign::NoSign {
        return (0.into(), n.clone());
    }
    let (mut q, mut r) = (n / d, n % d);
    if r.sign() == Sign::Minus {
        if d.sign() == Sign::Plus {
            (q, r) = (q - 1, r + d);
        } else {
            (q, r) = (q + 1, r - d);
        }
    }
    (q, r)
}

pub(in crate::native_proof) fn eval(t: &Term, env: &HashMap<Bid, BigInt>) -> Value {
    let number = |t: &Term| match eval(t, env) {
        Value::Int(n) => n,
        v => panic!("{v:?}"),
    };
    let truth = |t: &Term| match eval(t, env) {
        Value::Prop(b) => b,
        v => panic!("{v:?}"),
    };
    let (i, p) = (Value::Int, Value::Prop);
    match t {
        Term::Int(n) => i(n.clone()),
        Term::Var(id) => i(env[id].clone()),
        Term::True => p(true),
        Term::False => p(false),
        Term::Not(a) => p(!truth(a)),
        Term::Neg(a) => i(-number(a)),
        Term::Ite(c, a, b) => eval(if truth(c) { a } else { b }, env),
        Term::Infix(op, a, b) => match op {
            Op::Add => i(number(a) + number(b)),
            Op::Sub => i(number(a) - number(b)),
            Op::Mul => i(number(a) * number(b)),
            Op::Div => i(euclid(&number(a), &number(b)).0),
            Op::Mod => i(euclid(&number(a), &number(b)).1),
            Op::Eq => p(eval(a, env) == eval(b, env)),
            Op::Ne => p(eval(a, env) != eval(b, env)),
            Op::Le => p(number(a) <= number(b)),
            Op::Lt => p(number(a) < number(b)),
            Op::Ge => p(number(a) >= number(b)),
            Op::Gt => p(number(a) > number(b)),
            Op::And => p(truth(a) & truth(b)),
            Op::Or => p(truth(a) | truth(b)),
            Op::Imp => p(!truth(a) | truth(b)),
            Op::Iff => p(truth(a) == truth(b)),
        },
        Term::App(f, args) => {
            let Term::Const(name) = f.as_ref() else {
                panic!("{t:?}")
            };
            let xs: Vec<_> = args.iter().map(number).collect();
            match (*name, xs.as_slice()) {
                ("Int.tdiv", [_, d]) | ("Int.tmod", [_, d]) if d.sign() == Sign::NoSign => {
                    i(if *name == "Int.tdiv" {
                        0.into()
                    } else {
                        xs[0].clone()
                    })
                }
                ("Int.tdiv", [n, d]) => i(n / d),
                ("Int.tmod", [n, d]) => i(n % d),
                ("Makoto.pow2", [k]) => i(power(usize::try_from(k).unwrap_or(0))),
                _ => panic!("{t:?}"),
            }
        }
        _ => panic!("{t:?}"),
    }
}

/// Whether the goal holds at a valuation.
pub(in crate::native_proof) fn holds(goal: &Goal, env: &HashMap<Bid, BigInt>) -> bool {
    let all = goal
        .hyps
        .iter()
        .all(|h| eval(&h.term, env) == Value::Prop(true));
    !all || eval(&goal.claim, env) == Value::Prop(true)
}

pub(in crate::native_proof) struct Random {
    seed: u64,
    literals: Vec<BigInt>,
    vars: Vec<Bv>,
    division: bool,
}

impl Random {
    /// Literals around a few wide values and their products, with division.
    pub(in crate::native_proof) fn wide(seed: u64) -> Self {
        let (c, a) = (power(200) + 17, power(4096) - 3);
        let mut literals = vec![];
        for n in [
            &c,
            &a,
            &(&c * &c),
            &(&c * &a + 5),
            &(3 * &c),
            &power(62),
            &power(64),
            &(&c * 7 - 1),
        ] {
            literals.extend([n.clone(), n - 1, n + 1, -n]);
        }
        Self {
            seed,
            literals,
            vars: ["x", "y", "z"].map(Bv::new).to_vec(),
            division: true,
        }
    }
    /// Sums, products and conditionals over small literals.
    pub(in crate::native_proof) fn small(seed: u64) -> Self {
        let literals = (-6..7).map(BigInt::from).collect();
        Self {
            seed,
            literals,
            vars: ["x", "y", "z"].map(Bv::new).to_vec(),
            division: false,
        }
    }
    fn below(&mut self, n: usize) -> usize {
        self.seed = self
            .seed
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        (self.seed >> 33) as usize % n
    }
    fn number(&mut self) -> BigInt {
        if self.below(3) == 0 {
            (self.below(9) as i64 - 4).into()
        } else {
            let k = self.below(self.literals.len());
            self.literals[k].clone()
        }
    }
    fn var(&mut self) -> Term {
        let k = self.below(3);
        self.vars[k].var()
    }
    fn data(&mut self, depth: usize) -> Term {
        if depth == 0 || self.below(5) == 0 {
            return if self.below(2) == 0 {
                self.var()
            } else {
                Term::Int(self.number())
            };
        }
        let d = depth - 1;
        match self.below(if self.division { 12 } else { 8 }) {
            0 | 1 => infix(Op::Add, self.data(d), self.data(d)),
            2 | 3 => infix(Op::Sub, self.data(d), self.data(d)),
            4 | 5 => infix(Op::Mul, self.data(d), self.data(d)),
            6 => Term::Neg(Box::new(self.data(d))),
            7 => Term::Ite(
                Box::new(self.prop(0)),
                Box::new(self.data(d)),
                Box::new(self.data(d)),
            ),
            k => {
                let n = self.data(d);
                let by = match self.below(4) {
                    0 => self.var(),
                    1 => app1("Makoto.pow2", int(self.below(300) as i64 - 20)),
                    _ => Term::Int(self.number()),
                };
                match k {
                    8 => infix(Op::Div, n, by),
                    9 => infix(Op::Mod, n, by),
                    10 => app(Term::Const("Int.tdiv"), vec![n, by]),
                    _ => app(Term::Const("Int.tmod"), vec![n, by]),
                }
            }
        }
    }
    fn prop(&mut self, depth: usize) -> Term {
        if depth > 0 && self.below(2) == 0 {
            let (a, b) = (self.prop(depth - 1), self.prop(depth - 1));
            return match self.below(4) {
                0 => infix(Op::And, a, b),
                1 => infix(Op::Or, a, b),
                2 => imp(a, b),
                _ => not(a),
            };
        }
        let op = [Op::Le, Op::Lt, Op::Ge, Op::Gt, Op::Eq, Op::Ne][self.below(6)];
        let (a, b) = (self.data(2), self.data(1));
        infix(op, a, b)
    }
    pub(in crate::native_proof) fn goal(&mut self) -> Goal {
        let hyps = (0..self.below(4))
            .map(|_| Hyp {
                term: self.prop(1),
                origin: "random".into(),
            })
            .collect();
        let binders = self
            .vars
            .iter()
            .map(|bv| GoalBinder {
                bv: bv.clone(),
                carrier: Carrier::Int,
                source: "integer".into(),
            })
            .collect();
        Goal {
            binders,
            hyps,
            claim: self.prop(1),
        }
    }
    pub(in crate::native_proof) fn valuation(&mut self) -> HashMap<Bid, BigInt> {
        (0..3)
            .map(|k| (self.vars[k].id, self.number() + self.below(3)))
            .collect()
    }
}
