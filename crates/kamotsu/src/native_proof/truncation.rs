//! Linear consequences of Lean's total Int.tdiv and Int.tmod. Each original
//! valuation extends by choosing the actual quotient, remainder and product.
//! Only the product of the matching quotient and divisor is abstracted.
use std::collections::BTreeSet;
use ukehi::term::{and, conj, eq, imp, infix, int, le, lt, Bid, Bv, Carrier, Op, Term};
use ukehi::{Goal, GoalBinder, Hyp};

const MAX_PAIRS: usize = 16;
const MAX_OPERAND: usize = 32;
const MAX_VISITS: usize = 32_768;
const MAX_DEPTH: usize = 128;
const LIMIT: &str = "native proof limit: truncating division";
type Result<T> = std::result::Result<T, String>;

fn neg(t: Term) -> Term {
    Term::Neg(Box::new(t))
}

fn zero(t: &Term) -> bool {
    matches!(t, Term::Int(n) if i128::try_from(n) == Ok(0))
}

// Word.tdiv_of_neg and Int.tdiv_eq_ediv_of_nonneg justify both arms,
// including negative and zero divisors. Match the dividend, divisor and
// test together before rewriting any subexpression.
fn quotient_conditional<'a>(t: &'a Term, pass: &Truncation) -> Option<(&'a Term, &'a Term)> {
    let (Term::Ite(c, yes, no) | Term::CIte(Carrier::Int, c, yes, no)) = t else {
        return None;
    };
    let Term::Infix(Op::Ge, tested, z) = &**c else {
        return None;
    };
    let Term::Infix(Op::Div, x, y) = &**yes else {
        return None;
    };
    let Term::Neg(other) = &**no else { return None };
    let Term::Infix(Op::Div, nx, divisor) = &**other else {
        return None;
    };
    let Term::Neg(original) = &**nx else {
        return None;
    };
    (zero(z)
        && pass.small_operand(x)
        && pass.small_operand(y)
        && tested == x
        && original == x
        && divisor == y)
        .then_some((x, y))
}

struct Parts {
    x: Term,
    y: Term,
    q: Term,
    r: Term,
    p: Term,
    uses_decomposition: bool,
}

struct Truncation {
    integers: BTreeSet<Bid>,
    pairs: Vec<Parts>,
    fresh: Vec<GoalBinder>,
    remaining: usize,
}

impl Truncation {
    fn visit(&mut self, depth: usize) -> Result<()> {
        if depth > MAX_DEPTH || self.remaining == 0 {
            return Err(LIMIT.into());
        }
        self.remaining -= 1;
        Ok(())
    }

    // Bound the size and type-check the operands copied into facts and
    // compared by identity. No expression with a local binder can qualify.
    fn operand(&self, t: &Term, left: &mut usize) -> bool {
        if *left == 0 {
            return false;
        }
        *left -= 1;
        match t {
            Term::Var(id) => self.integers.contains(id),
            Term::Int(n) => i128::try_from(n).is_ok(),
            Term::Neg(a) => self.operand(a, left),
            Term::Infix(Op::Add | Op::Sub, a, b) => self.operand(a, left) && self.operand(b, left),
            Term::Infix(Op::Mul, a, b)
                if matches!(**a, Term::Int(_)) || matches!(**b, Term::Int(_)) =>
            {
                self.operand(a, left) && self.operand(b, left)
            }
            _ => false,
        }
    }

    fn small_operand(&self, t: &Term) -> bool {
        let mut remaining = MAX_OPERAND;
        self.operand(t, &mut remaining)
    }

    fn fresh_int(&mut self, name: &str) -> Term {
        let bv = Bv::new(name);
        let value = bv.var();
        self.integers.insert(bv.id);
        self.fresh.push(GoalBinder {
            bv,
            carrier: Carrier::Int,
            source: "truncating division".into(),
        });
        value
    }

    fn observation(&mut self, x: &Term, y: &Term, remainder: bool) -> Result<Option<Term>> {
        if !self.small_operand(x) || !self.small_operand(y) {
            return Ok(None);
        }
        if let (Term::Int(a), Term::Int(b)) = (x, y) {
            let a = i128::try_from(a).map_err(|_| LIMIT)?;
            let b = i128::try_from(b).map_err(|_| LIMIT)?;
            let value = match (remainder, b) {
                (true, 0) => a,
                (false, 0) => 0,
                (true, -1) => 0,
                (true, _) => a.checked_rem(b).ok_or(LIMIT)?,
                (false, _) => a.checked_div(b).ok_or(LIMIT)?,
            };
            return Ok(Some(int(value)));
        }
        let index = match self
            .pairs
            .iter()
            .position(|pair| &pair.x == x && &pair.y == y)
        {
            Some(index) => index,
            None => {
                if self.pairs.len() >= MAX_PAIRS {
                    return Err(LIMIT.into());
                }
                let q = self.fresh_int("tquot");
                let r = self.fresh_int("trem");
                let p = self.fresh_int("tprod");
                self.pairs.push(Parts {
                    x: x.clone(),
                    y: y.clone(),
                    q,
                    r,
                    p,
                    uses_decomposition: false,
                });
                self.pairs.len() - 1
            }
        };
        let pair = &mut self.pairs[index];
        Ok(Some(if remainder {
            pair.uses_decomposition = true;
            pair.r.clone()
        } else {
            pair.q.clone()
        }))
    }

    fn rewrite(&mut self, t: &mut Term, depth: usize) -> Result<()> {
        self.visit(depth)?;
        if let Some((x, y)) = quotient_conditional(t, self) {
            if let Some(q) = self.observation(x, y, false)? {
                *t = q;
                return Ok(());
            }
        }
        let child = depth + 1;
        match t {
            Term::Infix(op, a, b) => {
                self.rewrite(a, child)?;
                self.rewrite(b, child)?;
                match op {
                    Op::Mul => {
                        if let Some(pair) = self.pairs.iter_mut().find(|pair| {
                            (pair.q == **a && pair.y == **b) || (pair.q == **b && pair.y == **a)
                        }) {
                            pair.uses_decomposition = true;
                            *t = pair.p.clone();
                        }
                    }
                    Op::Sub => {
                        if let Some(pair) = self
                            .pairs
                            .iter_mut()
                            .find(|pair| pair.x == **a && pair.p == **b)
                        {
                            pair.uses_decomposition = true;
                            *t = pair.r.clone();
                        }
                    }
                    _ => {}
                }
            }
            Term::App(f, args) => {
                for a in args.iter_mut() {
                    self.rewrite(a, child)?;
                }
                if let (Term::Const(op @ ("Int.tdiv" | "Int.tmod")), [x, y]) =
                    (&**f, args.as_slice())
                {
                    if let Some(v) = self.observation(x, y, *op == "Int.tmod")? {
                        *t = v;
                    }
                }
            }
            Term::Not(a) | Term::Neg(a) | Term::BNot(a) => self.rewrite(a, child)?,
            Term::Ite(c, a, b) | Term::CIte(_, c, a, b) => {
                self.rewrite(c, child)?;
                self.rewrite(a, child)?;
                self.rewrite(b, child)?;
            }
            _ => {}
        }
        Ok(())
    }

    fn facts(&self) -> Vec<Hyp> {
        let mut facts = vec![];
        for Parts {
            x,
            y,
            q,
            r,
            p,
            uses_decomposition,
        } in &self.pairs
        {
            let mut add = |term| {
                facts.push(Hyp {
                    term,
                    origin: "integer truncating division law".into(),
                })
            };
            let mut zero_case = vec![eq(q.clone(), int(0))];
            if *uses_decomposition {
                add(eq(x.clone(), infix(Op::Add, p.clone(), r.clone())));
                zero_case.push(eq(p.clone(), int(0)));
                if matches!(y, Term::Int(_)) {
                    add(eq(p.clone(), infix(Op::Mul, q.clone(), y.clone())));
                }
                add(imp(
                    lt(int(0), y.clone()),
                    and(lt(neg(y.clone()), r.clone()), lt(r.clone(), y.clone())),
                ));
                add(imp(
                    lt(y.clone(), int(0)),
                    and(lt(y.clone(), r.clone()), lt(r.clone(), neg(y.clone()))),
                ));
                add(imp(le(int(0), x.clone()), le(int(0), r.clone())));
                add(imp(le(x.clone(), int(0)), le(r.clone(), int(0))));
            }
            add(imp(eq(y.clone(), int(0)), conj(zero_case)));
        }
        facts
    }
}

// Check an exact sign premise without deriving anything from an inequality
// underneath a disjunction or negating a conjunction. A nonpositive dividend
// permits rewriting (-x)/y as -tdiv(x,y), since -x is nonnegative.
fn establishes_sign(test: &Term, x: &Term, nonnegative: bool) -> bool {
    let (positive, test) = match test {
        Term::Not(a) => (false, &**a),
        _ => (true, test),
    };
    let Term::Infix(op, a, b) = test else {
        return false;
    };
    let order = match (op, positive) {
        (Op::Ge | Op::Gt, true) | (Op::Le | Op::Lt, false) => true,
        (Op::Le | Op::Lt, true) | (Op::Ge | Op::Gt, false) => false,
        _ => return false,
    };
    (a.as_ref() == x && zero(b) && order == nonnegative)
        || (zero(a) && b.as_ref() == x && order != nonnegative)
}

impl Truncation {
    fn learn_signs(
        &self,
        test: &Term,
        mut signs: [(bool, bool); MAX_PAIRS],
    ) -> [(bool, bool); MAX_PAIRS] {
        for (pair, (nonneg, nonpos)) in self.pairs.iter().zip(&mut signs) {
            *nonneg |= establishes_sign(test, &pair.x, true);
            *nonpos |= establishes_sign(test, &pair.x, false);
        }
        signs
    }

    fn under_signs(
        &mut self,
        t: &mut Term,
        signs: [(bool, bool); MAX_PAIRS],
        depth: usize,
    ) -> Result<()> {
        self.visit(depth)?;
        if let Term::Infix(Op::Div, n, d) = t {
            for (pair, (nonneg, nonpos)) in self.pairs.iter().zip(signs) {
                if pair.y != **d {
                    continue;
                }
                if pair.x == **n && nonneg {
                    *t = pair.q.clone();
                    return Ok(());
                }
                if matches!(&**n, Term::Neg(x) if **x == pair.x) && nonpos {
                    *t = neg(pair.q.clone());
                    return Ok(());
                }
            }
        }
        let child = depth + 1;
        match t {
            Term::Infix(Op::Imp, a, b) => {
                self.under_signs(a, signs, child)?;
                // This guard is in scope only for the right-hand side.
                let local = self.learn_signs(a, signs);
                self.under_signs(b, local, child)?;
            }
            Term::Infix(_, a, b) => {
                self.under_signs(a, signs, child)?;
                self.under_signs(b, signs, child)?;
            }
            Term::App(_, args) => {
                for a in args {
                    self.under_signs(a, signs, child)?;
                }
            }
            Term::Not(a) | Term::Neg(a) | Term::BNot(a) => self.under_signs(a, signs, child)?,
            Term::Ite(c, a, b) | Term::CIte(_, c, a, b) => {
                self.under_signs(c, signs, child)?;
                self.under_signs(a, signs, child)?;
                self.under_signs(b, signs, child)?;
            }
            _ => {}
        }
        Ok(())
    }
}

pub(super) fn normalize(goal: &mut Goal) -> Result<()> {
    let mut pass = Truncation {
        integers: goal
            .binders
            .iter()
            .filter(|b| b.carrier == Carrier::Int)
            .map(|b| b.bv.id)
            .collect(),
        pairs: vec![],
        fresh: vec![],
        remaining: MAX_VISITS,
    };
    for h in &mut goal.hyps {
        pass.rewrite(&mut h.term, 0)?;
    }
    pass.rewrite(&mut goal.claim, 0)?;
    if !pass.pairs.is_empty() {
        // Every whole sign premise holds in a counterexample, irrespective of
        // its position in the context. Each pair needs just two sign bits.
        let scope = goal
            .hyps
            .iter()
            .fold([(false, false); MAX_PAIRS], |scope, h| {
                pass.learn_signs(&h.term, scope)
            });
        for h in &mut goal.hyps {
            pass.under_signs(&mut h.term, scope, 0)?;
        }
        pass.under_signs(&mut goal.claim, scope, 0)?;
    }
    goal.hyps.extend(pass.facts());
    goal.binders.extend(pass.fresh);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;
    use ukehi::term::{app, not};

    fn division(x: Term, y: Term) -> Term {
        app(Term::Const("Int.tdiv"), vec![x, y])
    }
    fn remainder(x: Term, y: Term) -> Term {
        app(Term::Const("Int.tmod"), vec![x, y])
    }
    fn model(x: &Term, y: &Term) -> Term {
        Term::Ite(
            Box::new(infix(Op::Ge, x.clone(), int(0))),
            Box::new(infix(Op::Div, x.clone(), y.clone())),
            Box::new(neg(infix(Op::Div, neg(x.clone()), y.clone()))),
        )
    }
    fn goal(vars: &[&Bv], claim: Term) -> Goal {
        Goal {
            binders: vars
                .iter()
                .map(|b| GoalBinder {
                    bv: (**b).clone(),
                    carrier: Carrier::Int,
                    source: "test".into(),
                })
                .collect(),
            hyps: vec![],
            claim,
        }
    }

    // Independent interpreter for the regenerated test terms. Rust's / and %
    // truncate; div_euclid is used only for a specification's / operator.
    fn value(t: &Term, vars: &BTreeMap<Bid, i128>) -> i128 {
        match t {
            Term::Int(n) => i128::try_from(n).unwrap(),
            Term::Var(id) => vars[id],
            Term::Neg(a) => -value(a, vars),
            Term::Not(a) => i128::from(value(a, vars) == 0),
            Term::Ite(c, a, b) => value(if value(c, vars) == 1 { a } else { b }, vars),
            Term::Infix(op, a, b) => {
                let (a, b) = (value(a, vars), value(b, vars));
                match op {
                    Op::Add => a + b,
                    Op::Sub => a - b,
                    Op::Mul => a * b,
                    Op::Div => {
                        if b == 0 {
                            0
                        } else {
                            a.div_euclid(b)
                        }
                    }
                    Op::Eq => i128::from(a == b),
                    Op::Le => i128::from(a <= b),
                    Op::Lt => i128::from(a < b),
                    Op::Ge => i128::from(a >= b),
                    Op::And => i128::from(a == 1 && b == 1),
                    Op::Imp => i128::from(a == 0 || b == 1),
                    _ => panic!("unexpected test operator {op:?}"),
                }
            }
            _ => panic!("unexpected test term {t:?}"),
        }
    }

    #[test]
    fn genuine_signed_quotient_remainder_and_product_extend_every_concrete_model() {
        let (x, y) = (Bv::new("x"), Bv::new("y"));
        let (a, b) = (x.var(), y.var());
        let conditional = model(&a, &b);
        let q = division(a.clone(), b.clone());
        let r = remainder(a.clone(), b.clone());
        let product = infix(Op::Mul, b.clone(), q.clone());
        let claim = conj(vec![
            eq(conditional.clone(), q),
            eq(infix(Op::Sub, a.clone(), product.clone()), r.clone()),
            eq(infix(Op::Add, product, r), a),
        ]);
        let mut g = goal(&[&x, &y], claim);
        normalize(&mut g).unwrap();
        assert_eq!(g.binders.len(), 5);
        for n in -18i128..=18 {
            for d in -8i128..=8 {
                let (q, r) = if d == 0 { (0, n) } else { (n / d, n % d) };
                let vars = g
                    .binders
                    .iter()
                    .zip([n, d, q, r, q * d])
                    .map(|(b, v)| (b.bv.id, v))
                    .collect();
                assert_eq!(value(&conditional, &vars), q);
                assert_eq!(value(&g.claim, &vars), 1);
                assert!(
                    g.hyps.iter().all(|h| value(&h.term, &vars) == 1),
                    "x={n}, y={d}"
                );
            }
        }
        // A wrong symbolic assertion has a genuine negative counterexample.
        let mut wrong = goal(&[&x, &y], le(int(0), remainder(x.var(), y.var())));
        normalize(&mut wrong).unwrap();
        let counter = wrong
            .binders
            .iter()
            .zip([-7, 3, -2, -1, -6])
            .map(|(b, v)| (b.bv.id, v))
            .collect();
        assert!(wrong.hyps.iter().all(|h| value(&h.term, &counter) == 1));
        assert_eq!(value(&wrong.claim, &counter), 0);
        let rows = super::super::lower::lower(&wrong).unwrap();
        assert!(!rows
            .iter()
            .all(|rs| super::super::search::refute(rs).is_some()));
    }

    #[test]
    fn each_matching_operand_and_the_nonnegative_guard_are_required() {
        let (x, y, z) = (Bv::new("x"), Bv::new("y"), Bv::new("z"));
        let exact = model(&x.var(), &y.var());
        let Term::Ite(test, yes, no) = exact.clone() else {
            unreachable!()
        };
        let wrong = [
            Term::Ite(
                Box::new(infix(Op::Ge, z.var(), int(0))),
                yes.clone(),
                no.clone(),
            ),
            Term::Ite(
                Box::new(infix(Op::Ge, x.var(), int(-1))),
                yes.clone(),
                no.clone(),
            ),
            Term::Ite(
                test.clone(),
                yes.clone(),
                Box::new(neg(infix(Op::Div, neg(x.var()), z.var()))),
            ),
            Term::Ite(
                test.clone(),
                yes.clone(),
                Box::new(neg(infix(Op::Div, neg(z.var()), y.var()))),
            ),
            Term::Ite(test, yes, Box::new(infix(Op::Div, neg(x.var()), y.var()))),
            Term::Forall(x.clone(), Carrier::Int, Box::new(eq(exact, int(0)))),
        ];
        for t in wrong {
            let original = goal(&[&x, &y, &z], t);
            let mut g = original.clone();
            normalize(&mut g).unwrap();
            assert_eq!(g, original);
        }
        let wrong_product = infix(Op::Mul, division(x.var(), y.var()), z.var());
        let mut g = goal(&[&x, &y, &z], eq(wrong_product, int(0)));
        normalize(&mut g).unwrap();
        assert_eq!(
            g.claim,
            eq(infix(Op::Mul, g.binders[3].bv.var(), z.var()), int(0))
        );
        assert!(super::super::lower::lower(&g).is_err());
    }

    #[test]
    fn euclidean_connections_are_local_to_their_sign_premises() {
        let (x, y) = (Bv::new("x"), Bv::new("y"));
        let (a, b) = (x.var(), y.var());
        let nonnegative = infix(Op::Ge, a.clone(), int(0));
        let q = division(a.clone(), b.clone());
        let eu = infix(Op::Div, a.clone(), b.clone());
        let neg_eu = neg(infix(Op::Div, neg(a.clone()), b));
        let mut g = goal(
            &[&x, &y],
            conj(vec![
                imp(nonnegative.clone(), eq(q.clone(), eu.clone())),
                imp(not(nonnegative.clone()), eq(q.clone(), neg_eu.clone())),
                eq(q.clone(), eu.clone()),
            ]),
        );
        normalize(&mut g).unwrap();
        let v = g.binders[2].bv.var();
        assert_eq!(
            g.claim,
            conj(vec![
                imp(nonnegative.clone(), eq(v.clone(), v.clone())),
                imp(not(nonnegative), eq(v.clone(), neg(neg(v.clone())))),
                eq(v, eu),
            ])
        );
        assert!(super::super::lower::lower(&g).is_err());
    }

    #[test]
    fn zero_divisor_and_unrepresentable_literal_quotient_fail_safely() {
        for (n, d, q, r) in [
            (-7, 3, -2, -1),
            (7, -3, -2, 1),
            (-7, -3, 2, -1),
            (-7, 0, 0, -7),
            (0, 0, 0, 0),
        ] {
            let mut g = goal(
                &[],
                and(
                    eq(division(int(n), int(d)), int(q)),
                    eq(remainder(int(n), int(d)), int(r)),
                ),
            );
            normalize(&mut g).unwrap();
            assert!(g.hyps.is_empty());
            assert_eq!(value(&g.claim, &BTreeMap::new()), 1);
        }
        let mut g = goal(&[], eq(division(int(i128::MIN), int(-1)), int(i128::MIN)));
        assert!(normalize(&mut g).is_err());
        let (x, y) = (Bv::new("x"), Bv::new("y"));
        let mut too_many = goal(
            &[&x, &y],
            conj(
                (0..=MAX_PAIRS)
                    .map(|i| eq(division(infix(Op::Add, x.var(), int(i)), y.var()), int(0)))
                    .collect(),
            ),
        );
        assert!(normalize(&mut too_many).is_err());
    }
}
