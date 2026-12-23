//! Exact evaluation of closed subterms over the mathematical integers. Only a term whose
//! operands are canonical values is replaced, by the value it has in the logic, so every
//! valuation gives the goal the same truth value before and after.
//!
//! Specification division is Euclidean, `Int.tdiv` and `Int.tmod` truncate toward zero, and a
//! zero divisor is never evaluated. A bitwise operation is evaluated only at a width whose
//! two's-complement range contains both operands, where it agrees with the operation on
//! unbounded integers. A list read needs an index in range. A call is replaced only when the
//! admitted declaration (with its domain guard and defaults) reduces to a value at these
//! arguments. Anything else, and any result past a limit, stays in the goal unchanged.
use super::{variables, LIMIT, R};
use num_bigint::{BigInt, Sign};
use std::collections::{BTreeMap, BTreeSet, HashSet};
use ukehi::term::{not, Bid, Op, Pat, Term};
use ukehi::DefinitionBodies;

/// Covers the product of four 16,384-bit operands.
pub(super) const MAX_BITS: u64 = 65_536;
const MAX_VISITS: usize = 1 << 18;
const MAX_CALL_VISITS: usize = 1 << 15;
const MAX_DEPTH: usize = 192;

pub(super) struct Exact<'a> {
    definitions: &'a DefinitionBodies,
    visits: usize,
    /// Calls that did not reduce to a value, so that a repeated occurrence costs nothing.
    stuck: HashSet<Term>,
}

/// Whether a term is built from literals by constructors alone.
fn value(t: &Term) -> bool {
    match t {
        Term::Int(_)
        | Term::True
        | Term::False
        | Term::BTrue
        | Term::BFalse
        | Term::Unit
        | Term::NoneLit(_)
        | Term::Ctor { .. } => true,
        Term::ListLit(_, items) => items.iter().all(value),
        Term::StructLit(_, fields) => fields.iter().all(|(_, v)| value(v)),
        Term::App(f, args) => {
            matches!((f.as_ref(), args.as_slice()), (Term::Const("some"), [x]) if value(x))
        }
        _ => false,
    }
}

/// Equality of two values of one carrier. Constructors are injective and disjoint.
fn equal(a: &Term, b: &Term) -> Option<bool> {
    let all = |mut pairs: Vec<(&Term, &Term)>| {
        let mut same = true;
        while let Some((a, b)) = pairs.pop() {
            same &= equal(a, b)?;
        }
        Some(same)
    };
    match (a, b) {
        (Term::Int(x), Term::Int(y)) => Some(x == y),
        (Term::True | Term::False, Term::True | Term::False)
        | (Term::BTrue | Term::BFalse, Term::BTrue | Term::BFalse)
        | (Term::Unit, Term::Unit) => Some(a == b),
        (
            Term::Ctor {
                module: m,
                ty: t,
                variant: x,
            },
            Term::Ctor {
                module: n,
                ty: u,
                variant: y,
            },
        ) if (m, t) == (n, u) => Some(x == y),
        (Term::ListLit(c, xs), Term::ListLit(d, ys)) if c == d => {
            if xs.len() != ys.len() {
                return Some(false);
            }
            all(xs.iter().zip(ys).collect())
        }
        (Term::StructLit(c, xs), Term::StructLit(d, ys))
            if c == d
                && xs.len() == ys.len()
                && xs.iter().zip(ys).all(|((f, _), (g, _))| f == g) =>
        {
            all(xs.iter().zip(ys).map(|((_, x), (_, y))| (x, y)).collect())
        }
        (Term::NoneLit(c), Term::NoneLit(d)) if c == d => Some(true),
        (Term::NoneLit(_), Term::App(..)) | (Term::App(..), Term::NoneLit(_)) => Some(false),
        (Term::App(f, x), Term::App(g, y)) if f == g && x.len() == 1 && y.len() == 1 => {
            equal(&x[0], &y[0])
        }
        _ => None,
    }
}

/// A closed `Nat` width: a literal, or the `toNat` of an evaluated integer.
fn natural(t: &Term) -> Option<BigInt> {
    match t {
        Term::Nat(n) if n.sign() != Sign::Minus => Some(n.clone()),
        Term::Proj(e, name) if name == "toNat" => match e.as_ref() {
            Term::Int(n) if n.sign() == Sign::Minus => Some(BigInt::from(0)),
            Term::Int(n) => Some(n.clone()),
            _ => None,
        },
        _ => None,
    }
}

/// `Makoto.band`, `bor` or `bxor` on operands that the width represents exactly. A signed
/// `w`-bit word holds `x` when `x` has fewer than `w` magnitude bits. An unsigned one holds
/// a nonnegative `x` of at most `w` bits. The result then needs no more bits than the
/// operands, so reading it back gives the unbounded two's-complement result.
fn bitwise(op: &str, width: &BigInt, signed: bool, x: &BigInt, y: &BigInt) -> Option<BigInt> {
    let fits = |n: &BigInt| {
        if signed {
            BigInt::from(n.bits()) < *width
        } else {
            n.sign() != Sign::Minus && BigInt::from(n.bits()) <= *width
        }
    };
    if !fits(x) || !fits(y) {
        return None;
    }
    match op {
        "Makoto.band" => Some(x & y),
        "Makoto.bor" => Some(x | y),
        "Makoto.bxor" => Some(x ^ y),
        _ => None,
    }
}

fn prop(b: bool) -> Term {
    if b {
        Term::True
    } else {
        Term::False
    }
}

/// Integer division of the logic at a nonzero divisor.
pub(super) fn euclid(x: &BigInt, y: &BigInt) -> (BigInt, BigInt) {
    let (mut q, mut r) = (x / y, x % y);
    if r.sign() == Sign::Minus {
        if y.sign() == Sign::Minus {
            q += 1;
            r -= y;
        } else {
            q -= 1;
            r += y;
        }
    }
    (q, r)
}

fn operation(op: Op, x: &BigInt, y: &BigInt) -> Option<Term> {
    if op == Op::Mul && x.bits() + y.bits() > MAX_BITS {
        return None;
    }
    let zero = y.sign() == Sign::NoSign;
    let value = match op {
        Op::Add => Term::Int(x + y),
        Op::Sub => Term::Int(x - y),
        Op::Mul => Term::Int(x * y),
        Op::Div if !zero => Term::Int(euclid(x, y).0),
        Op::Mod if !zero => Term::Int(euclid(x, y).1),
        Op::Eq => prop(x == y),
        Op::Ne => prop(x != y),
        Op::Lt => prop(x < y),
        Op::Le => prop(x <= y),
        Op::Gt => prop(x > y),
        Op::Ge => prop(x >= y),
        _ => return None,
    };
    (!matches!(&value, Term::Int(n) if n.bits() > MAX_BITS)).then_some(value)
}

impl<'a> Exact<'a> {
    pub fn new(definitions: &'a DefinitionBodies) -> Self {
        Self {
            definitions,
            visits: MAX_VISITS,
            stuck: HashSet::new(),
        }
    }

    pub fn fold(&mut self, t: Term) -> R<Term> {
        self.visit(t, &BTreeMap::new(), 0)
    }

    /// `env` gives the values of the arguments of an enclosing call or `let`.
    fn visit(&mut self, t: Term, env: &BTreeMap<Bid, Term>, depth: usize) -> R<Term> {
        if depth > MAX_DEPTH {
            return Err(LIMIT.into());
        }
        self.visits = self.visits.checked_sub(1).ok_or(LIMIT)?;
        let n = depth + 1;
        let boxed = |s: &mut Self, t: Box<Term>| s.visit(*t, env, n).map(Box::new);
        Ok(match t {
            Term::Var(id) => env.get(&id).cloned().unwrap_or(Term::Var(id)),
            Term::Infix(op @ (Op::And | Op::Or | Op::Imp | Op::Iff), a, b) => {
                let a = self.visit(*a, env, n)?;
                match (op, &a) {
                    (Op::And, Term::False) => return Ok(Term::False),
                    (Op::Or, Term::True) | (Op::Imp, Term::False) => return Ok(Term::True),
                    _ => {}
                }
                let b = self.visit(*b, env, n)?;
                match (op, &a, &b) {
                    (Op::And | Op::Imp | Op::Iff, Term::True, _) | (Op::Or, Term::False, _) => b,
                    (Op::And | Op::Iff, _, Term::True) | (Op::Or, _, Term::False) => a,
                    (Op::And, _, Term::False) => Term::False,
                    (Op::Or | Op::Imp, _, Term::True) => Term::True,
                    (Op::Imp | Op::Iff, _, Term::False) => self.negate(a),
                    (Op::Iff, Term::False, _) => self.negate(b),
                    _ => Term::Infix(op, Box::new(a), Box::new(b)),
                }
            }
            Term::Infix(op, a, b) => {
                let (a, b) = (self.visit(*a, env, n)?, self.visit(*b, env, n)?);
                let value = match (&a, &b) {
                    (Term::Int(x), Term::Int(y)) => operation(op, x, y),
                    _ if matches!(op, Op::Eq | Op::Ne) && value(&a) && value(&b) => {
                        equal(&a, &b).map(|same| prop(same == (op == Op::Eq)))
                    }
                    _ => None,
                };
                value.unwrap_or_else(|| Term::Infix(op, Box::new(a), Box::new(b)))
            }
            Term::Not(a) => {
                let a = self.visit(*a, env, n)?;
                self.negate(a)
            }
            Term::Neg(a) => match self.visit(*a, env, n)? {
                Term::Int(x) => Term::Int(-x),
                a => Term::Neg(Box::new(a)),
            },
            Term::BNot(a) => match self.visit(*a, env, n)? {
                Term::BTrue => Term::BFalse,
                Term::BFalse => Term::BTrue,
                a => Term::BNot(Box::new(a)),
            },
            Term::Ite(c, a, b) => match self.visit(*c, env, n)? {
                Term::True => self.visit(*a, env, n)?,
                Term::False => self.visit(*b, env, n)?,
                c => {
                    let a = boxed(self, a)?;
                    Term::Ite(Box::new(c), a, boxed(self, b)?)
                }
            },
            Term::CIte(k, c, a, b) => match self.visit(*c, env, n)? {
                Term::True => self.visit(*a, env, n)?,
                Term::False => self.visit(*b, env, n)?,
                c => {
                    let a = boxed(self, a)?;
                    Term::CIte(k, Box::new(c), a, boxed(self, b)?)
                }
            },
            // The arms of an evaluated dependent conditional may still name the proof witness.
            Term::Dite(w, c, a, b) => {
                let c = self.visit(*c, env, n)?;
                if let Some(arm) = arm(&w.id, &c, &a, &b) {
                    return self.visit(arm, env, n);
                }
                let a = boxed(self, a)?;
                Term::Dite(w, Box::new(c), a, boxed(self, b)?)
            }
            Term::CDite(k, w, c, a, b) => {
                let c = self.visit(*c, env, n)?;
                if let Some(arm) = arm(&w.id, &c, &a, &b) {
                    return self.visit(arm, env, n);
                }
                let a = boxed(self, a)?;
                Term::CDite(k, w, Box::new(c), a, boxed(self, b)?)
            }
            Term::Let(b, c, v, body) => {
                let v = self.visit(*v, env, n)?;
                if value(&v) {
                    let mut env = env.clone();
                    env.insert(b.id, v);
                    return self.visit(*body, &env, n);
                }
                Term::Let(b, c, Box::new(v), boxed(self, body)?)
            }
            Term::App(f, args) => {
                let args = args
                    .into_iter()
                    .map(|a| self.visit(a, env, n))
                    .collect::<R<Vec<_>>>()?;
                self.application(*f, args, env, n)?
            }
            Term::Forall(b, c, body) => match self.visit(*body, env, n)? {
                Term::True => Term::True,
                body => Term::Forall(b, c, Box::new(body)),
            },
            Term::Exists(b, c, body) => Term::Exists(b, c, boxed(self, body)?),
            Term::Match(s, arms) => {
                let s = self.visit(*s, env, n)?;
                if value(&s) {
                    if let Some((body, bound)) = selected(&s, &arms) {
                        let mut env = env.clone();
                        env.extend(bound);
                        return self.visit(body, &env, n);
                    }
                }
                let arms = arms
                    .into_iter()
                    .map(|(p, body)| Ok((p, self.visit(body, env, n)?)))
                    .collect::<R<Vec<_>>>()?;
                Term::Match(Box::new(s), arms)
            }
            Term::Proj(e, name) => match self.visit(*e, env, n)? {
                Term::StructLit(c, fields) => match fields.iter().find(|(field, _)| *field == name)
                {
                    Some((_, value)) => value.clone(),
                    None => Term::Proj(Box::new(Term::StructLit(c, fields)), name),
                },
                e => Term::Proj(Box::new(e), name),
            },
            Term::StructLit(c, fields) => Term::StructLit(
                c,
                fields
                    .into_iter()
                    .map(|(f, v)| Ok((f, self.visit(v, env, n)?)))
                    .collect::<R<Vec<_>>>()?,
            ),
            Term::StructUpdate(e, name, v) => {
                let e = boxed(self, e)?;
                Term::StructUpdate(e, name, boxed(self, v)?)
            }
            Term::ListLit(c, items) => Term::ListLit(
                c,
                items
                    .into_iter()
                    .map(|a| self.visit(a, env, n))
                    .collect::<R<Vec<_>>>()?,
            ),
            leaf @ (Term::Const(_)
            | Term::Hole
            | Term::Ctor { .. }
            | Term::SpecFn { .. }
            | Term::Int(_)
            | Term::Nat(_)
            | Term::True
            | Term::False
            | Term::BTrue
            | Term::BFalse
            | Term::Unit
            | Term::Type(_)
            | Term::NoneLit(_)) => leaf,
        })
    }

    fn negate(&self, t: Term) -> Term {
        match t {
            Term::True => Term::False,
            Term::False => Term::True,
            t => not(t),
        }
    }

    fn application(
        &mut self,
        f: Term,
        args: Vec<Term>,
        env: &BTreeMap<Bid, Term>,
        depth: usize,
    ) -> R<Term> {
        let result = match (&f, args.as_slice()) {
            (Term::Const("decide" | "Makoto.toBool"), [Term::True]) => Some(Term::BTrue),
            (Term::Const("decide" | "Makoto.toBool"), [Term::False]) => Some(Term::BFalse),
            (Term::Const("Int.tdiv"), [Term::Int(x), Term::Int(y)]) if y.sign() != Sign::NoSign => {
                Some(Term::Int(x / y))
            }
            (Term::Const("Int.tmod"), [Term::Int(x), Term::Int(y)]) if y.sign() != Sign::NoSign => {
                Some(Term::Int(x % y))
            }
            (Term::Const("Makoto.pow2"), [Term::Int(k)]) => match u64::try_from(k) {
                Ok(k) if k < MAX_BITS => Some(Term::Int(BigInt::from(1) << k as usize)),
                Ok(_) => None,
                Err(_) => (k.sign() == Sign::Minus).then(|| Term::Int(1.into())),
            },
            (
                Term::Const(op @ ("Makoto.band" | "Makoto.bor" | "Makoto.bxor")),
                [width, sign @ (Term::BTrue | Term::BFalse), Term::Int(x), Term::Int(y)],
            ) => natural(width)
                .and_then(|w| bitwise(op, &w, *sign == Term::BTrue, x, y))
                .map(Term::Int),
            (Term::Const("Makoto.Seq.len"), [Term::ListLit(_, items)]) => {
                Some(Term::Int(items.len().into()))
            }
            (Term::Const("Makoto.Seq.get"), [Term::ListLit(_, items), Term::Int(i)]) => {
                usize::try_from(i).ok().and_then(|i| items.get(i)).cloned()
            }
            (Term::Const("Makoto.Seq.update"), [Term::ListLit(c, items), Term::Int(i), v]) => {
                usize::try_from(i)
                    .ok()
                    .filter(|i| *i < items.len())
                    .map(|i| {
                        let mut items = items.clone();
                        items[i] = v.clone();
                        Term::ListLit(c.clone(), items)
                    })
            }
            (Term::SpecFn { module, name }, _) if args.iter().all(value) => {
                let (module, name) = (module.clone(), name.clone());
                return Ok(self.call(&module, &name, args, depth));
            }
            _ => None,
        };
        Ok(match result {
            Some(v) => v,
            None => Term::App(Box::new(self.visit(f, env, depth)?), args),
        })
    }

    /// The value of an admitted declaration at closed arguments, or the call itself.
    fn call(&mut self, module: &str, name: &str, args: Vec<Term>, depth: usize) -> Term {
        let call = Term::App(
            Box::new(Term::SpecFn {
                module: module.into(),
                name: name.into(),
            }),
            args.clone(),
        );
        if self.stuck.contains(&call) {
            return call;
        }
        if let Some((params, _, body)) = self.definitions.admitted_equation(module, name) {
            if params.len() == args.len() {
                let env = params.iter().map(|(id, _)| *id).zip(args).collect();
                let body = body.clone();
                // A failed evaluation returns the part of its allowance it did not use.
                let allowance = self.visits.min(MAX_CALL_VISITS);
                let reserve = self.visits - allowance;
                self.visits = allowance;
                let result = self.visit(body, &env, depth + 1);
                self.visits += reserve;
                if let Ok(v) = result {
                    if value(&v) {
                        return v;
                    }
                }
            }
        }
        self.stuck.insert(call.clone());
        call
    }
}

fn arm(witness: &Bid, condition: &Term, yes: &Term, no: &Term) -> Option<Term> {
    let arm = match condition {
        Term::True => yes,
        Term::False => no,
        _ => return None,
    };
    let mut seen = BTreeSet::new();
    variables(arm, &mut seen);
    (!seen.contains(witness)).then(|| arm.clone())
}

/// The first arm that matches an option or a payload-free constructor, and the payload.
fn selected(s: &Term, arms: &[(Pat, Term)]) -> Option<(Term, Option<(Bid, Term)>)> {
    let payload = match s {
        Term::App(_, args) => args.first(),
        Term::NoneLit(_) | Term::Ctor { .. } => None,
        _ => return None,
    };
    for (p, body) in arms {
        let bound = match (p, s, payload) {
            (Pat::Wild, ..) | (Pat::None, Term::NoneLit(_), _) | (Pat::Some(None), _, Some(_)) => {
                None
            }
            (Pat::Some(Some(b)), _, Some(x)) => Some((b.id, x.clone())),
            (
                Pat::Ctor {
                    module,
                    ty,
                    variant,
                },
                Term::Ctor {
                    module: m,
                    ty: t,
                    variant: v,
                },
                _,
            ) if (module, ty, variant) == (m, t, v) => None,
            _ => continue,
        };
        return Some((body.clone(), bound));
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use ukehi::term::{app, app1, eq, infix, int, Carrier};

    fn fold(t: Term) -> Term {
        Exact::new(&DefinitionBodies::default()).fold(t).unwrap()
    }

    #[test]
    fn division_rounds_as_the_logic_does_for_every_sign() {
        for k in [BigInt::from(1), BigInt::from(1) << 16_384usize] {
            for (x, y, euclidean, truncated) in [
                (7, 3, (2, 1), (2, 1)),
                (-7, 3, (-3, 2), (-2, -1)),
                (7, -3, (-2, 1), (-2, 1)),
                (-7, -3, (3, 2), (2, -1)),
                (-6, 3, (-2, 0), (-2, 0)),
                (-6, -3, (2, 0), (2, 0)),
            ] {
                let (a, b) = (int(&k * x), int(&k * y));
                assert_eq!(fold(infix(Op::Div, a.clone(), b.clone())), int(euclidean.0));
                assert_eq!(
                    fold(infix(Op::Mod, a.clone(), b.clone())),
                    int(&k * euclidean.1)
                );
                let call = |f| app(Term::Const(f), vec![a.clone(), b.clone()]);
                assert_eq!(fold(call("Int.tdiv")), int(truncated.0));
                assert_eq!(fold(call("Int.tmod")), int(&k * truncated.1));
            }
        }
        for t in [
            infix(Op::Div, int(7), int(0)),
            infix(Op::Mod, int(7), int(0)),
            app(Term::Const("Int.tdiv"), vec![int(7), int(0)]),
            app(Term::Const("Int.tmod"), vec![int(7), int(0)]),
        ] {
            assert_eq!(fold(t.clone()), t);
        }
    }

    #[test]
    fn only_decided_connectives_and_conditionals_are_reduced() {
        let p = ukehi::term::Bv::new("p").var();
        let truth = infix(Op::Lt, int(1), int(2));
        let falsity = infix(Op::Lt, int(2), int(1));
        for (op, a, b, expected) in [
            (Op::And, truth.clone(), p.clone(), p.clone()),
            (Op::And, p.clone(), falsity.clone(), Term::False),
            (Op::Or, falsity.clone(), p.clone(), p.clone()),
            (Op::Or, p.clone(), truth.clone(), Term::True),
            (Op::Imp, falsity.clone(), p.clone(), Term::True),
            (Op::Imp, truth.clone(), p.clone(), p.clone()),
            (Op::Imp, p.clone(), falsity.clone(), not(p.clone())),
            (Op::Iff, p.clone(), falsity.clone(), not(p.clone())),
            (Op::Iff, falsity.clone(), p.clone(), not(p.clone())),
            (Op::Iff, truth.clone(), p.clone(), p.clone()),
        ] {
            assert_eq!(fold(infix(op, a, b)), expected);
        }
        let choice = |c: Term| {
            Term::CIte(
                Carrier::Int,
                Box::new(c),
                Box::new(int(1)),
                Box::new(int(2)),
            )
        };
        assert_eq!(fold(choice(falsity)), int(2));
        assert_eq!(fold(choice(p.clone())), choice(p));
    }

    #[test]
    fn values_inside_records_lists_and_booleans_are_compared_exactly() {
        let big = BigInt::from(1) << 200usize;
        let carrier = Carrier::Named {
            module: "m".into(),
            name: "Point".into(),
        };
        let point = |x: BigInt, flag| {
            Term::StructLit(
                carrier.clone(),
                vec![("x".into(), int(x)), ("on".into(), flag)],
            )
        };
        let list =
            |xs: &[BigInt]| Term::ListLit(Carrier::Int, xs.iter().cloned().map(int).collect());
        let proj = |t, f: &str| Term::Proj(Box::new(t), f.into());
        let p = point(big.clone(), Term::BTrue);
        assert_eq!(fold(eq(proj(p.clone(), "x"), int(big.clone()))), Term::True);
        assert_eq!(fold(eq(proj(p.clone(), "x"), int(&big + 1))), Term::False);
        assert_eq!(fold(eq(proj(p.clone(), "on"), Term::BTrue)), Term::True);
        assert_eq!(fold(eq(proj(p.clone(), "on"), Term::BFalse)), Term::False);
        assert_eq!(
            fold(eq(p.clone(), point(&big + 1, Term::BTrue))),
            Term::False
        );
        assert_eq!(
            fold(eq(p.clone(), point(big.clone(), Term::BTrue))),
            Term::True
        );
        let missing = eq(proj(p, "y"), int(0));
        assert_eq!(fold(missing.clone()), missing);

        let xs = list(&[big.clone(), -big.clone()]);
        let get = |i: i64| app(Term::Const("Makoto.Seq.get"), vec![xs.clone(), int(i)]);
        assert_eq!(fold(eq(get(1), int(-big.clone()))), Term::True);
        assert_eq!(fold(eq(get(0), int(-big.clone()))), Term::False);
        for i in [-1, 2] {
            assert_eq!(fold(get(i)), get(i));
        }
        assert_eq!(fold(eq(xs.clone(), list(&[big.clone()]))), Term::False);
        assert_eq!(fold(eq(app1("Makoto.Seq.len", xs), int(2))), Term::True);
    }

    #[test]
    fn bitwise_operations_need_a_width_that_holds_both_operands() {
        let k = BigInt::from(1) << 300usize;
        let toy = |n: BigInt| Term::Proj(Box::new(int(n)), "toNat".into());
        for (a, b) in [(6, 3), (-6, 3), (6, -3), (-6, -3)] {
            let (x, y) = (&k * a + 5, &k * b + 9);
            // The width of the arbitrary-precision operators: (a * a + b * b + 1).toNat.
            let square = |n: &BigInt| infix(Op::Mul, int(n.clone()), int(n.clone()));
            let width = Term::Proj(
                Box::new(infix(
                    Op::Add,
                    infix(Op::Add, square(&x), square(&y)),
                    int(1),
                )),
                "toNat".into(),
            );
            for (op, value) in [
                ("Makoto.band", &x & &y),
                ("Makoto.bor", &x | &y),
                ("Makoto.bxor", &x ^ &y),
            ] {
                let t =
                    |w: Term, s| app(Term::Const(op), vec![w, s, int(x.clone()), int(y.clone())]);
                assert_eq!(fold(t(width.clone(), Term::BTrue)), int(value.clone()));
                assert_eq!(
                    fold(eq(t(width.clone(), Term::BTrue), int(value + 1))),
                    Term::False
                );
                let bits = x.bits().max(y.bits());
                assert!(matches!(
                    fold(t(toy((bits + 1).into()), Term::BTrue)),
                    Term::Int(_)
                ));
                assert!(!matches!(
                    fold(t(toy(bits.into()), Term::BTrue)),
                    Term::Int(_)
                ));
                let unsigned = matches!(fold(t(toy(bits.into()), Term::BFalse)), Term::Int(_));
                assert_eq!(unsigned, a > 0 && b > 0);
            }
        }
        let pow = |k: BigInt| app1("Makoto.pow2", int(k));
        assert_eq!(fold(pow(300.into())), int(k));
        assert_eq!(fold(pow((-3).into())), int(1));
        assert_eq!(fold(pow(MAX_BITS.into())), pow(MAX_BITS.into()));
        assert_eq!(
            fold(pow(BigInt::from(1) << 80usize)),
            pow(BigInt::from(1) << 80usize)
        );
    }

    #[test]
    fn a_result_past_the_bit_limit_stays_symbolic() {
        let half = int(BigInt::from(1) << (MAX_BITS / 2 - 1) as usize);
        assert!(matches!(
            fold(infix(Op::Mul, half.clone(), half.clone())),
            Term::Int(_)
        ));
        let wide = int(BigInt::from(1) << (MAX_BITS / 2) as usize);
        let product = infix(Op::Mul, wide.clone(), wide);
        assert_eq!(fold(product.clone()), product);
    }
}
