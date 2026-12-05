//! Evaluate a mathematical integer declaration on inclusive intervals. Both
//! possible return paths contribute to the hull. Each recursive call evaluates
//! the admitted declaration again on its full argument intervals. Exhaustion
//! leaves the caller without a bound.
use super::{Bodies, Body};
use crate::term::{Bid, Carrier, Op, Term};
use std::collections::{BTreeMap, HashMap};
type Span = (i128, i128);
type Env = BTreeMap<Bid, Span>;
type Key<'a> = (&'a str, &'a str, Vec<Span>);

struct Evaluator<'a> {
    bodies: &'a Bodies,
    fuel: usize,
    cache: HashMap<Key<'a>, Span>,
}

pub(super) fn arithmetic(op: Op, a: Span, b: Span) -> Option<Span> {
    let ((l, h), (u, v)) = (a, b);
    Some(match op {
        Op::Add => (l.checked_add(u)?, h.checked_add(v)?),
        Op::Sub => (l.checked_sub(v)?, h.checked_sub(u)?),
        Op::Mul | Op::Div => {
            if op == Op::Div && u <= 0 {
                return None;
            }
            let calc = |x: i128, y: i128| {
                if op == Op::Mul {
                    x.checked_mul(y)
                } else {
                    x.checked_div_euclid(y)
                }
            };
            let pts = [calc(l, u)?, calc(l, v)?, calc(h, u)?, calc(h, v)?];
            (*pts.iter().min()?, *pts.iter().max()?)
        }
        Op::Mod if u > 0 => {
            if l == h && u == v {
                let n = l.rem_euclid(u);
                (n, n)
            } else if l >= 0 && h < u {
                (l, h)
            } else {
                (0, v - 1)
            }
        }
        _ => return None,
    })
}

// Strengthen a branch environment only from a direct test on this variable.
// A contradictory assumption may keep the old interval; this forgets a fact.
fn narrow(t: &Term, yes: bool, e: &mut Env) {
    if let Term::Not(p) = t {
        narrow(p, !yes, e);
        return;
    }
    let Term::Infix(op, a, b) = t else {
        return;
    };
    if (*op == Op::And && yes) || (*op == Op::Or && !yes) {
        narrow(a, yes, e);
        narrow(b, yes, e);
        return;
    }
    let (id, n, op) = match (a.as_ref(), b.as_ref()) {
        (Term::Var(id), Term::Int(n)) => (id, n, *op),
        (Term::Int(n), Term::Var(id)) => (
            id,
            n,
            match op {
                Op::Lt => Op::Gt,
                Op::Gt => Op::Lt,
                Op::Le => Op::Ge,
                Op::Ge => Op::Le,
                op => *op,
            },
        ),
        _ => return,
    };
    let (Some(&(l, h)), Ok(n)) = (e.get(id), i128::try_from(n)) else {
        return;
    };
    let next = match (op, yes) {
        (Op::Eq, true) | (Op::Ne, false) => (l.max(n), h.min(n)),
        (Op::Le, true) | (Op::Gt, false) => (l, h.min(n)),
        (Op::Ge, true) | (Op::Lt, false) => (l.max(n), h),
        (Op::Lt, true) | (Op::Ge, false) => (l, h.min(n.saturating_sub(1))),
        (Op::Gt, true) | (Op::Le, false) => (l.max(n.saturating_add(1)), h),
        (Op::Eq, false) | (Op::Ne, true) if l == n => (l.saturating_add(1), h),
        (Op::Eq, false) | (Op::Ne, true) if h == n => (l, h.saturating_sub(1)),
        _ => return,
    };
    if next.0 <= next.1 {
        e.insert(*id, next);
    }
}

impl<'a> Evaluator<'a> {
    fn tick(&mut self, d: usize) -> Option<()> {
        if d > 100 {
            return None;
        }
        self.fuel = self.fuel.checked_sub(1)?;
        Some(())
    }
    // Some(true/false) means all values in this environment have that result.
    fn truth(&mut self, t: &Term, e: &Env, d: usize) -> Option<bool> {
        self.tick(d)?;
        match t {
            Term::True => Some(true),
            Term::False => Some(false),
            Term::Not(p) => Some(!self.truth(p, e, d + 1)?),
            Term::Infix(op @ (Op::And | Op::Or | Op::Imp), a, b) => {
                let a = self.truth(a, e, d + 1);
                let b = self.truth(b, e, d + 1);
                match op {
                    Op::And if a == Some(false) || b == Some(false) => Some(false),
                    Op::Or if a == Some(true) || b == Some(true) => Some(true),
                    Op::Imp if a == Some(false) || b == Some(true) => Some(true),
                    Op::And => Some(a? && b?),
                    Op::Or => Some(a? || b?),
                    _ => Some(!a? || b?),
                }
            }
            Term::Infix(op, a, b) => {
                let ((l, h), (u, v)) = (self.value(a, e, d + 1)?, self.value(b, e, d + 1)?);
                let (yes, no) = match op {
                    Op::Le => (h <= u, l > v),
                    Op::Lt => (h < u, l >= v),
                    Op::Ge => (l >= v, h < u),
                    Op::Gt => (l > v, h <= u),
                    Op::Eq => (l == h && h == u && u == v, h < u || v < l),
                    Op::Ne => (h < u || v < l, l == h && h == u && u == v),
                    _ => return None,
                };
                if yes {
                    Some(true)
                } else if no {
                    Some(false)
                } else {
                    None
                }
            }
            _ => None,
        }
    }
    fn value(&mut self, t: &Term, e: &Env, d: usize) -> Option<Span> {
        self.tick(d)?;
        match t {
            Term::Int(v) => {
                let n = i128::try_from(v).ok()?;
                Some((n, n))
            }
            Term::Var(id) => e.get(id).copied(),
            Term::Neg(x) => {
                let (l, h) = self.value(x, e, d + 1)?;
                Some((h.checked_neg()?, l.checked_neg()?))
            }
            Term::Infix(op, a, b) => {
                arithmetic(*op, self.value(a, e, d + 1)?, self.value(b, e, d + 1)?)
            }
            Term::Ite(c, a, b)
            | Term::CIte(Carrier::Int, c, a, b)
            | Term::Dite(_, c, a, b)
            | Term::CDite(Carrier::Int, _, c, a, b) => {
                let test = self.truth(c, e, d + 1);
                let mut branch = |yes: bool, body: &Term| {
                    let mut path = e.clone();
                    narrow(c, yes, &mut path);
                    self.value(body, &path, d + 1)
                };
                if let Some(yes) = test {
                    branch(yes, if yes { a } else { b })
                } else {
                    let a = branch(true, a)?;
                    let b = branch(false, b)?;
                    Some((a.0.min(b.0), a.1.max(b.1)))
                }
            }
            Term::Let(v, Carrier::Int, r, body) => {
                let mut env = e.clone();
                let val = self.value(r, e, d + 1)?;
                if env.insert(v.id, val).is_some() {
                    return None;
                }
                self.value(body, &env, d + 1)
            }
            Term::App(f, args) => {
                let Term::SpecFn { module, name } = f.as_ref() else {
                    return None;
                };
                let args = args
                    .iter()
                    .map(|x| self.value(x, e, d + 1))
                    .collect::<Option<Vec<_>>>()?;
                self.call(module, name, args, d + 1)
            }
            Term::SpecFn { module, name } => self.call(module, name, vec![], d + 1),
            _ => None,
        }
    }
    fn call(&mut self, m: &str, n: &str, args: Vec<Span>, d: usize) -> Option<Span> {
        self.tick(d)?;
        let (m, defs) = self.bodies.0.get_key_value(m)?;
        let (
            n,
            Body {
                params,
                result,
                term,
            },
        ) = defs.get_key_value(n)?;
        if *result != Carrier::Int
            || args.len() != params.len()
            || params.iter().any(|(_, c)| *c != Carrier::Int)
        {
            return None;
        }
        let key = (m.as_str(), n.as_str(), args);
        if let Some(v) = self.cache.get(&key) {
            return Some(*v);
        }
        let env = params
            .iter()
            .map(|(id, _)| *id)
            .zip(key.2.iter().copied())
            .collect();
        let value = self.value(term, &env, d + 1)?;
        if self.cache.len() < 384 {
            self.cache.insert(key, value);
        }
        Some(value)
    }
}
pub(super) fn evaluate(b: &Bodies, m: &str, n: &str, args: Vec<Span>) -> Option<Span> {
    if args.len() > 8 || args.iter().any(|(l, h)| l > h) {
        return None;
    }
    Evaluator {
        bodies: b,
        cache: HashMap::new(),
        fuel: 2048,
    }
    .call(m, n, args, 0)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::term::{app, infix, int, lt, Bv};
    #[test]
    fn checks_the_actual_recurrence_and_guard_default_on_every_path() {
        let x = Bv::new("x");
        let f = Term::SpecFn {
            module: "d".into(),
            name: "digits".into(),
        };
        let next = app(f, vec![infix(Op::Div, x.var(), int(128))]);
        let mk = |step, default| Body {
            result: Carrier::Int,
            params: vec![(x.id, Carrier::Int)],
            term: Term::Ite(
                Box::new(lt(x.var(), int(0))),
                Box::new(int(default)),
                Box::new(Term::Ite(
                    Box::new(lt(x.var(), int(128))),
                    Box::new(int(1)),
                    Box::new(infix(Op::Add, int(step), next.clone())),
                )),
            ),
        };
        let mut bs = Bodies::default();
        let table = bs.0.entry("d".into()).or_default();
        table.insert("digits".into(), mk(1, -11));
        assert_eq!(
            evaluate(&bs, "d", "digits", vec![(0, u64::MAX as i128)]),
            Some((1, 10))
        );
        assert_eq!(evaluate(&bs, "d", "digits", vec![(-1, 0)]), Some((-11, 1)));
        bs.0.get_mut("d")
            .unwrap()
            .insert("digits".into(), mk(2, -7));
        assert_eq!(evaluate(&bs, "d", "digits", vec![(0, 128)]), Some((1, 3)));
        assert_eq!(evaluate(&bs, "d", "digits", vec![(-1, -1)]), Some((-7, -7)));
    }
    #[test]
    fn signed_division_and_products_enclose_every_small_assignment() {
        for l in -4..=3 {
            for h in l..=4 {
                for u in -3..=3 {
                    for v in u..=4 {
                        for op in [Op::Add, Op::Sub, Op::Mul, Op::Div, Op::Mod] {
                            if let Some((lo, hi)) = arithmetic(op, (l, h), (u, v)) {
                                for x in l..=h {
                                    for y in u..=v {
                                        let value = match op {
                                            Op::Add => x + y,
                                            Op::Sub => x - y,
                                            Op::Mul => x * y,
                                            Op::Div => x.div_euclid(y),
                                            Op::Mod => x.rem_euclid(y),
                                            _ => unreachable!(),
                                        };
                                        assert!((lo..=hi).contains(&value));
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        assert_eq!(arithmetic(Op::Mul, (i128::MAX, i128::MAX), (2, 2)), None);
    }
}
