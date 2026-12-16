//! Identify the finite observations on one integer list which determine a pure
//! call. In the two interpretations the list lengths agree. Every other formal
//! input has the same value. A result is shared only after all operations that
//! can inspect the differing list have been accounted for, including the domain
//! test and the default branch of every admitted recursive declaration.
mod fold;
mod prefix;
pub use fold::FoldFootprint;
use crate::term::{Bid, Carrier, Op, Term};
use crate::DefinitionBodies;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default, Debug)]
pub struct ReadFootprint {
    pub indices: BTreeSet<i128>,
    /// Each pair is an inclusive element predicate. Whether *all* in-range
    /// elements satisfy this predicate must agree for the two input lists.
    pub element_ranges: BTreeSet<(i128, i128)>,
}

fn integer(t: &Term) -> Option<i128> {
    match t {
        Term::Int(v) => i128::try_from(v).ok(),
        _ => None,
    }
}
fn bin(t: &Term, want: Op) -> Option<(&Term, &Term)> {
    match t {
        Term::Infix(op, a, b) if *op == want => Some((a, b)),
        _ => None,
    }
}
fn args<'a>(t: &'a Term, name: &str) -> Option<&'a [Term]> {
    match t {
        Term::App(f, xs) if matches!(f.as_ref(), Term::Const(n) if *n==name) => Some(xs),
        _ => None,
    }
}
/// Recognize precisely ∀i, 0≤i → i<len(list) → lo≤get(list,i) ∧ get(list,i)≤hi.
pub fn element_range(t: &Term) -> Option<(&Term, i128, i128)> {
    let (list, None, lo, hi) = element_guard(t)? else {
        return None;
    };
    Some((list, lo, hi))
}

/// Fixed arrays quantify up to a literal. A caller handling this form must
/// establish that the literal equals the actual length of the subject.
pub(crate) fn element_guard(t: &Term) -> Option<(&Term, Option<i128>, i128, i128)> {
    let Term::Forall(i, Carrier::Int, body) = t else {
        return None;
    };
    let (nonnegative, rest) = bin(body, Op::Imp)?;
    let (bound, body) = bin(rest, Op::Imp)?;
    let (zero, j) = bin(nonnegative, Op::Le)?;
    if integer(zero) != Some(0) || *j != Term::Var(i.id) {
        return None;
    }
    let (k, n) = bin(bound, Op::Lt)?;
    let (lower, upper) = bin(body, Op::And)?;
    let (lo, first) = bin(lower, Op::Le)?;
    let (second, hi) = bin(upper, Op::Le)?;
    let [subject, index] = args(first, "Makoto.Seq.get")? else {
        return None;
    };
    if k != j || first != second || index != j {
        return None;
    }
    let bound = match args(n, "Makoto.Seq.len") {
        Some([list]) if list == subject => None,
        _ => Some(integer(n)?),
    };
    Some((subject, bound, integer(lo)?, integer(hi)?))
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum Value {
    /// The only value which can differ across interpretations.
    Input,
    /// Equal across interpretations, with no known concrete value.
    Shared,
    Int(i128),
    Truth(bool),
}
use Value::{Input, Int, Shared, Truth};

struct Evaluator<'a> {
    defs: &'a DefinitionBodies,
    result: ReadFootprint,
    remaining: usize,
    calls: usize,
}
type Env = BTreeMap<Bid, Value>;

impl Evaluator<'_> {
    fn call(&mut self, module: &str, name: &str, actuals: &[Value], depth: usize) -> Option<Value> {
        self.calls += 1;
        if self.calls > 64 || depth > 160 {
            return None;
        }
        let decl = self.defs.declaration_body(module, name)?;
        if decl.params.len() != actuals.len() {
            return None;
        }
        let env = decl
            .params
            .iter()
            .map(|(b, _)| *b)
            .zip(actuals.iter().copied())
            .collect();
        self.eval(&decl.term, &env, depth + 1)
    }
    fn eval(&mut self, t: &Term, env: &Env, depth: usize) -> Option<Value> {
        self.remaining = self.remaining.checked_sub(1)?;
        if depth > 160 {
            return None;
        }
        let d = depth + 1;
        match t {
            Term::Var(i) => env.get(i).copied(),
            Term::Int(v) => Some(i128::try_from(v).ok().map_or(Shared, Int)),
            Term::Nat(_) | Term::Unit | Term::Ctor { .. } | Term::Const(_) => Some(Shared),
            Term::True | Term::BTrue => Some(Truth(true)),
            Term::False | Term::BFalse => Some(Truth(false)),
            Term::Neg(t) => match self.eval(t, env, d)? {
                Input => None,
                Int(v) => Some(v.checked_neg().map_or(Shared, Int)),
                _ => Some(Shared),
            },
            Term::Not(t) | Term::BNot(t) => match self.eval(t, env, d)? {
                Input => None,
                Truth(v) => Some(Truth(!v)),
                _ => Some(Shared),
            },
            Term::Infix(op, a, b) => {
                let a = self.eval(a, env, d)?;
                if a == Input {
                    return None;
                }
                let b = self.eval(b, env, d)?;
                if b == Input {
                    return None;
                }
                Some(match (*op, a, b) {
                    (Op::Add, Int(x), Int(y)) => x.checked_add(y).map_or(Shared, Int),
                    (Op::Sub, Int(x), Int(y)) => x.checked_sub(y).map_or(Shared, Int),
                    (Op::Mul, Int(x), Int(y)) => x.checked_mul(y).map_or(Shared, Int),
                    (Op::Eq, Int(x), Int(y)) => Truth(x == y),
                    (Op::Ne, Int(x), Int(y)) => Truth(x != y),
                    (Op::Lt, Int(x), Int(y)) => Truth(x < y),
                    (Op::Le, Int(x), Int(y)) => Truth(x <= y),
                    (Op::Gt, Int(x), Int(y)) => Truth(x > y),
                    (Op::Ge, Int(x), Int(y)) => Truth(x >= y),
                    (Op::And, Truth(x), Truth(y)) => Truth(x && y),
                    (Op::Or, Truth(x), Truth(y)) => Truth(x || y),
                    (Op::Imp, Truth(x), Truth(y)) => Truth(!x || y),
                    (Op::Iff | Op::Eq, Truth(x), Truth(y)) => Truth(x == y),
                    _ => Shared,
                })
            }
            Term::App(f, args) => {
                if !matches!(f.as_ref(), Term::Const(_) | Term::SpecFn { .. }) {
                    return None;
                }
                let vs: Vec<_> = args
                    .iter()
                    .map(|a| self.eval(a, env, d))
                    .collect::<Option<_>>()?;
                if !vs.contains(&Input) {
                    return Some(Shared);
                }
                match (f.as_ref(), vs.as_slice()) {
                    (Term::Const("Makoto.Seq.len"), [Input]) => Some(Shared),
                    (Term::Const("Makoto.Seq.get"), [Input, Int(i)]) => {
                        self.result.indices.insert(*i);
                        (self.result.indices.len() <= 64).then_some(Shared)
                    }
                    (Term::SpecFn { module, name }, _) => self.call(module, name, &vs, d),
                    _ => None,
                }
            }
            Term::Dite(v, ..) | Term::CDite(_, v, ..) if env.contains_key(&v.id) => None,
            Term::Ite(c, a, b)
            | Term::CIte(_, c, a, b)
            | Term::Dite(_, c, a, b)
            | Term::CDite(_, _, c, a, b) => match self.eval(c, env, d)? {
                Truth(true) => self.eval(a, env, d),
                Truth(false) => self.eval(b, env, d),
                Shared => {
                    let x = self.eval(a, env, d)?;
                    let y = self.eval(b, env, d)?;
                    if x == y {
                        Some(x)
                    } else if x == Input || y == Input {
                        None
                    } else {
                        Some(Shared)
                    }
                }
                _ => None,
            },
            Term::Let(v, _, value, body) => {
                let x = self.eval(value, env, d)?;
                let mut scoped = env.clone();
                if scoped.insert(v.id, x).is_some() {
                    return None;
                }
                self.eval(body, &scoped, d)
            }
            Term::Forall(i, Carrier::Int, body) => {
                if env.contains_key(&i.id) {
                    return None;
                }
                if let Some((list, lo, hi)) = element_range(t) {
                    if self.eval(list, env, d)? == Input {
                        self.result.element_ranges.insert((lo, hi));
                        if self.result.element_ranges.len() > 4 {
                            return None;
                        }
                    }
                    return Some(Shared);
                }
                let (guard, body) = bin(body, Op::Imp)?;
                let (l, u) = bin(guard, Op::And)?;
                let (lo, j) = bin(l, Op::Le)?;
                let (k, hi) = bin(u, Op::Lt)?;
                if *j != Term::Var(i.id) || k != j {
                    return None;
                }
                let (Int(lo), Int(hi)) = (self.eval(lo, env, d)?, self.eval(hi, env, d)?) else {
                    return None;
                };
                if hi <= lo {
                    return Some(Truth(true));
                }
                if hi.checked_sub(lo)? > 32 {
                    return None;
                }
                let mut scoped = env.clone();
                for n in lo..hi {
                    scoped.insert(i.id, Int(n));
                    if self.eval(body, &scoped, d)? == Input {
                        return None;
                    }
                }
                Some(Shared)
            }
            _ => None,
        }
    }
}

impl DefinitionBodies {
    /// The caller knows the other arguments are identical in both applications.
    pub fn list_footprint(
        &self,
        module: &str,
        name: &str,
        actuals: &[Term],
        position: usize,
    ) -> Option<ReadFootprint> {
        let decl = self.declaration_body(module, name)?;
        if decl.params.len() > 16
            || decl.params.len() != actuals.len()
            || decl.params.get(position)?.1 != Carrier::List(Box::new(Carrier::Int))
        {
            return None;
        }
        let vs: Vec<_> = actuals
            .iter()
            .enumerate()
            .map(|(j, t)| {
                if j == position {
                    Input
                } else {
                    integer(t).map_or(Shared, Int)
                }
            })
            .collect();
        let mut e = Evaluator {
            defs: self,
            result: ReadFootprint::default(),
            remaining: 8192,
            calls: 0,
        };
        (e.call(module, name, &vs, 0)? != Input).then_some(e.result)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::term::{and, eq, imp, int, le, lt, seq_get, seq_len, Bv};

    #[test]
    fn universal_range_matches_the_exact_list_and_index() {
        let s = Bv::new("s");
        let t = Bv::new("s");
        let i = Bv::new("i");
        let range = |list: Term, at: Term| {
            let get = seq_get(list, at);
            Term::Forall(
                i.clone(),
                Carrier::Int,
                Box::new(imp(
                    le(int(0), i.var()),
                    imp(
                        lt(i.var(), seq_len(s.var())),
                        and(le(int(0), get.clone()), le(get, int(8))),
                    ),
                )),
            )
        };
        assert_eq!(
            element_range(&range(s.var(), i.var())),
            Some((&s.var(), 0, 8))
        );
        assert!(element_range(&range(t.var(), i.var())).is_none());
        assert!(element_range(&range(s.var(), int(0))).is_none());
    }
    #[test]
    fn an_unknown_test_visits_both_arms_and_rejects_a_whole_list_comparison() {
        let defs = DefinitionBodies::default();
        let mut evaluator = Evaluator {
            defs: &defs,
            result: ReadFootprint::default(),
            remaining: 8192,
            calls: 0,
        };
        let s = Bv::new("v");
        let p = Bv::new("v");
        let env = Env::from([(s.id, Input), (p.id, Shared)]);
        let c = Term::Ite(
            Box::new(p.var()),
            Box::new(seq_get(s.var(), int(-1))),
            Box::new(seq_get(s.var(), int(3))),
        );
        assert!(evaluator.eval(&c, &env, 0) == Some(Shared));
        assert_eq!(
            evaluator.result.indices.into_iter().collect::<Vec<_>>(),
            [-1, 3]
        );
        let mut e = Evaluator {
            defs: &defs,
            result: ReadFootprint::default(),
            remaining: 8192,
            calls: 0,
        };
        assert!(e
            .eval(&eq(s.var(), Term::ListLit(Carrier::Int, vec![])), &env, 0)
            .is_none());
        assert!(e.eval(&seq_get(s.var(), p.var()), &env, 0).is_none());
    }
}
