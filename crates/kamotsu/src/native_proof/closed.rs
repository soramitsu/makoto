//! Exact evaluation of closed scalar terms and explicitly bounded integer
//! quantifiers in Ukehi's regenerated logic. Unknown expressions stay symbolic.
use std::collections::BTreeMap;
use ukehi::term::{int, Bid, Carrier, Op, Term};
use ukehi::Goal;

const MAX_VISITS: usize = 131_072;
const MAX_DEPTH: usize = 192;
const MAX_RANGE: i128 = 256;
const LIMIT: &str = "native proof limit: closed expression evaluation";
type Result<T> = std::result::Result<T, String>;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Value {
    Int(i128),
    Bool(bool),
    Prop(bool),
    Unit,
}

impl Value {
    fn into_term(self) -> Term {
        match self {
            Self::Int(n) => int(n),
            Self::Bool(true) => Term::BTrue,
            Self::Bool(false) => Term::BFalse,
            Self::Prop(true) => Term::True,
            Self::Prop(false) => Term::False,
            Self::Unit => Term::Unit,
        }
    }

    fn has_type(self, sort: &Carrier) -> bool {
        matches!(
            (self, sort),
            (Self::Int(_), Carrier::Int)
                | (Self::Bool(_), Carrier::Bool)
                | (Self::Prop(_), Carrier::Prop)
                | (Self::Unit, Carrier::Unit)
        )
    }

    fn binary(self, op: Op, rhs: Self) -> Option<Self> {
        match (self, rhs) {
            (Self::Int(a), Self::Int(b)) => Some(match op {
                Op::Add => Self::Int(a.checked_add(b)?),
                Op::Sub => Self::Int(a.checked_sub(b)?),
                Op::Mul => Self::Int(a.checked_mul(b)?),
                Op::Div => Self::Int(if b == 0 { 0 } else { a.checked_div_euclid(b)? }),
                Op::Mod => Self::Int(if b == 0 { a } else { a.checked_rem_euclid(b)? }),
                Op::Lt => Self::Prop(a < b),
                Op::Le => Self::Prop(a <= b),
                Op::Gt => Self::Prop(a > b),
                Op::Ge => Self::Prop(a >= b),
                Op::Eq => Self::Prop(a == b),
                Op::Ne => Self::Prop(a != b),
                _ => return None,
            }),
            (Self::Prop(a), Self::Prop(b)) => Some(Self::Prop(match op {
                Op::And => a && b,
                Op::Or => a || b,
                Op::Imp => !a || b,
                Op::Iff => a == b,
                _ => return None,
            })),
            (Self::Bool(_), Self::Bool(_)) | (Self::Unit, Self::Unit) => match op {
                Op::Eq => Some(Self::Prop(self == rhs)),
                Op::Ne => Some(Self::Prop(self != rhs)),
                _ => None,
            },
            _ => None,
        }
    }
}

/// Recognize exactly the two Ukehi implications that bound *this* integer
/// variable. The right endpoint is exclusive and both comparisons are required.
fn range_body(body: &Term, id: Bid) -> Option<(&Term, &Term, &Term)> {
    let Term::Infix(Op::Imp, guard, tail) = body else {
        return None;
    };
    let (lower, upper, predicate) = match (&**guard, &**tail) {
        (Term::Infix(Op::And, lower, upper), _) => (&**lower, &**upper, &**tail),
        (_, Term::Infix(Op::Imp, upper, predicate)) => (&**guard, &**upper, &**predicate),
        _ => return None,
    };
    let (Term::Infix(Op::Le, lo, x), Term::Infix(Op::Lt, y, hi)) = (lower, upper) else {
        return None;
    };
    (matches!(x.as_ref(), Term::Var(v) if *v == id)
        && matches!(y.as_ref(), Term::Var(v) if *v == id))
    .then_some((lo, hi, predicate))
}

struct Evaluation {
    remaining: usize,
    bound: BTreeMap<Bid, Value>,
}

impl Evaluation {
    fn visit(&mut self, depth: usize) -> Result<()> {
        if self.remaining == 0 || depth > MAX_DEPTH {
            return Err(LIMIT.into());
        }
        self.remaining -= 1;
        Ok(())
    }

    fn eval(&mut self, t: &Term, depth: usize) -> Result<Option<Value>> {
        self.visit(depth)?;
        let child = depth + 1;
        let value = match t {
            Term::Int(n) => i128::try_from(n).ok().map(Value::Int),
            Term::True | Term::False => Some(Value::Prop(matches!(t, Term::True))),
            Term::BTrue | Term::BFalse => Some(Value::Bool(matches!(t, Term::BTrue))),
            Term::Unit => Some(Value::Unit),
            Term::Var(id) => self.bound.get(id).copied(),
            Term::Neg(a) => match self.eval(a, child)? {
                Some(Value::Int(n)) => n.checked_neg().map(Value::Int),
                _ => None,
            },
            Term::BNot(a) => match self.eval(a, child)? {
                Some(Value::Bool(b)) => Some(Value::Bool(!b)),
                _ => None,
            },
            Term::Not(a) => match self.eval(a, child)? {
                Some(Value::Prop(b)) => Some(Value::Prop(!b)),
                _ => None,
            },
            Term::Infix(op, a, b) => {
                if let (Term::ListLit(at, av), Term::ListLit(bt, bv)) = (&**a, &**b) {
                    if at != bt || !matches!(op, Op::Eq | Op::Ne) {
                        return Ok(None);
                    }
                    let mut equal = av.len() == bv.len();
                    if equal {
                        for (x, y) in av.iter().zip(bv) {
                            match (self.eval(x, child)?, self.eval(y, child)?) {
                                (Some(x), Some(y)) if x.has_type(at) && y.has_type(bt) => {
                                    equal &= x == y
                                }
                                _ => return Ok(None),
                            }
                        }
                    }
                    Some(Value::Prop(equal == (*op == Op::Eq)))
                } else {
                    let Some(lhs) = self.eval(a, child)? else {
                        return Ok(None);
                    };
                    // In a regenerated proposition these truth-table cases
                    // decide the result even when the other operand is open.
                    match (lhs, op) {
                        (Value::Prop(false), Op::And) => Some(Value::Prop(false)),
                        (Value::Prop(true), Op::Or) | (Value::Prop(false), Op::Imp) => {
                            Some(Value::Prop(true))
                        }
                        _ => self.eval(b, child)?.and_then(|rhs| lhs.binary(*op, rhs)),
                    }
                }
            }
            Term::App(head, args) => match (&**head, args.as_slice()) {
                (Term::Const("decide" | "Makoto.toBool"), [p]) => match self.eval(p, child)? {
                    Some(Value::Prop(p)) => Some(Value::Bool(p)),
                    _ => None,
                },
                (Term::Const("Makoto.Seq.len"), [Term::ListLit(_, values)]) => {
                    Some(Value::Int(values.len() as i128))
                }
                (Term::Const("Makoto.Seq.get"), [Term::ListLit(sort, values), index]) => {
                    let Some(Value::Int(index)) = self.eval(index, child)? else {
                        return Ok(None);
                    };
                    match usize::try_from(index).ok().and_then(|i| values.get(i)) {
                        Some(t) => self.eval(t, child)?.filter(|v| v.has_type(sort)),
                        // The pinned prelude returns the carrier's Inhabited
                        // default for a negative or out-of-bounds index.
                        None => match sort {
                            Carrier::Int => Some(Value::Int(0)),
                            Carrier::Bool => Some(Value::Bool(false)),
                            Carrier::Unit => Some(Value::Unit),
                            _ => None,
                        },
                    }
                }
                _ => None,
            },
            Term::Ite(test, yes, no) | Term::CIte(_, test, yes, no) => {
                match self.eval(test, child)? {
                    Some(Value::Prop(b)) => {
                        let result = self.eval(if b { yes } else { no }, child)?;
                        match t {
                            Term::CIte(sort, ..) => result.filter(|v| v.has_type(sort)),
                            _ => result,
                        }
                    }
                    _ => None,
                }
            }
            Term::Let(var, carrier, rhs, body) => {
                let Some(value) = self.eval(rhs, child)? else {
                    return Ok(None);
                };
                if !value.has_type(carrier) || self.bound.contains_key(&var.id) {
                    return Ok(None);
                }
                self.bound.insert(var.id, value);
                let answer = self.eval(body, child);
                self.bound.remove(&var.id);
                answer?
            }
            Term::Forall(v, Carrier::Int, body) => {
                if self.bound.contains_key(&v.id) {
                    return Ok(None);
                }
                let Some((lo, hi, predicate)) = range_body(body, v.id) else {
                    return Ok(None);
                };
                let (Some(Value::Int(lo)), Some(Value::Int(hi))) =
                    (self.eval(lo, child)?, self.eval(hi, child)?)
                else {
                    return Ok(None);
                };
                if hi <= lo {
                    return Ok(Some(Value::Prop(true)));
                }
                if lo.abs_diff(hi) > MAX_RANGE as u128 {
                    return Ok(None);
                }
                // Outside [lo,hi) the antecedent is false. Inside, each exact
                // evaluation must yield a proposition to certify the universal.
                let mut all = true;
                for i in lo..hi {
                    self.bound.insert(v.id, Value::Int(i));
                    let instance = self.eval(predicate, child);
                    self.bound.remove(&v.id);
                    match instance? {
                        Some(Value::Prop(true)) => {}
                        Some(Value::Prop(false)) => {
                            all = false;
                            break;
                        }
                        _ => return Ok(None),
                    }
                }
                Some(Value::Prop(all))
            }
            _ => None,
        };
        Ok(value)
    }

    // Evaluate a whole subtree first. If it contains free data or an operation
    // outside this evaluator, still reduce closed children without assuming
    // anything about their symbolic parent.
    fn rewrite(&mut self, t: &mut Term, depth: usize) -> Result<()> {
        if let Some(value) = self.eval(t, depth)? {
            *t = value.into_term();
            return Ok(());
        }
        let child = depth + 1;
        match t {
            Term::App(_, xs) | Term::ListLit(_, xs) => {
                for x in xs {
                    self.rewrite(x, child)?;
                }
            }
            Term::Infix(_, a, b) | Term::Let(_, _, a, b) | Term::StructUpdate(a, _, b) => {
                self.rewrite(a, child)?;
                self.rewrite(b, child)?;
            }
            Term::Not(a)
            | Term::BNot(a)
            | Term::Neg(a)
            | Term::Forall(_, _, a)
            | Term::Exists(_, _, a)
            | Term::Proj(a, _) => self.rewrite(a, child)?,
            Term::Ite(c, a, b)
            | Term::Dite(_, c, a, b)
            | Term::CIte(_, c, a, b)
            | Term::CDite(_, _, c, a, b) => {
                self.rewrite(c, child)?;
                self.rewrite(a, child)?;
                self.rewrite(b, child)?;
            }
            Term::Match(s, arms) => {
                self.rewrite(s, child)?;
                for (_, t) in arms {
                    self.rewrite(t, child)?;
                }
            }
            Term::StructLit(_, fs) => {
                for (_, t) in fs {
                    self.rewrite(t, child)?;
                }
            }
            _ => {}
        }
        Ok(())
    }
}

pub(super) fn simplify(goal: &mut Goal) -> Result<()> {
    let mut evaluation = Evaluation {
        remaining: MAX_VISITS,
        bound: BTreeMap::new(),
    };
    evaluation.rewrite(&mut goal.claim, 0)?;
    for hyp in &mut goal.hyps {
        evaluation.rewrite(&mut hyp.term, 0)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use ukehi::term::{and, app1, eq, imp, infix, le, lt, seq_get, seq_len, Bv};

    fn bounded(x: &Bv, lo: Term, hi: Term, body: Term, curried: bool) -> Term {
        let a = le(lo, x.var());
        let b = lt(x.var(), hi);
        let pred = if curried {
            imp(a, imp(b, body))
        } else {
            imp(and(a, b), body)
        };
        Term::Forall(x.clone(), Carrier::Int, Box::new(pred))
    }

    fn reduce(claim: Term) -> Term {
        let mut goal = Goal {
            binders: vec![],
            hyps: vec![],
            claim,
        };
        simplify(&mut goal).unwrap();
        goal.claim
    }

    #[test]
    fn uses_actual_signed_range_and_exact_guard() {
        let i = Bv::new("i");
        for curried in [true, false] {
            let negative = bounded(&i, int(-3), int(-1), lt(i.var(), int(0)), curried);
            assert_eq!(reduce(negative), Term::True);
            let false_claim = bounded(&i, int(-3), int(-1), eq(i.var(), int(-3)), curried);
            assert_eq!(reduce(false_claim), Term::False);
            let positive = bounded(&i, int(4), int(5), eq(i.var(), int(4)), curried);
            assert_eq!(reduce(positive), Term::True);
            let empty = bounded(&i, int(5), int(-2), Term::False, curried);
            assert_eq!(reduce(empty), Term::True);
        }
        let j = Bv::new("i");
        let partial = Term::Forall(
            i.clone(),
            Carrier::Int,
            Box::new(imp(
                and(le(int(0), i.var()), lt(j.var(), int(1))),
                Term::False,
            )),
        );
        assert_eq!(reduce(partial.clone()), partial);
        let wide = bounded(&i, int(i128::MIN), int(i128::MAX), Term::False, true);
        assert_ne!(reduce(wide), Term::True);
    }

    #[test]
    fn list_lookup_and_boolean_sorts_do_not_turn_false_claims_true() {
        let i = Bv::new("i");
        let list = Term::ListLit(Carrier::Int, vec![int(10), int(99), int(30)]);
        let lookup = seq_get(list.clone(), i.var());
        let expected = infix(Op::Mul, infix(Op::Add, i.var(), int(1)), int(10));
        let claim = bounded(
            &i,
            int(0),
            seq_len(list.clone()),
            eq(lookup, expected),
            false,
        );
        assert_eq!(reduce(claim.clone()), Term::False);
        assert_eq!(reduce(Term::Not(Box::new(claim))), Term::True);
        assert_eq!(reduce(seq_get(list.clone(), int(-1))), int(0));
        assert_eq!(reduce(seq_get(list, int(3))), int(0));
        assert_eq!(
            reduce(eq(app1("Makoto.toBool", Term::True), Term::BTrue)),
            Term::True
        );
        assert_eq!(
            reduce(Term::BNot(Box::new(app1("decide", Term::False)))),
            Term::BTrue
        );
        let invalid = eq(Term::BTrue, Term::True);
        assert_eq!(reduce(invalid.clone()), invalid);
        let open = eq(i.var(), int(42));
        let mixed = and(open.clone(), le(int(0), int(1)));
        assert_eq!(reduce(mixed), and(open, Term::True));
    }
    #[test]
    fn a_closed_guard_can_decide_an_open_proposition() {
        let before = Bv::new("before").var();
        let after = Bv::new("after").var();
        let cells_equal = eq(after, before);
        let returned = eq(Term::BTrue, Term::BTrue);
        let refused = Term::Not(Box::new(returned.clone()));
        assert_eq!(
            reduce(imp(refused.clone(), cells_equal.clone())),
            Term::True
        );
        assert_eq!(reduce(and(refused, cells_equal.clone())), Term::False);
        assert_eq!(
            reduce(infix(Op::Or, returned.clone(), cells_equal.clone())),
            Term::True
        );
        assert_eq!(
            reduce(imp(returned, cells_equal.clone())),
            imp(Term::True, cells_equal.clone())
        );
        assert_eq!(reduce(imp(Term::True, Term::False)), Term::False);
        // Bool and Prop are distinct carriers in Ukehi's logic.
        let wrong_sort = imp(Term::BFalse, cells_equal);
        assert_eq!(reduce(wrong_sort.clone()), wrong_sort);
    }

    #[test]
    fn arithmetic_follows_euclidean_integer_rules_without_wrapping() {
        for (a, b, q, r) in [
            (-11, 4, -3, 1),
            (-11, -4, 3, 1),
            (11, -4, -2, 3),
            (11, 0, 0, 11),
        ] {
            assert_eq!(reduce(infix(Op::Div, int(a), int(b))), int(q));
            assert_eq!(reduce(infix(Op::Mod, int(a), int(b))), int(r));
        }
        let overflow = infix(Op::Mul, int(i128::MAX), int(2));
        assert_eq!(reduce(overflow.clone()), overflow);
        let select = Term::CIte(
            Carrier::Int,
            Box::new(Term::True),
            Box::new(Term::BTrue),
            Box::new(int(2)),
        );
        assert_eq!(reduce(select.clone()), select);
    }

    #[test]
    fn nested_ranges_resolve_bounds_in_the_correct_scope() {
        let x = Bv::new("i");
        let y = Bv::new("i");
        let inner = bounded(&y, x.var(), int(3), le(x.var(), y.var()), true);
        assert_eq!(
            reduce(bounded(&x, int(-2), int(3), inner, false)),
            Term::True
        );
        let inner = bounded(&y, x.var(), int(3), eq(x.var(), y.var()), false);
        assert_eq!(
            reduce(bounded(&x, int(-2), int(3), inner, true)),
            Term::False
        );
    }
}
