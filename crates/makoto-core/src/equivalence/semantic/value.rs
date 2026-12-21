//! Copy values. Give each scalar leaf its own input, but materialize bits
//! only on demand. A copied aggregate shares an immutable snapshot until a
//! projected store copies the path to the changed field.
use super::{Bit, Checker, Word, ONE, ZERO};
use crate::{LocalId, Program, Ty, TypeDef};
use std::rc::Rc;

#[derive(Clone)]
pub(super) enum Value {
    Unit,
    Input(LocalId, Ty),
    Bits(Word),
    Parts(Rc<[Value]>),
    Maybe(Bit, Option<Rc<Value>>),
    Variant(u32, Rc<[Value]>),
    Choice(Rc<[Alternative]>),
}

type Alternative = (Bit, Rc<[Value]>);

impl Checker {
    pub(super) fn fresh(&mut self, p: &Program, ty: &Ty, depth: usize) -> Option<Value> {
        if depth > 32 {
            return None;
        }
        self.charge(1)?;
        let mut child = |ty: &Ty| self.fresh(p, ty, depth + 1);
        Some(match ty {
            Ty::Unit => Value::Unit,
            Ty::Bool | Ty::Int(_) => {
                let id = LocalId(self.inputs);
                self.inputs = self.inputs.checked_add(1)?;
                Value::Input(id, ty.clone())
            }
            Ty::Array(elem, len) => {
                Value::Parts((0..*len).map(|_| child(elem)).collect::<Option<_>>()?)
            }
            Ty::Struct(id) => {
                let TypeDef::Struct(s) = p.ty(*id) else {
                    return None;
                };
                if !s.copy {
                    return None;
                }
                Value::Parts(
                    s.fields
                        .iter()
                        .map(|field| child(&field.ty))
                        .collect::<Option<_>>()?,
                )
            }
            Ty::Enum(id) => {
                let TypeDef::Enum(e) = p.ty(*id) else {
                    return None;
                };
                if e.variants.is_empty() {
                    return None;
                }
                self.charge(e.variants.len())?;
                let mut remaining = ONE;
                let mut variants = Vec::new();
                for i in 0..e.variants.len() {
                    let guard = if i + 1 == e.variants.len() {
                        remaining
                    } else {
                        let tag = self.fresh(p, &Ty::Bool, depth + 1)?.boolean(self)?;
                        let hit = self.bdd.and(remaining, tag)?;
                        remaining = self.bdd.xor(remaining, hit)?;
                        hit
                    };
                    let fields = e
                        .payload(i as u32)
                        .iter()
                        .map(|ty| self.fresh(p, ty, depth + 1))
                        .collect::<Option<_>>()?;
                    variants.push((guard, fields));
                }
                Value::Choice(variants.into())
            }
            Ty::Option(elem) => {
                let flag = child(&Ty::Bool)?;
                let value = child(elem)?;
                Value::Maybe(flag.boolean(self)?, Some(Rc::new(value)))
            }
            _ => return None,
        })
    }

    // Exactly the subset of live valuations with equal values. Payloads
    // outside the selected constructor do not contribute to equality.
    pub(super) fn equal_guard(&mut self, live: Bit, a: &Value, b: &Value) -> Option<Bit> {
        use Value::*;
        self.charge(1)?;
        if live == ZERO {
            return Some(ZERO);
        }
        match (a, b) {
            (Unit, Unit) => Some(live),
            (Input(x, _), Input(y, _)) if x == y => Some(live),
            (Input(..) | Bits(_), Input(..) | Bits(_)) => {
                let (x, y) = (a.word(&mut self.bdd)?, b.word(&mut self.bdd)?);
                if x.bits.len() != y.bits.len() {
                    return None;
                }
                let mut same = live;
                for (u, v) in x.bits.into_iter().zip(y.bits) {
                    let diff = self.bdd.xor(u, v)?;
                    let eq = self.bdd.not(diff)?;
                    same = self.bdd.and(same, eq)?;
                }
                Some(same)
            }
            (Maybe(x, u), Maybe(y, v)) => {
                let present = self.bdd.and(*x, *y)?;
                let both = self.bdd.and(live, present)?;
                let either = self.bdd.or(*x, *y)?;
                let neither = self.bdd.not(either)?;
                let absent = self.bdd.and(live, neither)?;
                if both == ZERO {
                    return Some(absent);
                }
                let same = self.equal_guard(both, u.as_ref()?, v.as_ref()?)?;
                self.bdd.or(absent, same)
            }
            (Variant(i, _), Variant(j, _)) if i != j => Some(ZERO),
            (Parts(x), Parts(y)) | (Variant(_, x), Variant(_, y)) => {
                if x.len() != y.len() {
                    return None;
                }
                let mut same = live;
                if !Rc::ptr_eq(x, y) {
                    for (u, v) in x.iter().zip(y.iter()) {
                        same = self.equal_guard(same, u, v)?;
                    }
                }
                Some(same)
            }
            (Choice(xs), Choice(ys)) => {
                if xs.len() != ys.len() {
                    return None;
                }
                if Rc::ptr_eq(xs, ys) {
                    return Some(live);
                }
                let mut same = ZERO;
                for ((i, u), (j, v)) in xs.iter().zip(ys.iter()) {
                    let pair = self.bdd.and(*i, *j)?;
                    let hit = self.bdd.and(live, pair)?;
                    let fields = self.equal_guard(hit, &Parts(u.clone()), &Parts(v.clone()))?;
                    same = self.bdd.or(same, fields)?;
                }
                Some(same)
            }
            (Choice(xs), Variant(i, v)) | (Variant(i, v), Choice(xs)) => {
                let (guard, u) = xs.get(*i as usize)?;
                let hit = self.bdd.and(live, *guard)?;
                self.equal_guard(hit, &Parts(u.clone()), &Parts(v.clone()))
            }
            _ => None,
        }
    }

    fn same_bit(&mut self, live: Bit, a: Bit, b: Bit) -> Option<()> {
        let diff = self.bdd.xor(a, b)?;
        (self.bdd.and(live, diff)? == ZERO).then_some(())
    }

    // Called only at observations of the same checked Core type. Inactive
    // option payloads have no observable value, even at a helper boundary.
    pub(super) fn equal(&mut self, live: Bit, a: &Value, b: &Value) -> Option<()> {
        use Value::*;
        self.charge(1)?;
        match (a, b) {
            (Unit, Unit) => Some(()),
            (Input(x, _), Input(y, _)) if x == y => Some(()),
            (Input(..) | Bits(_), Input(..) | Bits(_)) => {
                let (x, y) = (a.word(&mut self.bdd)?, b.word(&mut self.bdd)?);
                if x.bits.len() != y.bits.len() {
                    return None;
                }
                for (u, v) in x.bits.into_iter().zip(y.bits) {
                    self.same_bit(live, u, v)?;
                }
                Some(())
            }
            (Maybe(x, u), Maybe(y, v)) => {
                self.same_bit(live, *x, *y)?;
                let present = self.bdd.and(live, *x)?;
                if present != ZERO {
                    self.equal(present, u.as_ref()?, v.as_ref()?)?;
                }
                Some(())
            }
            (Choice(_), _) | (_, Choice(_)) => {
                (self.equal_guard(live, a, b)? == live).then_some(())
            }
            (Variant(i, _), Variant(j, _)) if i != j => None,
            (Parts(x), Parts(y)) | (Variant(_, x), Variant(_, y)) => {
                if x.len() != y.len() {
                    return None;
                }
                if !Rc::ptr_eq(x, y) {
                    for (u, v) in x.iter().zip(y.iter()) {
                        self.equal(live, u, v)?;
                    }
                }
                Some(())
            }
            _ => None,
        }
    }
}

impl Value {
    pub(super) fn word(&self, b: &mut super::Bdd) -> Option<Word> {
        match self {
            Self::Input(id, ty) => Word::input(b, *id, ty),
            Self::Bits(w) => Some(w.clone()),
            _ => None,
        }
    }

    pub(super) fn boolean(&self, cx: &mut Checker) -> Option<Bit> {
        let word = self.word(&mut cx.bdd)?;
        let &[bit] = word.bits.as_slice() else {
            return None;
        };
        Some(bit)
    }

    pub(super) fn index(&self) -> Option<usize> {
        let Self::Bits(w) = self else { return None };
        w.bits.iter().rev().try_fold(0usize, |n, &bit| {
            (bit <= ONE).then_some(())?;
            n.checked_mul(2)?.checked_add(bit)
        })
    }
}
