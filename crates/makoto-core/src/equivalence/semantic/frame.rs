//! Local execution between calls and returns. The stack holds the unexecuted
//! suffix of each enclosing block, including continuations after a join.
use super::{scalar, Bit, Checker, Value, Word, ONE, ZERO};
use crate::{Arg, ConstVal, Func, LocalId, Operand, Place, Proj, Rvalue, Stmt, StmtKind};
use std::rc::Rc;

#[derive(Clone)]
pub(super) struct Frame<'a> {
    pub(super) stack: Vec<&'a [Stmt]>,
    slots: Vec<Option<Value>>,
    pub(super) locals: &'a [crate::LocalDecl],
}

impl<'a> Frame<'a> {
    pub(super) fn new(cx: &mut Checker, f: &'a Func) -> Option<Self> {
        cx.charge(f.locals.len())?;
        Some(Self {
            stack: vec![f.body.as_ref()?],
            locals: &f.locals,
            slots: vec![None; f.locals.len()],
        })
    }

    pub(super) fn size(&self) -> usize {
        self.slots.len() + self.stack.len()
    }

    pub(super) fn next(&mut self) -> Option<&'a StmtKind> {
        while let Some(block) = self.stack.last() {
            if let Some(stmt) = block.first() {
                return Some(&stmt.kind);
            }
            self.stack.pop();
        }
        None
    }

    pub(super) fn consume(&mut self) -> Option<()> {
        let block = self.stack.last_mut()?;
        *block = block.get(1..)?;
        Some(())
    }

    pub(super) fn get(&self, id: LocalId) -> Option<&Value> {
        self.slots.get(id.index())?.as_ref()
    }

    pub(super) fn set(&mut self, id: LocalId, value: Value) -> Option<()> {
        *self.slots.get_mut(id.index())? = Some(value);
        Some(())
    }

    fn projection(&self, proj: &Proj) -> Option<usize> {
        match proj {
            Proj::Field(i) => Some(*i as usize),
            Proj::Index(id) => self.get(*id)?.index(),
            _ => None,
        }
    }

    pub(super) fn load(&self, place: &Place) -> Option<&Value> {
        let mut value = self.get(place.local)?;
        for proj in &place.proj {
            let Value::Parts(fields) = value else {
                return None;
            };
            value = fields.get(self.projection(proj)?)?;
        }
        Some(value)
    }

    pub(super) fn store(&mut self, cx: &mut Checker, place: &Place, value: Value) -> Option<()> {
        if place.proj.is_empty() {
            return self.set(place.local, value);
        }
        let mut root = self.get(place.local)?.clone();
        let mut dst = &mut root;
        for proj in &place.proj {
            let Value::Parts(fields) = dst else {
                return None;
            };
            cx.charge(fields.len())?;
            dst = Rc::make_mut(fields).get_mut(self.projection(proj)?)?;
        }
        *dst = value;
        self.set(place.local, root)
    }

    pub(super) fn read(&self, x: &Operand) -> Option<Value> {
        match x {
            Operand::Copy(id) => Some(self.get(*id)?.clone()),
            Operand::Const(ConstVal::Unit) => Some(Value::Unit),
            Operand::Const(c) => Some(Value::Bits(Word::constant(c)?)),
            Operand::Move(_) => None,
        }
    }

    pub(super) fn argument(&self, arg: &Arg) -> Option<Value> {
        match arg {
            Arg::Value(x) => self.read(x),
            Arg::Shared(place) | Arg::Mut(place) => Some(self.load(place)?.clone()),
            _ => None,
        }
    }

    fn eval(&self, cx: &mut Checker, live: Bit, rv: &Rvalue) -> Option<Value> {
        let fields = |cx: &mut Checker, xs: &[Operand]| {
            cx.charge(xs.len())?;
            xs.iter().map(|x| self.read(x)).collect::<Option<Rc<[_]>>>()
        };
        Some(match rv {
            Rvalue::Use(x) => self.read(x)?,
            Rvalue::Load(place) => self.load(place)?.clone(),
            Rvalue::Len(place) => {
                let Value::Parts(fields) = self.load(place)? else {
                    return None;
                };
                Value::Bits(Word::constant(&ConstVal::Int {
                    ty: crate::IntTy::Usize,
                    value: fields.len().to_string(),
                })?)
            }
            Rvalue::Some(x) => Value::Maybe(ONE, Some(Rc::new(self.read(x)?))),
            Rvalue::None => Value::Maybe(ZERO, None),
            Rvalue::Variant {
                index, fields: xs, ..
            } => Value::Variant(*index, fields(cx, xs)?),
            Rvalue::Struct { fields: xs, .. } | Rvalue::Array(xs) => Value::Parts(fields(cx, xs)?),
            Rvalue::Repeat { elem, len } => {
                cx.charge(*len as usize)?;
                Value::Parts(vec![self.read(elem)?; *len as usize].into())
            }
            _ => {
                let (word, fault) =
                    scalar::expression(&mut cx.bdd, rv, |b, x| self.read(x)?.word(b))?;
                if cx.bdd.and(live, fault)? != ZERO {
                    return None;
                }
                Value::Bits(word)
            }
        })
    }

    pub(super) fn step(&mut self, cx: &mut Checker, live: Bit, stmt: &StmtKind) -> Option<()> {
        match stmt {
            StmtKind::Let { dst, rv } => self.set(*dst, self.eval(cx, live, rv)?),
            StmtKind::Assign { place, src } => self.store(cx, place, self.read(src)?),
            StmtKind::BoundsCheck { dst, index, place } => {
                let value = self.read(index)?;
                let Value::Parts(xs) = self.load(place)? else {
                    return None;
                };
                xs.get(value.index()?)?;
                self.set(*dst, value)
            }
            StmtKind::Ghost(_) => Some(()),
            _ => None,
        }
    }
}
