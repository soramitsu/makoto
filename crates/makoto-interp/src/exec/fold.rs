//! Compact continuations for direct recursive folds over borrowed records.
//!
//! Only the checked child projection can descend. A fold may forward
//! one exclusive output vector and append through synchronous intrinsics.
//! Other calls, effects and loans use the normal task stack. The caller and
//! callee are the same function, so their remaining block continuations
//! can coexist on one stack. The statement engine still charges every
//! step and runs preconditions, termination checks and postconditions.
use super::{internal, Cont, Frame, Slot, Stop, Value, X};
use makoto_core::*;
use num_bigint::BigInt;

fn byte_row(ty: &Ty) -> bool {
    *ty == Ty::Int(IntTy::U8) || matches!(ty, Ty::Array(t, 1..=8) if **t == Ty::Int(IntTy::U8))
}

fn output_slot(place: &Place) -> bool {
    place.local == LocalId(2) && place.proj.is_empty()
}

fn body_eligible(p: &Program, id: FnId, stream: bool, body: &[Stmt]) -> bool {
    body.iter().all(|s| match &s.kind {
        StmtKind::Let { .. }
        | StmtKind::Return { .. }
        | StmtKind::VariantCheck { .. }
        | StmtKind::Ghost(_) => true,
        StmtKind::If {
            then_block,
            else_block,
            ..
        } => body_eligible(p, id, stream, then_block) && body_eligible(p, id, stream, else_block),
        StmtKind::Switch { arms, .. } => arms.iter().all(|a| body_eligible(p, id, stream, &a.body)),
        StmtKind::Call {
            dst: Some(_),
            callee: Callee::Fn(target),
            args,
            ..
        } if *target == id => {
            matches!(args.as_slice(), [Arg::Shared(place), Arg::Value(_), tail @ ..]
            if place.local == LocalId(0)
            && (if stream { matches!(tail, [Arg::Mut(out)] if output_slot(out)) } else { tail.is_empty() })
            && matches!(place.proj.as_slice(), [
                Proj::Field(_), Proj::Variant(1), Proj::Field(0), Proj::Deref
            ]))
        }
        StmtKind::Call { callee: Callee::Fn(target), args, .. } if stream => {
            matches!(args.as_slice(), [Arg::Mut(out), Arg::Value(_)] if output_slot(out))
                && matches!(p.func(*target).intrinsic,
                    Some(Intrinsic::Heap(HeapOp::VecTryReserve | HeapOp::VecPush)))
        }
        _ => false,
    })
}

pub(super) fn eligible(p: &Program, id: FnId, f: &Func) -> bool {
    let [record, fuel, tail @ ..] = f.params.as_slice() else {
        return false;
    };
    let Some(body) = &f.body else { return false };
    let stream = match tail {
        [] => false,
        [out]
            if out.local == LocalId(2)
                && out.mode == ParamMode::RefMut
                && matches!(&f.locals[2].ty, Ty::Vec(t) if byte_row(t)) =>
        {
            // Preserve the ordinary path if the output's entry value can
            // be observed. Otherwise no vector snapshots are needed on descent.
            let mut uses_out = false;
            for d in &f.decreases {
                makoto_validate::build::visit_spec(d, &mut |s| {
                    uses_out |= matches!(s.kind, SpecKind::Local(LocalId(2)));
                });
            }
            if uses_out
                || f.ensures.iter().any(|c| super::uses_old(&c.prop))
                || super::body_needs_entry(body)
            {
                return false;
            }
            true
        }
        _ => return false,
    };
    record.mode == ParamMode::Ref
        && record.local == LocalId(0)
        && fuel.mode == ParamMode::Value
        && fuel.local == LocalId(1)
        && !f.partial
        && (f.effects.is_empty() || stream && f.effects == [Effect::Alloc])
        && !f.decreases.is_empty()
        && matches!(f.ret, Ty::Int(_) | Ty::Bool)
        && matches!(f.locals[0].ty, Ty::Struct(_))
        && f.locals[1].ty == Ty::Int(IntTy::U64)
        && f.locals[f.params.len()..].iter().all(|local| {
            !local.ghost
                && (matches!(local.ty, Ty::Bool)
                    || (stream && byte_row(&local.ty))
                    || matches!(local.ty, Ty::Int(t) if t.bits() <= 64))
        })
        && body_eligible(p, id, stream, body)
}

struct Saved<'p> {
    node: &'p Value,
    entry_fuel: Option<i128>,
    measure: Option<Result<Vec<BigInt>, Stop>>,
    dst: LocalId,
    blocks: usize,
    start: usize,
}

#[derive(Default)]
pub(super) struct Folds<'p> {
    saved: Vec<Saved<'p>>,
    // The type of each scalar is already known from the function's locals.
    // Leave uninitialized temporaries out of the suspended representation.
    scalars: Vec<(usize, i128)>,
    // Byte rows built before a child call are rare. Store just those
    // values with their depth and slot, leaving scalar frames compact.
    rows: Vec<(usize, usize, Slot<'p>)>,
}

impl<'p> Folds<'p> {
    pub(super) fn depth(&self) -> usize {
        self.saved.len()
    }

    pub(super) fn descend(
        &mut self,
        fr: &mut Frame<'p>,
        dst: LocalId,
        child: &'p Value,
        fuel: i128,
    ) -> X<()> {
        let Slot::Borrowed(node) = fr.slots[0] else {
            return internal("a fold needs a borrowed node");
        };
        let entry_fuel = match fr.entry.get(1) {
            Some(Slot::Val(Value::Int(v, IntTy::U64))) => Some(*v),
            None => None,
            _ => return internal("invalid fold entry measure"),
        };
        self.saved.push(Saved {
            node,
            entry_fuel,
            measure: fr.entry_measure.take(),
            dst,
            blocks: fr.conts.len(),
            start: self.scalars.len(),
        });
        for (i, slot) in fr.slots.iter_mut().enumerate().skip(1) {
            if i == 2 && fr.nparams == 3 {
                continue;
            }
            let v = match slot {
                Slot::Val(Value::Int(x, _)) => *x,
                Slot::Val(Value::Bool(x)) => i128::from(*x),
                Slot::Uninit => continue,
                _ if matches!(slot.value(), Some(Value::Array(_))) => {
                    self.rows
                        .push((self.depth(), i, std::mem::replace(slot, Slot::Uninit)));
                    continue;
                }
                _ => return internal("expected a scalar fold local"),
            };
            self.scalars.push((i, v));
        }
        // Keep the caller's block continuations, including the updated PC,
        // below the callee's root block. A return truncates to this boundary.
        let Some(stmts) = &fr.f.body else {
            return internal("a fold without a body");
        };
        fr.slots[fr.nparams..].fill(Slot::Uninit);
        fr.slots[0] = Slot::Borrowed(child);
        fr.slots[1] = Slot::Val(Value::Int(fuel, IntTy::U64));
        if entry_fuel.is_some() {
            fr.entry[..2].clone_from_slice(&fr.slots[..2]);
            if fr.nparams == 3 {
                fr.entry[2] = Slot::Uninit;
            }
        }
        fr.conts.push(Cont::Block { stmts, pc: 0 });
        Ok(())
    }

    pub(super) fn resume(&mut self, fr: &mut Frame<'p>, result: Value) -> X<()> {
        let Some(saved) = self.saved.pop() else {
            return internal("no suspended fold call");
        };
        fr.conts.truncate(saved.blocks);
        fr.entry_measure = saved.measure;
        if let Some(fuel) = saved.entry_fuel {
            fr.entry[0] = Slot::Borrowed(saved.node);
            fr.entry[1] = Slot::Val(Value::Int(fuel, IntTy::U64));
        }
        fr.slots[fr.nparams..].fill(Slot::Uninit);
        while self.rows.last().is_some_and(|row| row.0 > self.depth()) {
            let (_, i, slot) = self.rows.pop().unwrap();
            fr.slots[i] = slot;
        }
        fr.slots[0] = Slot::Borrowed(saved.node);
        for (i, v) in self.scalars.drain(saved.start..) {
            fr.slots[i] = Slot::Val(match fr.f.locals[i].ty {
                Ty::Int(t) => Value::Int(v, t),
                Ty::Bool => Value::Bool(v != 0),
                _ => return internal("invalid fold local type"),
            });
        }
        fr.slots[saved.dst.index()] = Slot::Val(result);
        Ok(())
    }
}

#[cfg(test)]
mod tests;
