//! Substitute a fixed array's literal subscript when its bounds behavior is known.
use crate::literal_inputs::LiteralInputs;
use crate::walk::{inputs, walk, LocalUse};
use crate::Mode;
use makoto_core::*;

#[derive(Default)]
pub(crate) struct FixedIndices(Vec<Option<u32>>);

impl FixedIndices {
    pub(crate) fn get(&self, slot: LocalId) -> Option<u32> {
        self.0.get(slot.index()).copied().flatten()
    }

    pub(crate) fn analyze(p: &Program, f: &Func, body: &Block, mode: Mode) -> Self {
        let constants = LiteralInputs::new(f, body);
        let mut slots = Vec::new();
        let mut has_literal_binding = false;
        walk(body, &mut |s, _| {
            if let StmtKind::Let { dst, rv: Rvalue::Use(Operand::Const(_)) } = &s.kind {
                has_literal_binding |= f.locals[dst.index()].ty == Ty::Int(IntTy::Usize);
            }
            if let StmtKind::BoundsCheck { dst, index, place } = &s.kind {
                // In validated Core every immutable copy chain starts at an earlier
                // binding. Avoid indexing all producers in dynamic-only functions.
                if !has_literal_binding && matches!(index, Operand::Copy(_)) {
                    return Some(());
                }
                if let Some(len) = fixed_length(p, f, place) {
                    if let Some(n) = constants.literal(index) {
                        let subscript = if n < u64::from(len) {
                            n as u32
                        } else if mode == Mode::Release {
                            // Preserve the defined release fallback for all inputs.
                            n.checked_rem(u64::from(len)).unwrap_or(0) as u32
                        } else {
                            // Checked faults retain their original site and order.
                            return Some(());
                        };
                        if slots.is_empty() {
                            slots.resize(f.locals.len(), None);
                        }
                        slots[dst.index()] = Some(subscript);
                    }
                }
            }
            Some(())
        });
        if !slots.is_empty() {
            // A checked index in validated Core has one producer, but arbitrary
            // Core may also return or borrow that slot. Retain its full binding
            // whenever the value is used outside an element projection.
            walk(body, &mut |s, _| {
                inputs(s, |id, usage| {
                    if usage == LocalUse::Value {
                        slots[id.index()] = None;
                    }
                });
                Some(())
            });
        }
        Self(slots)
    }
}

fn fixed_length(p: &Program, f: &Func, place: &Place) -> Option<u32> {
    let mut ty = &f.locals[place.local.index()].ty;
    for projection in &place.proj {
        let (Proj::Field(i), Ty::Struct(id)) = (projection, ty) else {
            return None;
        };
        let TypeDef::Struct(def) = p.ty(*id) else {
            return None;
        };
        ty = &def.fields.get(*i as usize)?.ty;
    }
    if let Ty::Array(_, len) = ty {
        Some(*len)
    } else {
        None
    }
}
