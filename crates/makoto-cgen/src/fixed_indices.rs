//! Resolve literal subscripts and already bounded indices of fixed arrays.
use crate::literal_inputs::LiteralInputs;
use crate::walk::{inputs, walk, LocalUse};
use crate::Mode;
use makoto_core::*;
use std::collections::BTreeSet;

#[derive(Default)]
pub(crate) struct FixedIndices {
    slots: Vec<Option<u32>>,
    bounded: BTreeSet<Site>,
}

impl FixedIndices {
    pub(crate) fn get(&self, slot: LocalId) -> Option<u32> {
        self.slots.get(slot.index()).copied().flatten()
    }

    pub(crate) fn bounded(&self, site: Site) -> bool {
        self.bounded.contains(&site)
    }

    pub(crate) fn analyze(
        p: &Program,
        f: &Func,
        body: &Block,
        mode: Mode,
        retain_slots: bool,
    ) -> Self {
        let constants = LiteralInputs::new(f, body);
        let mut slots = Vec::new();
        let mut bounded = BTreeSet::new();
        let mut has_index_binding = false;
        walk(body, &mut |s, _| {
            if let StmtKind::Let {
                dst,
                rv:
                    Rvalue::Use(Operand::Const(_))
                    | Rvalue::Binary {
                        op: BinOp::BitAnd | BinOp::Rem | BinOp::Add | BinOp::AddWrap,
                        ..
                    },
            } = &s.kind
            {
                has_index_binding |= f.locals[dst.index()].ty == Ty::Int(IntTy::Usize);
            }
            if let StmtKind::BoundsCheck { dst, index, place } = &s.kind {
                // In validated Core every immutable copy chain starts at an earlier
                // binding. Avoid indexing all producers in dynamic-only functions.
                if !has_index_binding && matches!(index, Operand::Copy(_)) {
                    return Some(());
                }
                if let Some(len) = fixed_length(p, f, place) {
                    if let Some(n) = constants.literal(index) {
                        // The services emitter uses the saved slot even for
                        // literal projections. Never remove that declaration.
                        if retain_slots {
                            if n < u64::from(len) {
                                bounded.insert(s.site);
                            }
                            return Some(());
                        }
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
                    } else if constants
                        .index_bound(index)
                        .is_some_and(|max| max < u64::from(len))
                    {
                        // Retain the original computation (and any faults) and
                        // bind its result at this site, even for non-index uses.
                        bounded.insert(s.site);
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
        Self { slots, bounded }
    }
}

fn fixed_length(p: &Program, f: &Func, place: &Place) -> Option<u32> {
    let mut ty = &f.locals[place.local.index()].ty;
    for projection in &place.proj {
        ty = match (projection, ty) {
            (Proj::Field(i), Ty::Struct(id)) => {
                let TypeDef::Struct(def) = p.ty(*id) else {
                    return None;
                };
                &def.fields.get(*i as usize)?.ty
            }
            // Only inspect the element type. The outer access has its
            // own independent bounds binding, even for a slice of arrays.
            (Proj::Index(_), Ty::Array(elem, _) | Ty::Slice(elem)) => elem,
            _ => return None,
        };
    }
    if let Ty::Array(_, len) = ty {
        Some(*len)
    } else {
        None
    }
}
