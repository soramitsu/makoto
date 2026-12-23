//! Storage occupied by one vector element on the supported 64-bit C targets.
//! Use the emitted representations in makoto-cgen/src/layout.rs. In particular,
//! the interpreter's Value and the objects behind pointers have different sizes.

use makoto_core::{Program, Ty, TypeDef, TypeId};
use std::collections::BTreeMap;

#[derive(Clone, Copy)]
struct Layout {
    size: u64,
    align: u64,
}

impl Layout {
    const fn scalar(bytes: u64) -> Self {
        Self {
            size: bytes,
            align: bytes,
        }
    }

    fn padded(self) -> Option<Self> {
        Some(Self {
            size: self.size.checked_next_multiple_of(self.align)?,
            ..self
        })
    }

    fn record(fields: impl IntoIterator<Item = Option<Self>>) -> Option<Self> {
        let mut record = Self { size: 0, align: 1 };
        for field in fields {
            let field = field?;
            let offset = record.size.checked_next_multiple_of(field.align)?;
            record.size = offset.checked_add(field.size)?;
            record.align = record.align.max(field.align);
        }
        // Empty records and zero-length arrays have a one-byte sentinel.
        record.size = record.size.max(1);
        record.padded()
    }

    fn union(arms: impl IntoIterator<Item = Option<Self>>) -> Option<Self> {
        let mut union = Self::scalar(1);
        for arm in arms {
            let arm = arm?;
            union.size = union.size.max(arm.size);
            union.align = union.align.max(arm.align);
        }
        union.padded()
    }
}

/// Shared subrecords can occur exponentially often in a by-value type tree.
/// Cache each nominal type once per execution, including oversized layouts.
#[derive(Default)]
pub(crate) struct Layouts(BTreeMap<TypeId, Option<Layout>>);

impl Layouts {
    /// A layout exceeding u64 cannot fit even one element in the heap budget.
    pub(crate) fn stride(&mut self, p: &Program, element: &Ty) -> Option<u64> {
        self.layout(p, element).map(|layout| layout.size)
    }

    fn layout(&mut self, p: &Program, ty: &Ty) -> Option<Layout> {
        use Layout as L;
        match ty {
            Ty::Unit | Ty::Bool | Ty::Array(_, 0) => Some(L::scalar(1)),
            Ty::BigInt | Ty::BigUint => Some(L { size: 16, align: 8 }),
            Ty::Int(t) => Some(L::scalar(u64::from(t.bits() / 8))),
            Ty::Array(element, n) => {
                let elem = self.layout(p, element)?;
                Some(L {
                    size: elem.size.checked_mul(u64::from(*n))?,
                    ..elem
                })
            }
            Ty::Slice(_) => Some(L { size: 16, align: 8 }),
            Ty::Vec(_) => Some(L { size: 24, align: 8 }),
            Ty::Box(_) | Ty::Shared(_) | Ty::Task(_) => Some(L::scalar(8)),
            Ty::Atomic(t) => self.layout(p, t),
            Ty::Mutex(t) => L::record([Some(L::scalar(4)), self.layout(p, t)]),
            Ty::Option(t) => {
                if matches!(t.base(p), Ty::Box(_) | Ty::Shared(_)) {
                    Some(L::scalar(8))
                } else {
                    L::record([Some(L::scalar(1)), self.layout(p, t)])
                }
            }
            Ty::Struct(id) | Ty::Enum(id) | Ty::Refined(id) => {
                if let Some(layout) = self.0.get(id) {
                    return *layout;
                }
                let layout = match p.ty(*id) {
                    TypeDef::Refine(r) => self.layout(p, &r.base),
                    TypeDef::Struct(s) => L::record(s.fields.iter().map(|f| self.layout(p, &f.ty))),
                    TypeDef::Enum(e) if !e.has_payloads() => Some(L::scalar(4)),
                    TypeDef::Enum(e) => {
                        // Each arm is a struct. Round the union's largest size up
                        // to its strictest alignment before adding the u32 tag.
                        let arms = e
                            .payloads
                            .iter()
                            .map(|fields| L::record(fields.iter().map(|t| self.layout(p, t))));
                        L::record([Some(L::scalar(4)), L::union(arms)])
                    }
                };
                self.0.insert(*id, layout);
                layout
            }
            Ty::MathInt | Ty::MathNat | Ty::Seq(_) | Ty::MathMap(..) | Ty::MathSet(_) => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use makoto_core::IntTy::{U128, U16, U64, U8};
    use makoto_validate::build::{s_bool, ProgramBuilder};

    #[test]
    fn strides_include_field_padding_tail_padding_and_niches() {
        let mut b = ProgramBuilder::new("stride");
        let empty = b.add_struct("m", "Empty", &[], true);
        let padded = b.add_struct(
            "m",
            "Padded",
            &[("a", Ty::Bool), ("b", Ty::Int(U64)), ("c", Ty::Int(U16))],
            true,
        );
        let flag = b.add_enum("m", "Flag", &["A", "B"]);
        let tagged = b.add_payload_enum(
            "m",
            "Tagged",
            &[
                ("Long", vec![Ty::byte_array(17)]),
                ("Aligned", vec![Ty::Int(U128)]),
                ("Nothing", vec![]),
            ],
        );
        let ptr = b.add_refine("m", "Ptr", Ty::Box(Box::new(Ty::Unit)), s_bool(true));
        let p = b.finish();
        let mut layouts = Layouts::default();
        for (t, expected) in [
            (Ty::Unit, 1),
            (Ty::Struct(empty), 1),
            (Ty::Struct(padded), 24),
            (Ty::Enum(flag), 4),
            (Ty::Enum(tagged), 48),
            (Ty::Array(Box::new(Ty::Struct(padded)), 3), 72),
            (Ty::Array(Box::new(Ty::Int(U128)), 0), 1),
            (Ty::Option(Box::new(Ty::Refined(ptr))), 8),
            (Ty::Option(Box::new(Ty::Shared(Box::new(Ty::Int(U64))))), 8),
            (Ty::Option(Box::new(Ty::Vec(Box::new(Ty::Int(U8))))), 32),
            (Ty::Mutex(Box::new(Ty::Int(U64))), 16),
            (Ty::Atomic(Box::new(Ty::Int(U16))), 2),
            (Ty::Task(Box::new(Ty::Int(U128))), 8),
        ] {
            assert_eq!(layouts.stride(&p, &t), Some(expected), "{t:?}");
        }
    }

    #[test]
    fn oversized_layouts_do_not_wrap_or_expand_shared_subtrees() {
        let mut b = ProgramBuilder::new("large");
        let mut ty = Ty::Bool;
        for i in 1..=65 {
            ty = Ty::Struct(b.add_struct(
                "m",
                &format!("Pair{i}"),
                &[("a", ty.clone()), ("b", ty)],
                true,
            ));
        }
        let p = b.finish();
        let mut layouts = Layouts::default();
        assert_eq!(layouts.stride(&p, &ty), None);
        assert_eq!(layouts.stride(&p, &Ty::Box(Box::new(ty))), Some(8));
    }
}
