//! Predicate evaluation triggered by coercions can recurse without calling a
//! spec function. Such calls have no measure or structural decrease check.

use crate::build::visit_spec;
use makoto_core::{Program, SpecKind, Ty, TypeDef};
use std::collections::BTreeSet;

fn chain<'a>(p: &'a Program, mut ty: &'a Ty) -> BTreeSet<usize> {
    let mut ids = BTreeSet::new();
    while let Ty::Refined(id) = ty {
        let Some(TypeDef::Refine(r)) = p.types.get(id.index()) else {
            break;
        };
        if !ids.insert(id.index()) {
            break; // Cyclic aliases are diagnosed separately by type formation.
        }
        ty = &r.base;
    }
    ids
}

/// The predicates checked directly by each refinement, indexed by Core type.
/// Coercions check precisely the named refinements the operand lacks. Include
/// coercions inside constructor operands, literal trees and binder bounds.
/// Reading an already refined field does not invoke its predicate, including
/// a recursive record's child behind an optional box.
pub fn predicate_dependencies(p: &Program) -> Vec<BTreeSet<usize>> {
    let mut edges = vec![BTreeSet::new(); p.types.len()];
    for (i, ty) in p.types.iter().enumerate() {
        let TypeDef::Refine(r) = ty else { continue };
        visit_spec(&r.pred, &mut |e| {
            if let SpecKind::Coerce(value) = &e.kind {
                let target = chain(p, &e.ty);
                let source = chain(p, &value.ty);
                edges[i].extend(target.difference(&source).copied());
            }
        });
    }
    edges
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{build::*, validate_partial};
    use makoto_core::{Binder, BoundId, IntTy, Spec, TypeId};

    const BYTE: Ty = Ty::Int(IntTy::U8);

    fn rejects_cycle(p: &Program) {
        let errors = validate_partial(p).unwrap_err();
        assert!(
            errors
                .iter()
                .all(|d| d.code == "E0910" && d.message.contains("refinement predicate")),
            "{errors:?}"
        );
    }

    #[test]
    fn constructor_in_a_range_bound_cannot_reenter_its_predicate() {
        let mut pb = ProgramBuilder::new("direct");
        let record = pb.add_struct("m", "Fields", &[("x", BYTE)], false);
        let id = TypeId(pb.program().types.len() as u32);
        let raw = s_struct(record, vec![s_field(s_self(Ty::Struct(record)), 0, BYTE)]);
        let upper = s_lift(s_field(s_coerce(raw, Ty::Refined(id)), 0, BYTE));
        let i = Binder {
            id: BoundId(0),
            name: "i".into(),
            ty: Ty::MathInt,
            range: Some(Box::new((s_int(0), upper))),
        };
        assert_eq!(
            pb.add_refine("m", "Checked", Ty::Struct(record), s_forall(vec![i], s_bool(true))),
            id
        );
        rejects_cycle(&pb.finish());
    }

    fn checks(ty: Ty, target: TypeId) -> Spec {
        s_ge(s_lift(s_coerce(s_self(ty), Ty::Refined(target))), s_int(0))
    }

    #[test]
    fn mutual_checks_and_hidden_base_checks_are_cycles() {
        for through_base in [false, true] {
            let mut pb = ProgramBuilder::new("mutual");
            let a = TypeId(pb.program().types.len() as u32);
            let b = TypeId(a.0 + 1);
            assert_eq!(pb.add_refine("m", "A", BYTE, checks(BYTE, b)), a);
            if through_base {
                // A check of B from a raw byte must first check A.
                pb.add_refine("m", "B", Ty::Refined(a), s_bool(true));
            } else {
                pb.add_refine("m", "B", BYTE, checks(BYTE, a));
            }
            rejects_cycle(&pb.finish());
        }
    }

    #[test]
    fn strengthening_an_already_refined_value_checks_only_the_new_predicate() {
        let mut pb = ProgramBuilder::new("strengthen");
        let a = pb.add_refine("m", "A", BYTE, s_bool(true));
        let b = pb.add_refine("m", "B", Ty::Refined(a), s_bool(true));
        let c = pb.add_refine("m", "C", Ty::Refined(a), checks(Ty::Refined(a), b));
        let p = pb.finish();
        validate_partial(&p).unwrap();
        assert_eq!(predicate_dependencies(&p)[c.index()], BTreeSet::from([b.index()]));
    }

    #[test]
    fn observing_an_optional_owned_child_is_structural() {
        let mut pb = ProgramBuilder::new("history");
        let node = TypeId(pb.program().types.len() as u32 + 1);
        let child = Ty::Box(Box::new(Ty::Refined(node)));
        let link = Ty::Option(Box::new(child.clone()));
        let record = pb.add_struct("m", "Fields", &[("rest", link.clone())], false);
        let pred = s_eq(s_field(s_self(Ty::Struct(record)), 0, link), s_none(child));
        assert_eq!(pb.add_refine("m", "Node", Ty::Struct(record), pred), node);
        let p = pb.finish();
        validate_partial(&p).unwrap();
        assert!(predicate_dependencies(&p)[node.index()].is_empty());
    }
}
