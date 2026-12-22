//! Dependencies of a specification declaration, including the predicates
//! required to check its typed arguments, body, result and domain.
use crate::build::visit_spec;
use makoto_core::{Program, Spec, SpecFnId, SpecKind, SpecPattern, Ty, TypeDef, TypeId};
use std::collections::BTreeSet;

#[derive(Default)]
struct Dependencies {
    calls: BTreeSet<usize>,
    seen: BTreeSet<TypeId>,
    pending: Vec<TypeId>,
}

impl Dependencies {
    // Work through named types iteratively. An owned recursive record can
    // lead back to itself, and an enum can share the same type in many arms.
    fn collect_type(&mut self, ty: &Ty) {
        match ty {
            Ty::Struct(id) | Ty::Enum(id) | Ty::Refined(id) => {
                if self.seen.insert(*id) {
                    self.pending.push(*id);
                }
            }
            Ty::Array(t, _)
            | Ty::Slice(t)
            | Ty::Seq(t)
            | Ty::Option(t)
            | Ty::Box(t)
            | Ty::Shared(t)
            | Ty::Vec(t)
            | Ty::MathSet(t) => self.collect_type(t),
            Ty::MathMap(key, value) => {
                self.collect_type(key);
                self.collect_type(value);
            }
            // Handles carry no logical value. Their protected contents are
            // checked separately at the operations that access them.
            Ty::Mutex(_)
            | Ty::Atomic(_)
            | Ty::Task(_)
            | Ty::Unit
            | Ty::Bool
            | Ty::Int(_)
            | Ty::MathInt
            | Ty::BigInt
            | Ty::BigUint
            | Ty::MathNat => {}
        }
    }

    fn collect_expression(&mut self, expr: &Spec, direct_recursion: Option<SpecFnId>) {
        visit_spec(expr, &mut |node| {
            // Include intermediate types, in particular refinement coercions
            // in call arguments. Unused binders still have a type guard.
            self.collect_type(&node.ty);
            match &node.kind {
                SpecKind::Call(callee, _) if Some(*callee) != direct_recursion => {
                    self.calls.insert(callee.index());
                }
                SpecKind::Forall(bs, _) | SpecKind::Exists(bs, _) => {
                    for b in bs {
                        self.collect_type(&b.ty);
                    }
                }
                SpecKind::Let(b, _, _) => self.collect_type(&b.ty),
                SpecKind::Match(_, arms) => {
                    for arm in arms {
                        match &arm.pattern {
                            SpecPattern::Some(Some(b)) => self.collect_type(&b.ty),
                            SpecPattern::Bind { binders, .. } => {
                                for b in binders.iter().flatten() {
                                    self.collect_type(&b.ty);
                                }
                            }
                            _ => {}
                        }
                    }
                }
                _ => {}
            }
        });
    }

    fn collect_predicates(&mut self, program: &Program) {
        while let Some(id) = self.pending.pop() {
            match program.types.get(id.index()) {
                Some(TypeDef::Refine(r)) => {
                    self.collect_type(&r.base);
                    self.collect_expression(&r.pred, None);
                }
                Some(TypeDef::Struct(s)) => {
                    for field in &s.fields {
                        self.collect_type(&field.ty);
                    }
                }
                Some(TypeDef::Enum(e)) => {
                    for k in 0..e.variants.len() as u32 {
                        for payload in e.payload(k) {
                            self.collect_type(payload);
                        }
                    }
                }
                None => {} // Diagnosed by the type validator.
            }
        }
    }
}

/// The spec functions required by each declaration, in Core table order.
/// Only syntactic self calls in a recursive body have decrease obligations.
/// A self edge remaining in this graph is always an invalid cycle, even if
/// the same declaration also contains a legitimate decreasing call.
pub fn spec_dependencies(program: &Program) -> Vec<BTreeSet<usize>> {
    program
        .spec_fns
        .iter()
        .enumerate()
        .map(|(i, f)| {
            let mut deps = Dependencies::default();
            for id in &f.params {
                if let Some(param) = f.locals.get(id.index()) {
                    deps.collect_type(&param.ty);
                }
            }
            deps.collect_type(&f.ret);
            for requirement in &f.requires {
                deps.collect_expression(&requirement.prop, None);
            }
            for measure in &f.decreases {
                deps.collect_expression(measure, None);
            }
            let direct = (f.recursive && !f.decreases.is_empty()).then_some(SpecFnId(i as u32));
            deps.collect_expression(&f.body, direct);
            deps.collect_predicates(program);
            deps.calls
        })
        .collect()
}
