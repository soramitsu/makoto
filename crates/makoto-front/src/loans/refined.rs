//! A mutable loan below a refinement needs the new component value in the callee's
//! contract (ch. 02 §11.4). Ukehi still proves the enclosing predicates at the call
//! (ch. 04 §9.4). Check resolved places and formals after all call IDs are final.

use crate::{codes, shimenawa};
use makoto_base::{Diagnostic, Diagnostics};
use makoto_core::*;
use std::collections::{BTreeMap, BTreeSet};

/// Only proper prefixes participate. Lending a whole refined value preserves
/// its type and its own implicit postcondition.
fn refined_parent<'a>(p: &'a Program, caller: &Func, place: &Place) -> Option<&'a QName> {
    let mut ty = &caller.locals[place.local.index()].ty;
    let mut path = place.proj.iter();
    while let Some(projection) = path.next() {
        if let Ty::Refined(id) = ty {
            return Some(p.ty(*id).name());
        }
        ty = match (ty, projection) {
            (Ty::Struct(id), Proj::Field(i)) => {
                let TypeDef::Struct(s) = p.ty(*id) else { return None };
                &s.fields.get(*i as usize)?.ty
            }
            (Ty::Array(elem, _) | Ty::Slice(elem) | Ty::Vec(elem), Proj::Index(_)) => elem,
            (Ty::Box(elem) | Ty::Shared(elem), Proj::Deref) => elem,
            // In-place bindings project the active variant's payload record and then a field.
            (Ty::Enum(id), Proj::Variant(k)) => {
                let (TypeDef::Enum(e), Some(Proj::Field(i))) = (p.ty(*id), path.next()) else { return None };
                e.payload(*k).get(*i as usize)?
            }
            (Ty::Option(elem), Proj::Variant(1)) if matches!(path.next(), Some(Proj::Field(0))) => elem,
            // Ranges are terminal. The Core validator rejects ill-typed paths.
            _ => return None,
        };
    }
    None
}

/// A value-preserving lift, refinement change or array/slice view still
/// identifies the complete parameter. A field or a length alone does not.
fn whole(e: &Spec, local: LocalId) -> bool {
    match &e.kind {
        SpecKind::Local(l) => *l == local,
        SpecKind::Lift(x) | SpecKind::Coerce(x) => whole(x, local),
        SpecKind::View(x) if matches!(x.ty, Ty::Array(..) | Ty::Slice(_)) => whole(x, local),
        _ => false,
    }
}

/// Entry values, the result and previously determined outputs can be used to
/// specify another output. In particular, x == x and x == y == x determine neither.
fn determined(e: &Spec, unknown: &BTreeSet<LocalId>) -> bool {
    match &e.kind {
        SpecKind::Old(_) => true,
        SpecKind::Local(l) => !unknown.contains(l),
        _ => shimenawa::children(e).into_iter().all(|child| determined(child, unknown)),
    }
}

/// Recognise explicit equations and Boolean postconditions. A conditional must
/// give a value on every path, with the choice itself already determined.
fn defines(e: &Spec, x: LocalId, unknown: &BTreeSet<LocalId>) -> bool {
    use SpecBinOp::{And, Eq, Iff};
    use SpecKind::*;
    match &e.kind {
        Binary(And, a, b) => defines(a, x, unknown) || defines(b, x, unknown),
        Binary(Eq | Iff, a, b) => (whole(a, x) && determined(b, unknown)) || (whole(b, x) && determined(a, unknown)),
        If(c, a, b) => determined(c, unknown) && defines(a, x, unknown) && defines(b, x, unknown),
        Match(s, arms) => determined(s, unknown) && !arms.is_empty() && arms.iter().all(|a| defines(&a.body, x, unknown)),
        Let(_, value, body) => determined(value, unknown) && defines(body, x, unknown),
        Not(a) => whole(a, x),
        _ => whole(e, x),
    }
}

fn unspecified(f: &Func) -> BTreeSet<LocalId> {
    let mut unknown: BTreeSet<_> = f.params.iter().filter(|p| p.mode == ParamMode::RefMut).map(|p| p.local).collect();
    loop {
        let before = unknown.len();
        for p in &f.params {
            if unknown.contains(&p.local) && f.ensures.iter().any(|c| c.origin != ClauseOrigin::Refinement && defines(&c.prop, p.local, &unknown)) {
                unknown.remove(&p.local);
            }
        }
        if unknown.len() == before {
            return unknown;
        }
    }
}

pub(crate) fn check_component_contracts(p: &Program) -> Result<(), Diagnostics> {
    let mut diags = Diagnostics::new();
    let mut cache = BTreeMap::new();
    for caller in &p.fns {
        shimenawa::visit_calls(caller, &mut |id, args, span| {
            let callee = p.func(id);
            let params = callee.params.iter().filter(|param| param.mode != ParamMode::Ghost);
            for (arg, param) in args.iter().zip(params) {
                let Arg::Mut(place) = arg else { continue };
                let Some(parent) = refined_parent(p, caller, place) else { continue };
                if !cache.entry(id).or_insert_with(|| unspecified(callee)).contains(&param.local) {
                    continue;
                }
                let local = &callee.locals[param.local.index()];
                let name = match &local.origin {
                    LocalOrigin::Source { name, .. } => name.clone(),
                    LocalOrigin::Temp(_) => format!("argument {}", param.local.index() + 1),
                };
                diags.push(
                    Diagnostic::error(
                        codes::COMPONENT_POSTCONDITION,
                        span,
                        format!(
                            "cannot lend a component of `{parent}` exclusively: `{}` must specify the final value of `{name}` in `ensures`",
                            callee.name
                        ),
                    )
                    .with_label(local.span, "this parameter receives the mutable component"),
                );
            }
        });
    }
    if diags.has_errors() {
        Err(diags)
    } else {
        Ok(())
    }
}
