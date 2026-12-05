//! Common representation guards and path-sensitive definedness of nested refinements.
//! The membership proposition itself always comes from the ordinary Ukehi renderer.

use super::definedness;
use crate::names::R;
use crate::render::{carrier, field_name, quant_guarded, refine_def, struct_def, wf, Env};
use crate::term::*;
use makoto_base::Span;
use makoto_core::{IntTy, Program, Ty, MAX_SCRATCH_BYTES};

#[derive(Clone, Copy, PartialEq)]
pub(super) enum Check { Base, Definedness }

/// In Base mode, retain shapes and word ranges and erase scalar refinements. In
/// Definedness mode, visit predicate operations on the path where membership needs them.
pub(super) fn check(p: &Program, t: &Ty, value: &Term, depth: u32, mode: Check) -> R<Term> {
    let span = Span::DUMMY;
    let base = mode == Check::Base;
    Ok(match t {
        Ty::Refined(id) => {
            let r = refine_def(p, *id, span)?;
            let inner = check(p, &r.base, value, depth, mode)?;
            if base { inner } else {
                let guards = conj(definedness(p, &[], &Env::for_self(value.clone()), &r.pred)?);
                if guards.is_true() { inner } else {
                    conj(vec![inner, imp_chain(vec![wf(p, &r.base, value, depth, span)?], guards)])
                }
            }
        }
        Ty::Struct(id) => {
            let s = struct_def(p, *id, span)?;
            let mut parts = Vec::new();
            for (i, f) in s.fields.iter().enumerate() {
                let (key, _) = field_name(p, *id, i as u32, span)?;
                parts.push(check(p, &f.ty, &Term::Proj(Box::new(value.clone()), key), depth, mode)?);
            }
            conj(parts)
        }
        Ty::Option(el) => {
            let w = Bv::new(format!("w{depth}"));
            let body = check(p, el, &w.var(), depth + 1, mode)?;
            let some = eq(value.clone(), app1("some", w.var()));
            quant_guarded(w, carrier(p, el, span)?, vec![some], body)
        }
        Ty::Array(el, _) | Ty::Slice(el) | Ty::Seq(el) => {
            let w = Bv::new(format!("w{depth}"));
            let len = seq_len(value.clone());
            let limit = match t { Ty::Array(_, n) if base => int(*n), _ => len.clone() };
            let elem = check(p, el, &seq_get(value.clone(), w.var()), depth + 1, mode)?;
            let bounds = vec![le(int(0), w.var()), lt(w.var(), limit)];
            let elements = quant_guarded(w, Carrier::Int, bounds, elem);
            match t {
                Ty::Array(_, n) if base => conj(vec![eq(len, int(*n)), elements]),
                Ty::Slice(_) if base => {
                    let cap = if **el == Ty::Int(IntTy::U8) { MAX_SCRATCH_BYTES } else { 65535 };
                    conj(vec![le(int(0), len.clone()), le(len, int(cap)), elements])
                }
                _ => elements,
            }
        }
        _ if base => wf(p, t.base(p), value, depth, span)?,
        _ => Term::True,
    })
}
