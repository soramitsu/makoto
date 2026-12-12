//! `MakotoPkg/Defs.lean` (appendix A1 §1, §3, §7).

use crate::names::{self, shape, R, U_DEFS_ORDER, U_PRINT};
use crate::render::*;
use crate::term::*;
use makoto_base::{Diagnostic, Span};
use makoto_core::*;
use std::collections::BTreeSet;

pub(crate) const DEFS_PROLOGUE: &str = "import Makoto.Prelude\nimport Makoto.Proof.Termination\n\nnamespace MakotoPkg\nnoncomputable section\n";
pub(crate) const DEFS_FOOTER: &str = "end\nend MakotoPkg\n";
pub(crate) const GOALS_PROLOGUE: &str = "import MakotoPkg.Defs\n\nnamespace MakotoPkg.Goals\n";
pub(crate) const GOALS_FOOTER: &str = "end MakotoPkg.Goals\n";

/// Assemble a module: prologue, blocks (each ending in one LF), footer, with exactly one
/// empty line between consecutive parts (A1 §1).
pub(crate) fn module(prologue: &str, blocks: &[String], footer: &str) -> String {
    let mut out = String::from(prologue);
    for b in blocks {
        out.push('\n');
        out.push_str(b);
    }
    out.push('\n');
    out.push_str(footer);
    out
}

fn print_err(span: Span, e: PrintError) -> Diagnostic {
    Diagnostic::error(U_PRINT, span, format!("a generated term could not be printed: {}", e.0))
}

/// Named types a type refers to (structs and enums, through aggregates and refinements).
fn type_deps(p: &Program, t: &Ty, out: &mut BTreeSet<usize>, span: Span) -> R<()> {
    match t {
        Ty::Struct(id) | Ty::Enum(id) => {
            out.insert(id.index());
        }
        Ty::Refined(id) => type_deps(p, &refine_def(p, *id, span)?.base, out, span)?,
        Ty::Array(e, _) | Ty::Slice(e) | Ty::Seq(e) | Ty::Option(e) => type_deps(p, e, out, span)?,
        Ty::Box(e) | Ty::Shared(e) | Ty::Vec(e) | Ty::MathSet(e) => type_deps(p, e, out, span)?,
        Ty::MathMap(k, v) => {
            type_deps(p, k, out, span)?;
            type_deps(p, v, out, span)?;
        }
        _ => {}
    }
    Ok(())
}

/// Spec functions a specification expression calls.
fn spec_calls(e: &Spec, out: &mut BTreeSet<usize>) {
    makoto_validate::build::visit_spec(e, &mut |n| {
        if let SpecKind::Call(f, _) = &n.kind {
            out.insert(f.index());
        }
        // Binder types can carry refinements whose predicates call spec functions; those are
        // reached through `ty_spec_calls` by the caller for parameters only. Quantifier
        // binders' `wf` is inline in the body, so trace it here as well.
    });
}

/// Spec functions reachable from the refinement predicates of a type.
fn ty_spec_calls(p: &Program, t: &Ty, out: &mut BTreeSet<usize>, seen: &mut BTreeSet<usize>) {
    match t {
        Ty::Refined(id) => {
            if seen.insert(id.index()) {
                if let Some(TypeDef::Refine(r)) = p.types.get(id.index()) {
                    spec_calls(&r.pred, out);
                    ty_spec_calls(p, &r.base, out, seen);
                }
            }
        }
        Ty::Struct(id) => {
            if seen.insert(id.index()) {
                if let Some(TypeDef::Struct(s)) = p.types.get(id.index()) {
                    for f in &s.fields {
                        ty_spec_calls(p, &f.ty, out, seen);
                    }
                }
            }
        }
        Ty::Array(e, _) | Ty::Slice(e) | Ty::Seq(e) | Ty::Option(e) | Ty::MathSet(e) => ty_spec_calls(p, e, out, seen),
        Ty::MathMap(k, v) => {
            ty_spec_calls(p, k, out, seen);
            ty_spec_calls(p, v, out, seen);
        }
        _ => {}
    }
}

/// Quantifier, `let` and pattern binder types inside an expression.
fn binder_types(e: &Spec, out: &mut Vec<Ty>) {
    makoto_validate::build::visit_spec(e, &mut |n| match &n.kind {
        SpecKind::Forall(bs, _) | SpecKind::Exists(bs, _) => out.extend(bs.iter().map(|b| b.ty.clone())),
        SpecKind::Let(b, _, _) => out.push(b.ty.clone()),
        SpecKind::Match(_, arms) => {
            for a in arms {
                if let SpecPattern::Some(Some(b)) = &a.pattern {
                    out.push(b.ty.clone());
                }
                if let SpecPattern::Bind { binders, .. } = &a.pattern {
                    out.extend(binders.iter().flatten().map(|b| b.ty.clone()));
                }
            }
        }
        _ => {}
    });
}

/// The dependency-ready order with the smallest table index first (A1 §1).
fn ready_order(n: usize, deps: &[BTreeSet<usize>], what: &str) -> R<Vec<usize>> {
    let mut done = vec![false; n];
    let mut order = Vec::new();
    while order.len() < n {
        let next = (0..n).find(|&i| !done[i] && deps[i].iter().all(|d| *d == i || done[*d]));
        match next {
            Some(i) => {
                done[i] = true;
                order.push(i);
            }
            None => {
                return Err(Diagnostic::error(U_DEFS_ORDER, Span::DUMMY, format!("the {what} have no dependency-ready order (a cycle)")))
            }
        }
    }
    Ok(order)
}

/// The text of `MakotoPkg/Defs.lean`.
pub(crate) fn defs_text(p: &Program) -> R<String> {
    let mut blocks = Vec::new();
    // Phase 1: struct and enum carriers.
    let nt = p.types.len();
    let mut tdeps = vec![BTreeSet::new(); nt];
    for (i, t) in p.types.iter().enumerate() {
        if let TypeDef::Struct(s) = t {
            for f in &s.fields {
                type_deps(p, &f.ty, &mut tdeps[i], s.span)?;
            }
        }
        if let TypeDef::Enum(e) = t {
            for k in 0..e.variants.len() as u32 {
                for f in e.payload(k) {
                    type_deps(p, f, &mut tdeps[i], e.span)?;
                }
            }
        }
    }
    let mut helpers = Vec::new();
    for i in ready_order(nt, &tdeps, "struct and enum types")? {
        let id = TypeId(i as u32);
        match &p.types[i] {
            TypeDef::Struct(s) => {
                let tail = recursive::tail(p, id, s)?;
                if tail.is_none() && tdeps[i].contains(&i) {
                    return Err(shape(s.span, "a recursive type without a single Option<Box<Self>> field"));
                }
                blocks.push(struct_block(p, id, s, tail.is_some())?);
                if let Some(tail) = tail {
                    helpers.push(recursive::helper(p, id, s, tail)?);
                }
            }
            TypeDef::Enum(e) if tdeps[i].contains(&i) => return Err(shape(e.span, "a recursive type through an enum")),
            TypeDef::Enum(e) if e.has_payloads() => blocks.push(payload_enum_block(p, id, e)?),
            TypeDef::Enum(e) => blocks.push(enum_block(e)?),
            TypeDef::Refine(_) => {}
        }
    }
    // A field predicate can mention constructors of other types. All carriers are now in scope.
    blocks.extend(helpers);
    // Phase 2: spec functions.
    let ns = p.spec_fns.len();
    let mut sdeps = vec![BTreeSet::new(); ns];
    for (i, sf) in p.spec_fns.iter().enumerate() {
        let d = &mut sdeps[i];
        for c in &sf.requires {
            spec_calls(&c.prop, d);
        }
        for m in &sf.decreases {
            spec_calls(m, d);
        }
        spec_calls(&sf.body, d);
        let mut seen = BTreeSet::new();
        for prm in &sf.params {
            if let Some(l) = sf.locals.get(prm.index()) {
                ty_spec_calls(p, &l.ty, d, &mut seen);
            }
        }
        ty_spec_calls(p, &sf.ret, d, &mut seen);
        let mut tys = Vec::new();
        binder_types(&sf.body, &mut tys);
        for t in &tys {
            ty_spec_calls(p, t, d, &mut seen);
        }
        d.retain(|x| *x < ns);
    }
    for i in ready_order(ns, &sdeps, "spec functions")? {
        blocks.push(spec_fn_block(p, &p.spec_fns[i])?);
    }
    Ok(module(DEFS_PROLOGUE, &blocks, DEFS_FOOTER))
}

fn struct_block(p: &Program, id: TypeId, s: &StructDef, recursive: bool) -> R<String> {
    let m = names::ident(&s.name.module, "module", s.span)?;
    let n = names::type_component(&s.name.name, s.origin, s.span)?;
    let mut pr = Printer::new();
    pr.push_str(&format!("structure m_{m}.T_{n} where\n"));
    for (i, f) in s.fields.iter().enumerate() {
        pr.push_str(&format!("  f_{} : ", names::field_component(s, i, s.span)?));
        pr.carrier(&carrier(p, &f.ty, s.span)?);
        pr.push_str("\n");
    }
    if recursive {
        pr.push_str(&format!("instance : DecidableEq MakotoPkg.m_{m}.T_{n} := Classical.typeDecidableEq _\n"));
    } else {
        pr.push_str("deriving DecidableEq\n");
    }
    pr.push_str(&format!("instance : Inhabited MakotoPkg.m_{m}.T_{n} :=\n  ⟨"));
    pr.term(&default_term(p, &Ty::Struct(id), s.span)?).map_err(|e| print_err(s.span, e))?;
    pr.push_str("⟩\n");
    Ok(pr.finish())
}

fn enum_block(e: &EnumDef) -> R<String> {
    let m = names::ident(&e.name.module, "module", e.span)?;
    let n = names::type_component(&e.name.name, e.origin, e.span)?;
    let mut out = format!("inductive m_{m}.T_{n} where\n ");
    let mut first = None;
    for v in &e.variants {
        let v = names::ident(v, "variant", e.span)?;
        first.get_or_insert(v);
        out.push_str(&format!(" | v_{v}"));
    }
    let first = first.ok_or_else(|| shape(e.span, "an enum without variants"))?;
    out.push_str("\nderiving DecidableEq\n");
    out.push_str(&format!("instance : Inhabited MakotoPkg.m_{m}.T_{n} := ⟨MakotoPkg.m_{m}.T_{n}.v_{first}⟩\n"));
    Ok(out)
}

/// [0.2] An enum with payloads (A1 §11.1, §11.2): the inductive with one constructor per
/// variant taking the payload carriers in order, its `Inhabited` instance (the default of
/// variant 0), the tag helper `tag_<E>` and one projector `field_<E>_<k>_<i>` per payload
/// field, which returns the carrier default on the other variants.
fn payload_enum_block(p: &Program, id: TypeId, e: &EnumDef) -> R<String> {
    let m = names::ident(&e.name.module, "module", e.span)?;
    let n = names::type_component(&e.name.name, e.origin, e.span)?;
    let full = format!("MakotoPkg.m_{m}.T_{n}");
    let mut variants = Vec::new();
    for v in &e.variants {
        variants.push(names::ident(v, "variant", e.span)?);
    }
    if variants.is_empty() {
        return Err(shape(e.span, "an enum without variants"));
    }
    let mut pr = Printer::new();
    pr.push_str(&format!("inductive m_{m}.T_{n} where\n"));
    for (k, v) in variants.iter().enumerate() {
        pr.push_str(&format!("  | v_{v}"));
        for (i, f) in e.payload(k as u32).iter().enumerate() {
            pr.push_str(&format!(" (p{i} : "));
            pr.carrier(&carrier(p, f, e.span)?);
            pr.push_str(")");
        }
        pr.push_str("\n");
    }
    pr.push_str("deriving DecidableEq\n");
    pr.push_str(&format!("instance : Inhabited {full} :=\n  ⟨"));
    pr.term(&default_term(p, &Ty::Enum(id), e.span)?).map_err(|x| print_err(e.span, x))?;
    pr.push_str("⟩\n");
    // The constructor pattern of variant `k`, naming payload `i` as `p<i>` when `keep`.
    let pat = |k: usize, keep: Option<usize>| {
        let mut s = format!("  | .v_{}", variants[k]);
        for i in 0..e.payload(k as u32).len() {
            if keep == Some(i) {
                s.push_str(&format!(" p{i}"));
            } else {
                s.push_str(" _");
            }
        }
        s
    };
    pr.push_str(&format!("def m_{m}.tag_{n} : {full} → Int\n"));
    for k in 0..variants.len() {
        pr.push_str(&format!("{} => ({k} : Int)\n", pat(k, None)));
    }
    for k in 0..variants.len() {
        for (i, f) in e.payload(k as u32).iter().enumerate() {
            pr.push_str(&format!("def m_{m}.field_{n}_{k}_{i} : {full} → "));
            pr.carrier(&carrier(p, f, e.span)?);
            pr.push_str("\n");
            pr.push_str(&format!("{} => p{i}\n", pat(k, Some(i))));
            // A wildcard alternative only where another variant exists (Lean rejects a
            // redundant alternative).
            if variants.len() > 1 {
                pr.push_str("  | _ => ");
                pr.term(&default_term(p, f, e.span)?).map_err(|x| print_err(e.span, x))?;
                pr.push_str("\n");
            }
        }
    }
    let _ = id;
    Ok(pr.finish())
}

/// Typed components shared by the canonical printer and native unfolding.
pub(crate) struct Definition {
    pub params: Vec<(Bv, Carrier, Ty)>,
    pub result: Carrier,
    pub body: Term,
    env: Env,
}

pub(crate) fn definition(p: &Program, sf: &SpecFn) -> R<Definition> {
    let span = sf.span;
    let mut env = Env::default();
    env.cur = vec![None; sf.locals.len()];
    let mut params = Vec::new();
    for prm in &sf.params {
        let d = sf.locals.get(prm.index()).ok_or_else(|| shape(span, "spec function parameter out of range"))?;
        let bv = Bv::new(names::version(&d.origin, 0, span)?);
        env.cur[prm.index()] = Some(bv.var());
        params.push((bv, carrier(p, &d.ty, span)?, d.ty.clone()));
    }
    env.old = env.cur.clone();
    let boolean = is_bool(p, &sf.ret);
    let ret_c = if boolean { Carrier::Prop } else { carrier(p, &sf.ret, span)? };
    let body = if sf.recursive {
        let b = if boolean { Rn::recursive(p, &env).prop(&sf.body)? } else { Rn::recursive(p, &env).data(&sf.body)? };
        // The domain guard: the parameters' nontrivial `wf`, then the `requires` clauses.
        let mut parts = Vec::new();
        for (bv, _, ty) in &params {
            parts.push(wf(p, ty, &bv.var(), 0, span)?);
        }
        let mut d = conj(parts);
        if !sf.requires.is_empty() {
            let mut all = if d.is_true() { Vec::new() } else { vec![d] };
            for c in &sf.requires {
                all.push(Rn::new(p, &env, false).prop(&c.prop)?);
            }
            d = conj_keep(all);
        }
        let default = if boolean { Term::False } else { default_term(p, &sf.ret, span)? };
        let g0 = Bv::new("g0");
        if d.structurally_decidable() {
            Term::Dite(g0, Box::new(d), Box::new(b), Box::new(default))
        } else {
            Term::CDite(ret_c.clone(), g0, Box::new(d), Box::new(b), Box::new(default))
        }
    } else if boolean {
        Rn::new(p, &env, false).prop(&sf.body)?
    } else {
        Rn::new(p, &env, false).data(&sf.body)?
    };
    Ok(Definition { params, result: ret_c, body, env })
}

/// The actual natural-valued components used by the canonical termination clause.
pub(crate) fn termination_components(p: &Program, sf: &SpecFn, def: &Definition) -> R<Vec<Term>> {
    sf.decreases.iter().map(|m| {
        let t = Rn::new(p, &def.env, false).data(m)?;
        Ok(Term::Proj(Box::new(infix(Op::Add, t, int(1))), "toNat".into()))
    }).collect()
}

/// A spec function definition (A1 §7).
fn spec_fn_block(p: &Program, sf: &SpecFn) -> R<String> {
    let span = sf.span;
    let m = names::ident(&sf.name.module, "module", span)?;
    let n = names::spec_component(&sf.name.name, span)?;
    let def = definition(p, sf)?;
    let Definition { params, result: ret_c, body, .. } = &def;
    let mut pr = Printer::new();
    pr.push_str(&format!("def m_{m}.sf_{n}"));
    for (bv, c, _) in params {
        let name = pr.open(bv);
        pr.push_str(&format!(" ({name} : "));
        pr.carrier(c);
        pr.push_str(")");
    }
    pr.push_str(" : ");
    pr.carrier(ret_c);
    pr.push_str(" :=\n  ");
    pr.term(body).map_err(|e| print_err(span, e))?;
    pr.push_str("\n");
    if sf.recursive {
        let comps = termination_components(p, sf, &def)?;
        pr.push_str("termination_by ");
        if comps.len() > 1 {
            pr.push_str("(");
        }
        for (k, c) in comps.iter().enumerate() {
            if k > 0 {
                pr.push_str(", ");
            }
            pr.term(c).map_err(|e| print_err(span, e))?;
        }
        if comps.len() > 1 {
            pr.push_str(")");
        }
        pr.push_str("\ndecreasing_by makoto_decreasing\n");
    }
    pr.close(params.len());
    Ok(pr.finish())
}
