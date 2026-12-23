//! Items: signatures, contract declarations and their implementations (ch. 02 §10.1 rule 1),
//! refinement predicates and their expansion into clauses (ch. 02 §7, ch. 03 §1 rule 7), and
//! the lowering of spec functions, lemmas, functions and examples to Core.

use crate::body::{number_sites, number_steps, ItemCx, Kind, Var, R};
use crate::codes;
use crate::env::{Ctx, Env, FnSig, Lazy, LemmaSrc, ParamSig, Resolved, SpecSig, TypeSrc};
use crate::spec::{Locals, SMode};
use crate::types::Pos;
use makoto_base::{Diagnostic, Span};
use makoto_core::*;
use makoto_syntax::ast::{self, ClauseKind, FileRole, TypeKind};
use std::collections::{BTreeMap, BTreeSet};

fn clause_origin(role: FileRole) -> ClauseOrigin {
    if role == FileRole::Spec {
        ClauseOrigin::SpecFile
    } else {
        ClauseOrigin::Inline
    }
}

/// Whether a specification calls spec function `f` anywhere.
pub(crate) fn spec_calls(e: &Spec, f: SpecFnId) -> bool {
    let mut found = false;
    makoto_validate::build::visit_spec(e, &mut |n| {
        if let SpecKind::Call(g, _) = &n.kind {
            if *g == f {
                found = true;
            }
        }
    });
    found
}

fn has_quantifier(e: &Spec) -> bool {
    let mut found = false;
    makoto_validate::build::visit_spec(e, &mut |n| {
        if matches!(n.kind, SpecKind::Forall(..) | SpecKind::Exists(..)) {
            found = true;
        }
    });
    found
}

impl<'a> Env<'a> {
    /// Resolve the parameters, result type and effects of a function source.
    fn resolve_fn_head(&mut self, cx: Ctx, f: &ast::FnItem) -> R<(Vec<ParamSig>, Ty, Vec<Effect>)> {
        let mut params = Vec::new();
        let mut names = BTreeSet::new();
        let mut ok = true;
        if let Some(sp) = &f.self_param {
            // [0.2] A receiver: the first parameter, named `self` (ch. 01 §8.5). Only methods
            // of an inherent `impl` block have one here.
            match self.impl_self_ty(cx) {
                Some(t) => {
                    let mode = match sp.kind {
                        ast::SelfKind::Value => ParamMode::Value,
                        ast::SelfKind::Ref => ParamMode::Ref,
                        ast::SelfKind::RefMut => ParamMode::RefMut,
                    };
                    names.insert("self".to_string());
                    params.push(ParamSig { utf8: false, name: "self".into(), span: sp.span, ty: t, mode });
                }
                None => {
                    self.err(codes::WRONG_KIND, sp.span, "a receiver `self` is allowed only on a method of an `impl` block");
                    ok = false;
                }
            }
        }
        for p in &f.params {
            if !names.insert(p.name.name.clone()) {
                self.err(codes::DUPLICATE_MEMBER, p.name.span, format!("duplicate parameter `{}`", p.name.name));
                ok = false;
                continue;
            }
            let r = (|| -> R<(Ty, ParamMode)> {
                if p.ghost.is_some() {
                    let t = self.resolve_type(cx, &p.ty)?;
                    if !self.check_formation(&t, Pos::Spec, p.ty.span) {
                        return Err(());
                    }
                    return Ok((t, ParamMode::Ghost));
                }
                match &p.ty.kind {
                    // [0.2] `&str`: the bytes, `[u8]` (the `utf8` refinement comes with `std`).
                    TypeKind::Ref { mutable, referent } if self.v02() && matches!(referent.kind, TypeKind::Str) => {
                        if *mutable {
                            self.err(codes::BAD_TYPE_POSITION, p.ty.span, "a str loan is immutable");
                            return Err(());
                        }
                        Ok((Ty::Slice(Box::new(Ty::Int(IntTy::U8))), ParamMode::Ref))
                    }
                    TypeKind::Ref { mutable, referent } => {
                        let t = self.resolve_type(cx, referent)?;
                        if !self.check_formation(&t, Pos::Exec, referent.span) {
                            return Err(());
                        }
                        Ok((t, if *mutable { ParamMode::RefMut } else { ParamMode::Ref }))
                    }
                    TypeKind::SliceRef { mutable, elem } => {
                        let e = self.resolve_type(cx, elem)?;
                        if !self.check_formation(&e, Pos::Exec, elem.span) {
                            return Err(());
                        }
                        // [0.2] Slice elements may have any executable type except a slice.
                        if !self.is_scalar(&e) && !(self.v02() && !matches!(e, Ty::Slice(_))) {
                            let es = self.ty_str(&e);
                            self.err(codes::BAD_TYPE_POSITION, elem.span, format!("slice elements must be scalars, not `{es}`"));
                            return Err(());
                        }
                        Ok((Ty::Slice(Box::new(e)), if *mutable { ParamMode::RefMut } else { ParamMode::Ref }))
                    }
                    _ => {
                        let t = self.resolve_type(cx, &p.ty)?;
                        if !self.check_formation(&t, Pos::Exec, p.ty.span) {
                            return Err(());
                        }
                        Ok((t, ParamMode::Value))
                    }
                }
            })();
            match r {
                Ok((ty, mode)) => params.push(ParamSig {
                    utf8: matches!(&p.ty.kind, TypeKind::Ref { referent, .. } if matches!(referent.kind, TypeKind::Str)),
                    name: p.name.name.clone(), span: p.span, ty, mode,
                }),
                Err(()) => ok = false,
            }
        }
        let ret = match &f.ret {
            None => Ty::Unit,
            Some(t) => match self.resolve_type(cx, t) {
                Ok(ty) if self.check_formation(&ty, Pos::Exec, t.span) => ty,
                Ok(_) | Err(()) => {
                    ok = false;
                    Ty::Unit
                }
            },
        };
        let mut effects = Vec::new();
        for c in &f.clauses {
            if let ClauseKind::Uses(es) = &c.kind {
                for e in es {
                    match Effect::from_name(&e.name) {
                        Some(effect) if self.v02() || effect == Effect::Io => effects.push(effect),
                        _ => {
                            self.err(codes::EFFECT_NOT_DECLARED, e.span, format!("unknown effect `{}`", e.name));
                            ok = false;
                        }
                    }
                }
            }
        }
        effects.sort();
        effects.dedup();
        if ok {
            Ok((params, ret, effects))
        } else {
            Err(())
        }
    }

    pub fn force_fn_sig(&mut self, idx: usize) -> R<FnSig> {
        // Templates have no signature until the call site supplies a substitution.
        if self.fns[idx].template() {
            return Err(());
        }
        match &self.fns[idx].sig {
            Lazy::Done(s) => return Ok(s.clone()),
            Lazy::Failed | Lazy::Busy => return Err(()),
            Lazy::Todo => {}
        }
        self.fns[idx].sig = Lazy::Busy;
        let (src, f) = self.fns[idx].head();
        let r = self.resolve_fn_head(src.ctx(), f).map(|(params, ret, effects)| {
            let test = |item: &ast::Item| item.attrs.iter().any(|a| a.name.name == "test");
            let is_test = self.fns[idx].decl.is_some_and(|(s, _)| test(s.item)) || self.fns[idx].imp.is_some_and(|(s, _)| test(s.item));
            FnSig { params, ret, effects, public: self.def_public(crate::env::Def::Fn(idx)), test: is_test }
        });
        self.fns[idx].sig = match &r {
            Ok(s) => Lazy::Done(s.clone()),
            Err(()) if self.quiet > 0 => Lazy::Todo,
            Err(()) => Lazy::Failed,
        };
        r
    }

    fn resolve_spec_params(&mut self, cx: Ctx, ps: &[ast::Param], what: &str) -> R<Vec<(String, Span, Ty)>> {
        let mut out = Vec::new();
        let mut names = BTreeSet::new();
        let mut ok = true;
        for p in ps {
            if let Some(g) = p.ghost {
                self.err(codes::BAD_TYPE_POSITION, g, format!("`ghost` has no meaning on a parameter of a {what}: its parameters are specification values already"));
                ok = false;
            }
            if !names.insert(p.name.name.clone()) {
                self.err(codes::DUPLICATE_MEMBER, p.name.span, format!("duplicate parameter `{}`", p.name.name));
                ok = false;
                continue;
            }
            match self.resolve_type(cx, &p.ty) {
                Ok(t) if self.check_formation(&t, Pos::Spec, p.ty.span) => out.push((p.name.name.clone(), p.span, t)),
                _ => ok = false,
            }
        }
        if ok {
            Ok(out)
        } else {
            Err(())
        }
    }

    pub fn force_spec_sig(&mut self, idx: usize) -> R<SpecSig> {
        match &self.spec_fns[idx].sig {
            Lazy::Done(s) => return Ok(s.clone()),
            Lazy::Failed | Lazy::Busy => return Err(()),
            Lazy::Todo => {}
        }
        self.spec_fns[idx].sig = Lazy::Busy;
        let src = self.spec_fns[idx].src;
        let f = self.spec_fns[idx].f;
        let cx = src.ctx();
        let params = self.resolve_spec_params(cx, &f.params, "spec function").and_then(|mut params| {
            if let Some(receiver) = &f.self_param {
                let Some(ty) = self.impl_self_ty(cx) else {
                    self.err(codes::BAD_ARGUMENTS, receiver.span, "a specification receiver must be part of an inherent view");
                    return Err(());
                };
                params.insert(0, ("self".into(), receiver.span, ty));
            }
            Ok(params)
        });
        let ret = match self.resolve_type(cx, &f.ret) {
            Ok(t) if self.check_formation(&t, Pos::Spec, f.ret.span) => Ok(t),
            _ => Err(()),
        };
        let r = match (params, ret) {
            (Ok(params), Ok(ret)) => Ok(SpecSig { params, ret }),
            _ => Err(()),
        };
        self.spec_fns[idx].sig = match &r {
            Ok(s) => Lazy::Done(s.clone()),
            Err(()) if self.quiet > 0 => Lazy::Todo,
            Err(()) => Lazy::Failed,
        };
        r
    }

    pub fn force_lemma_sig(&mut self, idx: usize) -> R<Vec<(String, Span, Ty)>> {
        match &self.lemmas[idx].sig {
            Lazy::Done(s) => return Ok(s.clone()),
            Lazy::Failed | Lazy::Busy => return Err(()),
            Lazy::Todo => {}
        }
        self.lemmas[idx].sig = Lazy::Busy;
        let src = self.lemmas[idx].src;
        let what = match self.lemmas[idx].kind {
            LemmaSrc::Lemma(_) => "lemma",
            LemmaSrc::Axiom(_) => "axiom",
        };
        let ps = self.lemmas[idx].kind.params();
        let r = self.resolve_spec_params(src.ctx(), ps, what);
        self.lemmas[idx].sig = match &r {
            Ok(s) => Lazy::Done(s.clone()),
            Err(()) if self.quiet > 0 => Lazy::Todo,
            Err(()) => Lazy::Failed,
        };
        r
    }

    /// The predicate of refinement alias `idx` (type-table index), over `self` of the base
    /// type. In 0.2 this closed expression may call spec functions and quantify over ranges.
    pub fn force_pred(&mut self, idx: usize) -> R<Spec> {
        match &self.types[idx].pred {
            Lazy::Done(p) => return Ok(p.clone()),
            Lazy::Failed => return Err(()),
            Lazy::Busy => {
                let name = self.types[idx].name.clone();
                let span = self.types[idx].src.item.span;
                self.err(codes::TYPE_CYCLE, span, format!("the refinement predicate of `{name}` depends on itself"));
                if self.quiet == 0 {
                    self.types[idx].pred = Lazy::Failed;
                }
                return Err(());
            }
            Lazy::Todo => {}
        }
        let (pred, binder) = match self.types[idx].kind {
            TypeSrc::Alias(a) => (a.refinement.as_ref().ok_or(())?, None),
            TypeSrc::Invariant { predicate, .. } => (&predicate.pred, Some(predicate.binder.name.clone())),
            _ => return Err(()),
        };
        self.types[idx].pred = Lazy::Busy;
        let base = match self.force_type(idx, Span::DUMMY) {
            Ok(Resolved::Base(t)) => Ok(t),
            _ => Err(()),
        };
        let r = base.and_then(|base| {
            let cx = self.types[idx].src.ctx();
            let m = SMode { quant_ok: self.v02(), calls_ok: self.v02(), ..SMode::closed() };
            let mut icx = ItemCx::new(self, cx, Kind::Pred { self_ty: base, binder });
            icx.spec_bool(&pred.expr, m)
        });
        if matches!(self.types[idx].pred, Lazy::Failed) {
            return Err(());
        }
        self.types[idx].pred = match &r {
            Ok(p) => Lazy::Done(p.clone()),
            Err(()) if self.quiet > 0 => Lazy::Todo,
            Err(()) => Lazy::Failed,
        };
        r
    }
}

/// Copy a refinement predicate with `self` replaced by `self_expr` and every binder renamed
/// to a fresh one of the item.
fn instantiate(icx: &mut ItemCx, e: &Spec, self_expr: &Spec, map: &mut BTreeMap<BoundId, BoundId>) -> Spec {
    // Bindings are local to one let body, match arm or quantifier. A range can
    // use preceding binders, but the binder it introduces is not yet in scope.
    fn scoped<'a>(
        icx: &mut ItemCx,
        binders: impl IntoIterator<Item = &'a mut Binder>,
        body: &mut Spec,
        self_expr: &Spec,
        map: &mut BTreeMap<BoundId, BoundId>,
    ) {
        let mut saved = Vec::new();
        for b in binders {
            if let Some(range) = &mut b.range {
                visit(icx, &mut range.0, self_expr, map);
                visit(icx, &mut range.1, self_expr, map);
            }
            let old = b.id;
            b.id = icx.binder(&b.name, b.ty.clone()).id;
            saved.push((old, map.insert(old, b.id)));
        }
        visit(icx, body, self_expr, map);
        for (old, previous) in saved.into_iter().rev() {
            if let Some(id) = previous {
                map.insert(old, id);
            } else {
                map.remove(&old);
            }
        }
    }

    fn visit(icx: &mut ItemCx, e: &mut Spec, self_expr: &Spec, map: &mut BTreeMap<BoundId, BoundId>) {
        use SpecKind as K;
        let mut child = |x: &mut Spec| visit(icx, x, self_expr, map);
        match &mut e.kind {
            K::SelfValue => {
                // The replacement belongs to the receiving item. Never subject
                // its variables to the predicate's renaming.
                let span = e.span;
                *e = self_expr.clone();
                e.span = span;
            }
            K::Bound(b) => {
                if let Some(id) = map.get(b) {
                    *b = *id;
                }
            }
            K::Old(x) | K::Lift(x) | K::Coerce(x) | K::Not(x) | K::Neg(x)
            | K::Field(x, _) | K::View(x) | K::SeqLen(x) | K::Repeat(x, _) | K::Some(x)
            | K::MapDom(x) | K::SetLen(x) | K::Tag(x) | K::Capacity(x) => child(x),
            K::Binary(_, a, b) | K::SeqIndex(a, b) | K::SeqPush(a, b) | K::SeqConcat(a, b)
            | K::MapRemove(a, b) | K::MapGet(a, b) | K::SetInsert(a, b) | K::SetRemove(a, b)
            | K::SetContains(a, b) => {
                child(a);
                child(b);
            }
            K::SeqUpdate(a, b, c) | K::SeqSubrange(a, b, c) | K::If(a, b, c) | K::MapInsert(a, b, c) => {
                child(a);
                child(b);
                child(c);
            }
            K::Machine(_, _, xs) | K::BigBits(_, xs) | K::SeqLit(xs) | K::Call(_, xs) | K::Struct(_, xs)
            | K::Array(xs) | K::Variant(_, _, xs) => xs.iter_mut().for_each(child),
            K::Let(b, value, body) => {
                child(value);
                scoped(icx, std::iter::once(b), body, self_expr, map);
            }
            K::Forall(bs, body) | K::Exists(bs, body) => scoped(icx, bs, body, self_expr, map),
            K::Match(scrutinee, arms) => {
                child(scrutinee);
                for arm in arms {
                    match &mut arm.pattern {
                        SpecPattern::Some(b) => scoped(icx, b, &mut arm.body, self_expr, map),
                        SpecPattern::Bind { binders, .. } => {
                            scoped(icx, binders.iter_mut().flatten(), &mut arm.body, self_expr, map);
                        }
                        SpecPattern::None | SpecPattern::Variant(_) | SpecPattern::Int(_)
                        | SpecPattern::Bool(_) | SpecPattern::Wildcard => visit(icx, &mut arm.body, self_expr, map),
                    }
                }
            }
            K::Local(_) | K::Result | K::Int(_) | K::Bool(_) | K::Unit | K::IntMin(_) | K::IntMax(_)
            | K::SeqEmpty | K::None | K::MapEmpty | K::SetEmpty => {}
        }
    }

    let mut copy = e.clone();
    visit(icx, &mut copy, self_expr, map);
    copy
}

#[cfg(test)]
mod instantiate_tests;

/// The clauses expanded from a refined type `ty` for the value `value` (a parameter or
/// `result`): one per named refinement of `ty`'s chain, from the base outward, each the
/// predicate instantiated at the value weakened to that refinement's base.
fn refinement_clauses(icx: &mut ItemCx, value: &Spec, ty: &Ty, span: Span) -> R<Vec<Clause>> {
    let mut out = Vec::new();
    let chain = icx.env.refinement_chain(ty);
    let mut refinements: Vec<TypeId> = chain.iter().filter_map(|t| if let Ty::Refined(id) = t { Some(*id) } else { None }).collect();
    refinements.reverse();
    for id in refinements {
        let idx = icx.env.type_idx(id);
        let pred = icx.env.force_pred(idx)?;
        let base = icx.env.refine_base(id).ok_or(())?;
        let self_expr = if value.ty == base { value.clone() } else { Spec::new(SpecKind::Coerce(Box::new(value.clone())), base, span) };
        let prop = instantiate(icx, &pred, &self_expr, &mut BTreeMap::new());
        out.push(Clause { prop, origin: ClauseOrigin::Refinement, span });
    }
    Ok(out)
}

// ---------------------------------------------------------------------------------------------
// Functions

/// The effects a function's calls charge, recorded for the driver.
pub(crate) struct FnFacts {
    pub charged: BTreeSet<Effect>,
}

fn check_impl_matches(env: &mut Env, idx: usize) -> R<()> {
    let rec = &env.fns[idx];
    let (Some((dsrc, d)), Some((isrc, i))) = (rec.decl, rec.imp) else { return Ok(()) };
    let mut ok = true;
    let name = rec.name.clone();
    if d.partial.is_some() != i.partial.is_some() {
        env.push_diag(
            Diagnostic::error(codes::DECL_MISMATCH, i.name.span, format!("the `partial` status of `{name}` differs from its contract declaration"))
                .with_label(d.name.span, "declared here"),
        );
        ok = false;
    }
    if dsrc.item.vis.is_pub() != isrc.item.vis.is_pub() {
        env.push_diag(
            Diagnostic::error(codes::DECL_MISMATCH, isrc.item.span, format!("the visibility of `{name}` differs from its contract declaration"))
                .with_label(dsrc.item.span, "declared here"),
        );
        ok = false;
    }
    for c in &i.clauses {
        env.push_diag(
            Diagnostic::error(
                codes::IMPL_HAS_CLAUSES,
                c.span,
                format!("`{name}` has a contract declaration in the spec file; its implementation must not state clauses of its own"),
            )
            .with_label(dsrc.item.span, "declared here"),
        );
        ok = false;
    }
    let decl_head = env.resolve_fn_head(dsrc.ctx(), d);
    let impl_head = env.resolve_fn_head(isrc.ctx(), i);
    let (Ok((dp, dr, _)), Ok((ip, ir, _))) = (decl_head, impl_head) else { return Err(()) };
    if dp.len() != ip.len() {
        env.push_diag(
            Diagnostic::error(codes::DECL_MISMATCH, i.name.span, format!("`{name}` has {} parameters, its contract declaration {}", ip.len(), dp.len()))
                .with_label(d.name.span, "declared here"),
        );
        return Err(());
    }
    for (a, b) in dp.iter().zip(&ip) {
        if a.name != b.name || a.mode != b.mode || a.ty != b.ty || a.utf8 != b.utf8 {
            let (x, y) = (env.ty_str(&a.ty), env.ty_str(&b.ty));
            env.push_diag(
                Diagnostic::error(
                    codes::DECL_MISMATCH,
                    b.span,
                    format!("parameter `{}: {y}` ({:?}) differs from the contract declaration's `{}: {x}` ({:?})", b.name, b.mode, a.name, a.mode),
                )
                .with_label(a.span, "declared here"),
            );
            ok = false;
        }
    }
    if dr != ir {
        let (x, y) = (env.ty_str(&dr), env.ty_str(&ir));
        env.push_diag(
            Diagnostic::error(codes::DECL_MISMATCH, i.name.span, format!("`{name}` returns `{y}`, its contract declaration `{x}`")).with_label(d.name.span, "declared here"),
        );
        ok = false;
    }
    if ok {
        Ok(())
    } else {
        Err(())
    }
}

pub(crate) fn lower_fn(env: &mut Env, idx: usize) -> R<(Func, FnFacts)> {
    let sig = env.force_fn_sig(idx)?;
    let (head_src, head) = env.fns[idx].head();
    let Some((imp_src, imp)) = env.fns[idx].imp else {
        let name = env.fns[idx].name.clone();
        env.err(codes::DECL_WITHOUT_BODY, head_src.item.span, format!("the contract declaration of `{name}` has no implementation in the module's `.mkt` file"));
        return Err(());
    };
    check_impl_matches(env, idx)?;
    let Some(body_ast) = &imp.body else { return Err(()) };
    let module = env.fns[idx].module;
    let qname = QName::new(env.module_name(module), env.fns[idx].name.clone());
    let mut icx = ItemCx::new(env, head_src.ctx(), Kind::Fn { ret: sig.ret.clone(), effects: sig.effects.clone(), partial: head.partial.is_some() });
    icx.lock_call = icx.env.lock_callbacks.get(&idx).copied();
    let spans = imp.self_param.iter().map(|sp| sp.span).chain(imp.params.iter().map(|ap| ap.span));
    for (k, (p, span)) in sig.params.iter().zip(spans).enumerate() {
        icx.add_param(&p.name, p.ty.clone(), p.mode, span);
        if p.utf8 {
            icx.utf8_params.insert(LocalId(k as u32));
        }
    }
    let mut requires = Vec::new();
    let mut ensures = Vec::new();
    let mut decreases = Vec::new();
    let mut failed = false;
    // Refinements of parameters and of the result, expanded into leading clauses.
    for (k, p) in sig.params.iter().enumerate() {
        if matches!(p.ty, Ty::Refined(_)) {
            let v = Spec::new(SpecKind::Local(LocalId(k as u32)), p.ty.clone(), p.span);
            match refinement_clauses(&mut icx, &v, &p.ty, p.span) {
                Ok(cs) => requires.extend(cs),
                Err(()) => failed = true,
            }
        }
    }
    if matches!(sig.ret, Ty::Refined(_)) {
        let span = head.ret.as_ref().map(|t| t.span).unwrap_or(head_src.item.span);
        let v = Spec::new(SpecKind::Result, sig.ret.clone(), span);
        match refinement_clauses(&mut icx, &v, &sig.ret, span) {
            Ok(cs) => ensures.extend(cs),
            Err(()) => failed = true,
        }
    }
    for (k, p) in sig.params.iter().enumerate() {
        if p.mode == ParamMode::RefMut && matches!(p.ty, Ty::Refined(_)) {
            let v = Spec::new(SpecKind::Local(LocalId(k as u32)), p.ty.clone(), p.span);
            match refinement_clauses(&mut icx, &v, &p.ty, p.span) {
                Ok(cs) => ensures.extend(cs),
                Err(()) => failed = true,
            }
        }
    }
    let origin = clause_origin(head_src.role);
    for c in &head.clauses {
        match &c.kind {
            ClauseKind::Requires(e) => match icx.spec_bool(&e.expr, SMode::params()) {
                Ok(prop) => requires.push(Clause { prop, origin, span: c.span }),
                Err(()) => failed = true,
            },
            ClauseKind::Ensures(e) => {
                let m = SMode { locals: Locals::Params, old_ok: true, result: true, ..SMode::closed() };
                match icx.spec_bool(&e.expr, m) {
                    Ok(prop) => ensures.push(Clause { prop, origin, span: c.span }),
                    Err(()) => failed = true,
                }
            }
            ClauseKind::Decreases(es) => {
                for e in es {
                    match icx.measure(e, SMode::params()) {
                        Ok(m) => decreases.push(m),
                        Err(()) => failed = true,
                    }
                }
            }
            ClauseKind::Uses(_) | ClauseKind::Invariant(_) => {}
            // The window clause of `std::intrinsics` (ch. 04 §9.12 H3), refused at load
            // (`makoto_syntax::profile::constructs_beyond_0_1`); never accepted here.
            ClauseKind::Writes { .. } => {
                icx.err(
                    makoto_syntax::codes::UNEXPECTED_TOKEN,
                    c.span,
                    "not supported in 0.1: `writes` clauses",
                );
                failed = true;
            }
        }
    }
    let trait_contract = if let Some(method) = icx.env.traits.methods.get(&idx).copied().filter(|m| !std::ptr::eq(m.declaration, imp)) {
        let (params, ret, effects) = icx.env.resolve_fn_head(method.cx, method.declaration)?;
        if head.self_param.is_some() != method.declaration.self_param.is_some()
            || !params.iter().map(|p| (&p.ty, p.mode, p.utf8)).eq(sig.params.iter().map(|p| (&p.ty, p.mode, p.utf8)))
            || ret != sig.ret || effects != sig.effects || head.partial.is_some() != method.declaration.partial.is_some()
        {
            icx.err(codes::IMPL_SIGNATURE_MISMATCH, head.name.span, "method signature differs from the trait declaration");
            return Err(());
        }
        // Parameter names may differ. Bind by position, using the same binder
        // supply for both contracts and the body.
        icx.cx = method.cx;
        let scope = std::mem::take(&mut icx.scope);
        icx.scope = params.iter().enumerate().map(|(i, p)| (p.name.clone(), Var::Local(LocalId(i as u32)))).collect();
        let mut tr = TraitContract { requires: vec![], ensures: vec![] };
        let origin = clause_origin(method.cx.role);
        for c in &method.declaration.clauses {
            let (target, expr, mode) = match &c.kind {
                ClauseKind::Requires(e) => (&mut tr.requires, &e.expr, SMode::params()),
                ClauseKind::Ensures(e) => (&mut tr.ensures, &e.expr,
                    SMode { locals: Locals::Params, old_ok: true, result: true, ..SMode::closed() }),
                ClauseKind::Uses(_) => continue,
                _ => return Err(()),
            };
            target.push(Clause { prop: icx.spec_bool(expr, mode)?, origin, span: c.span });
        }
        icx.scope = scope;
        if head.clauses.iter().any(|c| matches!(c.kind, ClauseKind::Requires(_) | ClauseKind::Ensures(_))) {
            Some(tr)
        } else {
            requires.extend(tr.requires);
            ensures.extend(tr.ensures);
            None
        }
    } else {
        None
    };
    // The body, in the implementation file's context.
    icx.cx = imp_src.ctx();
    let end = Span::new(body_ast.span.file, body_ast.span.hi.saturating_sub(1), body_ast.span.hi);
    if icx.exec_fn_body(body_ast, end).is_err() {
        failed = true;
    }
    if failed {
        return Err(());
    }
    let mut body = std::mem::take(&mut icx.cur);
    number_sites(&mut body);
    let charged = std::mem::take(&mut icx.charged);
    let locals = std::mem::take(&mut icx.locals);
    let params: Vec<Param> = sig.params.iter().enumerate().map(|(k, p)| Param { local: LocalId(k as u32), mode: p.mode }).collect();
    let mut contract_cases = Vec::new();
    for a in &head_src.item.attrs {
        let model = a.name.name == "contract_model";
        if model && (sig.test || !sig.effects.is_empty() || sig.params.iter().any(|p| p.mode == ParamMode::Ghost)) {
            icx.env.err(makoto_syntax::codes::BAD_ATTRIBUTE, a.span,
                "a contract model requires a function without declared effects, ghost parameters or `#[test]`");
            return Err(());
        }
        for case in &a.cases {
            let Ok(text) = std::str::from_utf8(&case.bytes) else {
                icx.env.err(codes::IMPL_SIGNATURE_MISMATCH, a.span, "contract cases require text");
                return Err(());
            };
            // Only the model attribute can introduce this reserved Core marker.
            contract_cases.push(if model { format!("model:{text}") } else { text.to_string() });
        }
    }
    if head.body.is_none() && imp_src.item.attrs.iter().any(|a| !a.cases.is_empty()) {
        icx.env.err(codes::IMPL_SIGNATURE_MISMATCH, imp_src.item.span, "put contract cases or a contract model on the function declaration");
        return Err(());
    }
    let func = Func {
        contract_cases,
        name: qname,
        public: sig.public,
        test: sig.test,
        inline_always: imp_src.item.attrs.iter().any(|a| a.name.name == "inline"),
        clear_registers: imp_src.item.attrs.iter().any(|a| a.name.name == "clear_registers"),
        params,
        ret: sig.ret.clone(),
        locals,
        requires,
        ensures,
        decreases,
        effects: sig.effects.clone(),
        body: Some(body),
        intrinsic: None,
        partial: head.partial.is_some(),
        trait_contract,
        span: imp_src.item.span,
    };
    Ok((func, FnFacts { charged }))
}

// ---------------------------------------------------------------------------------------------
// Spec functions and lemmas

pub(crate) fn lower_spec_fn(env: &mut Env, idx: usize) -> R<SpecFn> {
    let sig = env.force_spec_sig(idx)?;
    if let Some(m) = env.traits.specs.get(&idx).copied() {
        let declared = env.resolve_spec_params(m.cx, &m.declaration.params, "trait spec function")?;
        if !declared.iter().map(|p| &p.2).eq(sig.params.iter().map(|p| &p.2))
            || env.resolve_type(m.cx, &m.declaration.ret)? != sig.ret
        {
            env.err(codes::IMPL_SIGNATURE_MISMATCH, env.spec_fns[idx].f.name.span, "signature differs from trait spec function");
            return Err(());
        }
    }
    let src = env.spec_fns[idx].src;
    let f = env.spec_fns[idx].f;
    let id = env.spec_id(idx);
    let qname = QName::new(env.module_name(src.module), env.spec_fns[idx].name.clone());
    let mut icx = ItemCx::new(env, src.ctx(), Kind::SpecFn);
    for (name, span, ty) in &sig.params {
        icx.add_param(name, ty.clone(), ParamMode::Value, *span);
    }
    let origin = clause_origin(src.role);
    let mut requires = Vec::new();
    let mut decreases = Vec::new();
    let mut failed = false;
    let mut dec_span = None;
    for c in &f.clauses {
        match &c.kind {
            ClauseKind::Requires(e) => match icx.spec_bool(&e.expr, SMode::params()) {
                Ok(prop) => requires.push(Clause { prop, origin, span: c.span }),
                Err(()) => failed = true,
            },
            ClauseKind::Decreases(es) => {
                dec_span = Some(c.span);
                for e in es {
                    match icx.measure(e, SMode::params()) {
                        Ok(m) => decreases.push(m),
                        Err(()) => failed = true,
                    }
                }
            }
            _ => {}
        }
    }
    // A spec function without a body (a trait or impl member, or an uninterpreted declaration)
    // is refused at load.
    let Some(f_body) = &f.body else {
        let (code, msg) = crate::beyond_0_1(makoto_syntax::codes::Unsupported::Traits);
        icx.err(code, f.name.span, msg);
        return Err(());
    };
    let body = icx.spec_at(&f_body.expr, &sig.ret, SMode::params());
    let Ok(body) = body else { return Err(()) };
    if failed {
        return Err(());
    }
    let recursive = spec_calls(&body, id);
    let name = qname.to_string();
    for c in &requires {
        if spec_calls(&c.prop, id) {
            icx.err(codes::BAD_SPEC_RECURSION, c.span, format!("`{name}` calls itself in a `requires` clause"));
            failed = true;
        }
        if recursive && has_quantifier(&c.prop) {
            icx.err(codes::BAD_SPEC_RECURSION, c.span, format!("the `requires` clauses of the recursive spec function `{name}` must be quantifier-free in 0.1"));
            failed = true;
        }
    }
    for m in &decreases {
        if spec_calls(m, id) {
            icx.err(codes::BAD_SPEC_RECURSION, m.span, format!("`{name}` calls itself in its measure"));
            failed = true;
        }
    }
    let mut nested = None;
    makoto_validate::build::visit_spec(&body, &mut |n| {
        if let SpecKind::Call(g, args) = &n.kind {
            if *g == id && args.iter().any(|a| spec_calls(a, id)) && nested.is_none() {
                nested = Some(n.span);
            }
        }
    });
    if let Some(sp) = nested {
        icx.err(codes::BAD_SPEC_RECURSION, sp, format!("a self-call of `{name}` occurs inside the arguments of another self-call (each self-call carries its own termination obligation; not supported in 0.1)"));
        failed = true;
    }
    if recursive && decreases.is_empty() {
        icx.err(codes::RECURSION_WITHOUT_DECREASES, f.name.span, format!("the recursive spec function `{name}` needs a `decreases` measure"));
        failed = true;
    }
    if !recursive && !decreases.is_empty() {
        icx.err(codes::DECREASES_WITHOUT_RECURSION, dec_span.unwrap_or(f.name.span), format!("`decreases` on `{name}`, which does not call itself"));
        failed = true;
    }
    if failed {
        return Err(());
    }
    let locals = std::mem::take(&mut icx.locals);
    Ok(SpecFn {
        name: qname,
        params: (0..sig.params.len()).map(|k| LocalId(k as u32)).collect(),
        locals,
        ret: sig.ret,
        requires,
        decreases,
        body,
        recursive,
        sealed: src.role == FileRole::Spec,
        public: icx.env.def_public(crate::env::Def::SpecFn(idx)),
        span: src.item.span,
    })
}

fn steps_call(steps: &[GhostStmt], id: LemmaId) -> bool {
    let mut found = false;
    fn walk(k: &GhostKind, id: LemmaId, found: &mut bool) {
        match k {
            GhostKind::LemmaCall { lemma, .. } => {
                if *lemma == id {
                    *found = true;
                }
            }
            GhostKind::AssertBy { steps, .. } | GhostKind::AssertForall { steps, .. } => {
                for s in steps {
                    walk(&s.kind, id, found);
                }
            }
            GhostKind::If { then_steps, else_steps, .. } => {
                for s in then_steps.iter().chain(else_steps) {
                    walk(&s.kind, id, found);
                }
            }
            GhostKind::Match { arms, .. } => {
                for a in arms {
                    for s in &a.steps {
                        walk(&s.kind, id, found);
                    }
                }
            }
            _ => {}
        }
    }
    for s in steps {
        walk(&s.kind, id, &mut found);
    }
    found
}

pub(crate) fn lower_lemma(env: &mut Env, idx: usize) -> R<Lemma> {
    let params = env.force_lemma_sig(idx)?;
    let src = env.lemmas[idx].src;
    let kind = env.lemmas[idx].kind;
    let id = env.lemma_id(idx);
    let qname = QName::new(env.module_name(src.module), env.lemmas[idx].name.clone());
    let mut icx = ItemCx::new(env, src.ctx(), Kind::Lemma);
    for (name, span, ty) in &params {
        icx.add_param(name, ty.clone(), ParamMode::Value, *span);
    }
    let origin = clause_origin(src.role);
    let mut requires = Vec::new();
    let mut ensures = Vec::new();
    let mut decreases = Vec::new();
    let mut failed = false;
    let mut dec_span = None;
    for c in kind.clauses() {
        match &c.kind {
            ClauseKind::Requires(e) => match icx.spec_bool(&e.expr, SMode::params()) {
                Ok(prop) => requires.push(Clause { prop, origin, span: c.span }),
                Err(()) => failed = true,
            },
            ClauseKind::Ensures(e) => match icx.spec_bool(&e.expr, SMode::params()) {
                Ok(prop) => ensures.push(Clause { prop, origin, span: c.span }),
                Err(()) => failed = true,
            },
            ClauseKind::Decreases(es) => {
                dec_span = Some(c.span);
                for e in es {
                    match icx.measure(e, SMode::params()) {
                        Ok(m) => decreases.push(m),
                        Err(()) => failed = true,
                    }
                }
            }
            _ => {}
        }
    }
    // An implementation can restate the law, but that cannot narrow its
    // domain or erase a conclusion. Prove any extra preconditions as entry
    // assertions and keep both sets of conclusions.
    let mut entry = Vec::new();
    if let Some(m) = icx.env.traits.laws.get(&idx).copied() {
        let declared = icx.env.resolve_spec_params(m.cx, &m.declaration.params, "trait law")?;
        if !declared.iter().map(|p| &p.2).eq(params.iter().map(|p| &p.2)) {
            icx.err(codes::IMPL_SIGNATURE_MISMATCH, src.item.span, "signature differs from trait law");
            return Err(());
        }
        for c in requires.drain(..) {
            entry.push(GhostStmt { kind: GhostKind::Assert { prop: c.prop, hint: Hint::Auto }, site: Site(0), span: c.span });
        }
        let saved = std::mem::take(&mut icx.scope);
        icx.scope = declared.iter().enumerate().map(|(i, p)| (p.0.clone(), Var::Local(LocalId(i as u32)))).collect();
        icx.cx = m.cx;
        for c in &m.declaration.clauses {
            let (dst, expr) = match &c.kind {
                ClauseKind::Requires(e) => (&mut requires, &e.expr),
                ClauseKind::Ensures(e) => (&mut ensures, &e.expr),
                _ => return Err(()),
            };
            dst.push(Clause { prop: icx.spec_bool(expr, SMode::params())?, origin: clause_origin(m.cx.role), span: c.span });
        }
        icx.cx = src.ctx();
        icx.scope = saved;
    }
    let body = match kind {
        LemmaSrc::Axiom(_) => None,
        // A lemma without a proof is a trait or impl member, refused at load.
        LemmaSrc::Lemma(ast::LemmaItem { body: None, name, .. }) => {
            let (code, msg) = crate::beyond_0_1(makoto_syntax::codes::Unsupported::Traits);
            icx.err(code, name.span, msg);
            failed = true;
            None
        }
        LemmaSrc::Lemma(ast::LemmaItem { body: Some(proof), .. }) => match icx.proof_steps(proof, SMode::proof()) {
            Ok(mut steps) => {
                entry.append(&mut steps);
                let mut next = 0;
                number_steps(&mut entry, &mut next);
                Some(entry)
            }
            Err(()) => {
                failed = true;
                None
            }
        },
    };
    if failed {
        return Err(());
    }
    let name = qname.to_string();
    let recursive = body.as_ref().is_some_and(|b| steps_call(b, id));
    let item_span = src.item.span;
    if recursive && decreases.is_empty() {
        icx.err(codes::RECURSION_WITHOUT_DECREASES, item_span, format!("the lemma `{name}` calls itself and needs a `decreases` measure"));
        return Err(());
    }
    if !recursive && !decreases.is_empty() {
        icx.err(codes::DECREASES_WITHOUT_RECURSION, dec_span.unwrap_or(item_span), format!("`decreases` on `{name}`, which does not call itself"));
        return Err(());
    }
    let locals = std::mem::take(&mut icx.locals);
    Ok(Lemma {
        name: qname,
        params: (0..params.len()).map(|k| LocalId(k as u32)).collect(),
        locals,
        requires,
        ensures,
        decreases,
        body,
        public: icx.env.def_public(crate::env::Def::Lemma(idx)),
        span: item_span,
    })
}

// ---------------------------------------------------------------------------------------------
// Examples (ch. 02 §10.2)

pub(crate) fn lower_example(env: &mut Env, idx: usize) -> R<Example> {
    let src = env.examples[idx].src;
    let ex = env.examples[idx].ex;
    let k = env.examples[idx].k;
    let module = env.module_name(src.module).to_string();
    let cx = src.ctx();
    let def = crate::body::resolve_value(env, cx, &ex.callee)?;
    let crate::body::ValueDef::Fn(fidx) = def else {
        env.err(codes::BAD_EXAMPLE, ex.callee.span, format!("an example observes an executable function, and `{}` is not one", ex.callee.name.name));
        return Err(());
    };
    let fidx = if env.fns[fidx].template() {
        ItemCx::new(env, cx, Kind::Example).instance_for_example(fidx, ex)?
    } else {
        fidx
    };
    let sig = env.force_fn_sig(fidx)?;
    let span = src.item.span;
    if ex.args.len() != sig.params.len() {
        env.err(
            codes::BAD_EXAMPLE,
            span,
            format!("an example gives exactly one argument per parameter of `{}` (ghost parameters included): {} expected, {} given", ex.callee.name.name, sig.params.len(), ex.args.len()),
        );
        return Err(());
    }
    let mut icx = ItemCx::new(env, cx, Kind::Example);
    let m = SMode::closed();
    let mut args = Vec::new();
    let mut failed = false;
    for (a, p) in ex.args.iter().zip(&sig.params) {
        // An argument for a slice parameter is an array of any length.
        let elab = |icx: &mut ItemCx, e: &ast::Expr| -> R<Spec> {
            if p.utf8 {
                icx.require_utf8(e)?;
            }
            if matches!(e.kind, ast::ExprKind::Str(_)) && p.mode != ParamMode::Ref {
                icx.err(codes::BAD_EXAMPLE, e.span, "a string literal supplies an immutable loan");
                return Err(());
            }
            match &p.ty {
                Ty::Slice(et) => {
                    let s = icx.spec(e, Some(&p.ty), m)?;
                    match &s.ty {
                        Ty::Array(x, _) if x == et => Ok(s),
                        _ => {
                            let (x, y) = (icx.env.ty_str(&s.ty), icx.env.ty_str(et));
                            icx.err(codes::TYPE_MISMATCH, e.span, format!("expected an array of `{y}` for a slice parameter, found `{x}`"));
                            Err(())
                        }
                    }
                }
                t => icx.spec_at(e, t, m),
            }
        };
        let before = elab(&mut icx, &a.before.expr);
        let after = match (&a.after, p.mode) {
            (Some(af), ParamMode::RefMut) => Some(elab(&mut icx, &af.expr)),
            (None, ParamMode::RefMut) => {
                icx.err(codes::BAD_EXAMPLE, a.span, format!("parameter `{}` is `&mut`: write its entry and final values as `before => after`", p.name));
                failed = true;
                None
            }
            (Some(af), _) => {
                icx.err(codes::BAD_EXAMPLE, af.span(), format!("only a `&mut` parameter takes `before => after`, and `{}` is not one", p.name));
                failed = true;
                None
            }
            (None, _) => None,
        };
        match (before, after.transpose()) {
            (Ok(b), Ok(af)) => args.push(ExampleArg { before: b, after: af }),
            _ => failed = true,
        }
    }
    let (outcome, positive) = match (&ex.outcome, sig.ret == Ty::Unit) {
        (None, true) => (None, true),
        (None, false) => {
            let t = icx.env.ty_str(&sig.ret);
            icx.err(codes::BAD_EXAMPLE, span, format!("`{}` returns `{t}`: the example needs an outcome (`admits v` or `forbids v`)", ex.callee.name.name));
            return Err(());
        }
        (Some(o), true) => {
            if o.cmp.is_positive() {
                icx.err(codes::BAD_EXAMPLE, o.cmp_span, "for a function returning `()`, write `example f(…);` for an admitted outcome or `example f(…) forbids ();` for a forbidden outcome");
                return Err(());
            }
            icx.spec_at(&o.value.expr, &Ty::Unit, m)?;
            (None, false)
        }
        (Some(o), false) => {
            let v = icx.spec_at(&o.value.expr, &sig.ret, m);
            match v {
                Ok(v) => (Some(v), o.cmp.is_positive()),
                Err(()) => return Err(()),
            }
        }
    };
    if failed {
        return Err(());
    }
    let _ = Var::Poisoned;
    Ok(Example {
        name: QName::new(module, format!("@example{k}")),
        callee: Env::fn_id(fidx),
        args,
        outcome,
        positive,
        span,
    })
}
