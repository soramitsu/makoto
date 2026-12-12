//! [0.2] The data features of plan lane L2 inside specifications: views `e@` of arrays and
//! slices, tuples and tuple fields, variant, tuple-struct and `Ok`/`Err` constructors, and
//! `match` over payload enums, `Result`, `Option` and tuples (ch. 02 §2, ch. 01 §8.4).
//!
//! `spec.rs` (lane L3's file) calls these from one-line arms. A specification `match` arm
//! lowers to one flat `SpecPattern` (`Bind` for enums, `Some`/`None` for `Option`); the
//! irrefutable sub-patterns under it (tuple and struct destructuring, bindings, `_`) become
//! `Let`s of field projections around the arm body. More complex matches use the same
//! constructor partitions as exhaustiveness checking to emit nested flat matches.

mod collections;
mod decision;

use crate::body::{ItemCx, ValueDef, Var, R};
use crate::codes;
use crate::patterns::{check_match, Pt};
use crate::spec::SMode;
use makoto_base::Span;
use makoto_core::*;
use makoto_syntax::ast;

fn sp(kind: SpecKind, ty: Ty, span: Span) -> Spec {
    Spec::new(kind, ty, span)
}

impl<'e, 'a> ItemCx<'e, 'a> {
    fn view_method(&mut self, t: &Ty) -> Option<usize> {
        let (Ty::Struct(id) | Ty::Enum(id)) = self.env.strip(t) else { return None };
        self.env.views.get(&id).copied()
    }

    /// A declared view calls the checked spec function on the value. Built-in
    /// sequence views retain their representation in Core.
    pub(crate) fn spec_view(&mut self, x: &ast::Expr, span: Span, m: SMode) -> R<Spec> {
        let b = self.spec(x, None, m)?;
        if let Some(idx) = self.view_method(&b.ty) {
            if !self.env.check_access(self.cx, crate::env::Def::SpecFn(idx), span) {
                return Err(());
            }
            if !m.calls_ok {
                self.err(codes::BAD_REFINEMENT, span, "a view call is not allowed in this predicate");
                return Err(());
            }
            let sig = self.env.force_spec_sig(idx)?;
            let receiver = self.spec_coerce(b, &sig.params[0].2, span)?;
            return Ok(sp(SpecKind::Call(self.env.spec_id(idx), vec![receiver]), sig.ret, span));
        }
        self.as_seq(b, span)
    }

    /// The type of `e@`, if it can be synthesised.
    pub(crate) fn synth_view(&mut self, x: &ast::Expr) -> Option<Ty> {
        match self.spec_synth(x)? {
            Ty::Array(t, _) | Ty::Slice(t) | Ty::Vec(t) | Ty::Seq(t) => Some(Ty::Seq(t)),
            t => {
                let idx = self.view_method(&t)?;
                self.env.force_spec_sig(idx).ok().map(|s| s.ret)
            }
        }
    }

    /// `(a, b, …)` in a specification.
    pub(crate) fn spec_tuple(&mut self, xs: &[ast::Expr], hint: Option<&Ty>, span: Span, m: SMode) -> R<Spec> {
        let hinted = match hint.map(|h| self.env.strip(h)) {
            Some(Ty::Struct(id)) if self.env.is_tuple(&Ty::Struct(id)) => Some(self.env.struct_fields(id).into_iter().map(|f| f.ty).collect::<Vec<_>>()),
            _ => None,
        };
        let mut elems = Vec::new();
        let mut ok = true;
        for (k, x) in xs.iter().enumerate() {
            let r = match hinted.as_ref().and_then(|ts| ts.get(k)) {
                Some(t) if hinted.as_ref().is_some_and(|ts| ts.len() == xs.len()) => self.spec_at(x, t, m),
                _ => self.spec(x, None, m),
            };
            match r {
                Ok(s) => elems.push(s),
                Err(()) => ok = false,
            }
        }
        if !ok {
            return Err(());
        }
        let tys: Vec<Ty> = elems.iter().map(|s| s.ty.clone()).collect();
        if let Some(t) = tys.iter().find(|t| matches!(t, Ty::MathInt | Ty::MathNat | Ty::Seq(_))) {
            let t = self.env.ty_str(t);
            self.err(codes::TYPE_MISMATCH, span, format!("a tuple component of the specification type `{t}`: tuples hold executable values"));
            return Err(());
        }
        let ty = self.env.tuple_ty(tys);
        let Ty::Struct(id) = ty else { return Ok(sp(SpecKind::Unit, Ty::Unit, span)) };
        Ok(sp(SpecKind::Struct(id, elems), Ty::Struct(id), span))
    }

    /// `t.k` in a specification.
    pub(crate) fn spec_tuple_field(&mut self, base: &ast::Expr, index: u32, index_span: Span, m: SMode) -> R<Spec> {
        let b = self.spec(base, None, m)?;
        let (k, t) = self.tuple_field_proj(b.ty.spec_field_base(), index, index_span)?;
        Ok(sp(SpecKind::Field(Box::new(b), k), t, index_span))
    }

    /// The type of `t.k`, if it can be synthesised.
    pub(crate) fn synth_tuple_field(&mut self, base: &ast::Expr, index: u32) -> Option<Ty> {
        match self.spec_synth(base)?.spec_field_base() {
            Ty::Struct(id) => self.env.struct_fields(*id).into_iter().find(|f| f.name == index.to_string()).map(|f| f.ty),
            _ => None,
        }
    }

    /// A constructor call in a specification (`Ok(e)`, `Err(e)`, `E::V(…)`, `S(…)`), or
    /// `None` when `c` is not one (the caller elaborates it as a spec-function call).
    pub(crate) fn spec_ctor(&mut self, c: &ast::Call, hint: Option<&Ty>, span: Span, m: SMode) -> Option<R<Spec>> {
        if c.callee.prefix.is_none() && (c.callee.name.name == "Ok" || c.callee.name.name == "Err") && self.env.lookup_local_ns(self.cx.module, &c.callee.name.name).is_none() {
            return Some(self.spec_result_ctor(u32::from(c.callee.name.name == "Err"), c, hint, span, m));
        }
        if c.callee.prefix.is_none() && self.lookup(&c.callee.name.name).is_some() {
            return None;
        }
        self.env.quiet += 1;
        let def = self.resolve_value(&c.callee);
        self.env.quiet -= 1;
        match def {
            Ok(ValueDef::Variant(id, k)) => Some(self.spec_variant(id, k, c, span, m)),
            Ok(ValueDef::Type(idx)) => Some(match self.env.type_of_def(idx, c.callee.span) {
                Ok(Ty::Struct(id)) => self.tuple_struct_signature(id, c, span).and_then(|(name, tys)| {
                    self.spec_args(&name, &c.args, &tys, span, m).map(|args| sp(SpecKind::Struct(id, args), Ty::Struct(id), span))
                }),
                Ok(t) => {
                    let ts = self.env.ty_str(&t);
                    self.err(codes::WRONG_KIND, c.callee.span, format!("`{ts}` is not a function or a tuple struct"));
                    Err(())
                }
                Err(()) => Err(()),
            }),
            _ => None,
        }
    }

    /// The type of a constructor call, if `c` is one and the type can be synthesised.
    pub(crate) fn synth_ctor(&mut self, c: &ast::Call) -> Option<Ty> {
        if c.callee.prefix.is_none() && (c.callee.name.name == "Ok" || c.callee.name.name == "Err") {
            return None;
        }
        self.env.quiet += 1;
        let def = self.resolve_value(&c.callee);
        let t = match def {
            Ok(ValueDef::Variant(id, _)) => Some(Ty::Enum(id)),
            Ok(ValueDef::Type(idx)) => self.env.type_of_def(idx, c.callee.span).ok(),
            _ => None,
        };
        self.env.quiet -= 1;
        t
    }

    fn spec_result_ctor(&mut self, k: u32, c: &ast::Call, hint: Option<&Ty>, span: Span, m: SMode) -> R<Spec> {
        let parts = hint.map(|h| self.env.strip(h)).and_then(|h| self.env.result_parts(&h));
        let Some((ok, err)) = parts else {
            let n = &c.callee.name.name;
            self.err(codes::CANNOT_INFER, span, format!("cannot infer the `Result` type of `{n}(…)` here; compare it with a value of known type"));
            return Err(());
        };
        let rt = self.env.result_ty(ok.clone(), err.clone());
        let Ty::Enum(id) = rt else { return Err(()) };
        let t = if k == 0 { ok } else { err };
        let args = self.spec_args(&c.callee.name.name, &c.args, &[t], span, m)?;
        Ok(sp(SpecKind::Variant(id, k, args), Ty::Enum(id), span))
    }

    fn spec_variant(&mut self, id: TypeId, k: u32, c: &ast::Call, span: Span, m: SMode) -> R<Spec> {
        let vs = self.env.enum_variant_infos(id);
        let Some(v) = vs.get(k as usize).cloned() else { return Err(()) };
        let name = format!("{}::{}", self.env.ty_str(&Ty::Enum(id)), v.name);
        if v.fields.is_empty() || !matches!(v.shape, crate::env::VariantShape::Tuple) {
            self.err(codes::BAD_ARGUMENTS, span, format!("`{name}` does not take positional arguments"));
            return Err(());
        }
        let tys: Vec<Ty> = v.fields.into_iter().map(|f| f.ty).collect();
        let args = self.spec_args(&name, &c.args, &tys, span, m)?;
        Ok(sp(SpecKind::Variant(id, k, args), Ty::Enum(id), span))
    }

    fn spec_args(&mut self, name: &str, args: &[ast::Arg], tys: &[Ty], span: Span, m: SMode) -> R<Vec<Spec>> {
        if args.len() != tys.len() {
            self.err(codes::BAD_ARGUMENTS, span, format!("`{name}` takes {} argument(s), {} given", tys.len(), args.len()));
            return Err(());
        }
        let mut out = Vec::new();
        let mut ok = true;
        for (a, t) in args.iter().zip(tys) {
            if a.borrow.is_some() {
                self.err(codes::BAD_ARGUMENTS, a.span, "a borrow is not a specification expression");
                ok = false;
                continue;
            }
            match self.spec_at(&a.expr, t, m) {
                Ok(s) => out.push(s),
                Err(()) => ok = false,
            }
        }
        if ok {
            Ok(out)
        } else {
            Err(())
        }
    }

    /// A specification `match` (0.2 profile).
    pub(crate) fn spec_match_02(&mut self, mm: &ast::MatchExpr, hint: Option<&Ty>, span: Span, m: SMode) -> R<Spec> {
        let s = self.spec(&mm.scrutinee, None, m)?;
        let pats: Vec<&ast::Pattern> = mm.arms.iter().map(|a| &a.pattern).collect();
        let cx = self.cx;
        let pts = check_match(self.env, cx, &s.ty, &pats, span, false)?;
        // A scrutinee that an arm destructures is named once, so that the projections do not
        // repeat it.
        let nested = pts.iter().any(decision::needs_tree)
            || !matches!(self.env.strip(&s.ty), Ty::Enum(_) | Ty::Option(_) | Ty::Int(_) | Ty::MathInt | Ty::MathNat | Ty::Bool);
        let named = nested || pts.iter().any(|p| matches!(p, Pt::Bind { .. } | Pt::Fields(_)));
        let (scrut_b, scrut) = if named {
            let b = self.binder("scrutinee", s.ty.clone());
            let v = sp(SpecKind::Bound(b.id), s.ty.clone(), mm.scrutinee.span);
            (Some((b, s.clone())), v)
        } else {
            (None, s.clone())
        };
        let t = match hint {
            Some(h) => h.clone(),
            None => {
                let mut found = None;
                for (a, p) in mm.arms.iter().zip(&pts) {
                    let mark = self.scope_mark();
                    if self.bind_synth(&s.ty, p).is_ok() {
                        found = self.spec_synth(&a.body);
                    }
                    self.scope_reset(mark);
                    if found.is_some() {
                        break;
                    }
                }
                found.unwrap_or(Ty::MathInt)
            }
        };
        if nested {
            let body = decision::lower(self, mm, pts, scrut, &t, span, m)?;
            return Ok(wrap_lets(scrut_b.into_iter().collect(), body));
        }
        let mut arms = Vec::new();
        let mut ok = true;
        for ((a, p), ap) in mm.arms.iter().zip(&pts).zip(&pats) {
            let mark = self.scope_mark();
            let r = self.spec_arm(&scrut, p, ap.span).and_then(|(pattern, lets)| {
                let body = self.spec_at(&a.body, &t, m)?;
                Ok(SpecArm { pattern, body: wrap_lets(lets, body) })
            });
            self.scope_reset(mark);
            match r {
                Ok(arm) => arms.push(arm),
                Err(()) => ok = false,
            }
        }
        if !ok {
            return Err(());
        }
        let body = sp(SpecKind::Match(Box::new(scrut), arms), t.clone(), span);
        Ok(match scrut_b {
            Some((b, v)) => sp(SpecKind::Let(b, Box::new(v), Box::new(body)), t, span),
            None => body,
        })
    }

    /// Bind the names of `p` as synthesis-only variables (to guess an arm's type).
    fn bind_synth(&mut self, ty: &Ty, p: &Pt) -> R<()> {
        match p {
            Pt::Bind { name, .. } => {
                self.bind(&name.name, Var::Synth(Some(ty.clone())));
                Ok(())
            }
            Pt::Variant { index, fields } => {
                let tys = self.field_types(ty, Some(*index));
                fields.iter().zip(tys).try_for_each(|(f, t)| self.bind_synth(&t, f))
            }
            Pt::Fields(fields) => {
                let tys = self.field_types(ty, None);
                fields.iter().zip(tys).try_for_each(|(f, t)| self.bind_synth(&t, f))
            }
            _ => Ok(()),
        }
    }

    fn field_types(&mut self, ty: &Ty, variant: Option<u32>) -> Vec<Ty> {
        match (self.env.strip(ty), variant) {
            (Ty::Option(t), Some(1)) => vec![*t],
            (Ty::Enum(id), Some(k)) => self.env.enum_variant_infos(id).get(k as usize).map(|v| v.fields.iter().map(|f| f.ty.clone()).collect()).unwrap_or_default(),
            (Ty::Struct(id), None) => self.env.struct_fields(id).into_iter().map(|f| f.ty).collect(),
            _ => Vec::new(),
        }
    }

    /// One arm: its flat pattern, and the `Let`s that bind its nested names (outermost first).
    fn spec_arm(&mut self, scrut: &Spec, p: &Pt, span: Span) -> R<(SpecPattern, Vec<(Binder, Spec)>)> {
        let mut lets = Vec::new();
        let pattern = match p {
            Pt::Wild => SpecPattern::Wildcard,
            Pt::Bind { .. } | Pt::Fields(_) => {
                self.destructure(scrut.clone(), p, &mut lets, span)?;
                SpecPattern::Wildcard
            }
            Pt::Bool(b) => SpecPattern::Bool(*b),
            Pt::Int(v) => SpecPattern::Int(v.to_string()),
            Pt::Variant { index, fields } => {
                let tys = self.field_types(&scrut.ty, Some(*index));
                let base = self.env.strip(&scrut.ty);
                if let Ty::Option(_) = base {
                    match (index, fields.first()) {
                        (0, _) => SpecPattern::None,
                        (_, Some(Pt::Wild)) => SpecPattern::Some(None),
                        (_, Some(f)) => {
                            let b = self.payload_binder(f, &tys[0], &mut lets, span)?;
                            SpecPattern::Some(Some(b))
                        }
                        (_, None) => SpecPattern::Some(None),
                    }
                } else if matches!(base, Ty::Enum(id) if !self.env.enum_has_payloads(id)) {
                    SpecPattern::Variant(*index)
                } else {
                    let mut binders = Vec::new();
                    for (f, t) in fields.iter().zip(&tys) {
                        binders.push(match f {
                            Pt::Wild => None,
                            f => Some(self.payload_binder(f, t, &mut lets, span)?),
                        });
                    }
                    SpecPattern::Bind { variant: *index, binders }
                }
            }
            Pt::Range(..) | Pt::Or(_) => return Err(self.spec_pattern_unsupported(span, "a range or or-pattern")),
        };
        Ok((pattern, lets))
    }

    /// The binder of one payload field: the name itself, or a fresh binder destructured by
    /// `Let`s when the field's pattern is an irrefutable tuple or struct pattern.
    fn payload_binder(&mut self, f: &Pt, t: &Ty, lets: &mut Vec<(Binder, Spec)>, span: Span) -> R<Binder> {
        match f {
            Pt::Bind { name, .. } => {
                let b = self.binder(&name.name, t.clone());
                self.bind(&name.name, Var::Bound(b.id, t.clone()));
                Ok(b)
            }
            Pt::Fields(_) | Pt::Wild => {
                let b = self.binder("payload", t.clone());
                let whole = sp(SpecKind::Bound(b.id), t.clone(), span);
                self.destructure(whole, f, lets, span)?;
                Ok(b)
            }
            _ => Err(self.spec_pattern_unsupported(span, "a refutable pattern nested in a variant pattern")),
        }
    }

    /// Bind the names of the irrefutable pattern `p` against the value `v` by `Let`s.
    fn destructure(&mut self, v: Spec, p: &Pt, lets: &mut Vec<(Binder, Spec)>, span: Span) -> R<()> {
        match p {
            Pt::Wild => Ok(()),
            Pt::Or(_) if p.irrefutable() && !p.binds() => Ok(()),
            Pt::Bind { name, .. } => {
                let b = self.binder(&name.name, v.ty.clone());
                self.bind(&name.name, Var::Bound(b.id, v.ty.clone()));
                lets.push((b, v));
                Ok(())
            }
            Pt::Fields(fields) => {
                let tys = self.field_types(&v.ty, None);
                for (k, (f, t)) in fields.iter().zip(tys).enumerate() {
                    let proj = sp(SpecKind::Field(Box::new(v.clone()), k as u32), t, span);
                    self.destructure(proj, f, lets, span)?;
                }
                Ok(())
            }
            _ => Err(self.spec_pattern_unsupported(span, "a refutable pattern nested in a tuple or struct pattern")),
        }
    }

    fn spec_pattern_unsupported(&mut self, span: Span, what: &str) {
        self.err(codes::BAD_PATTERN, span, format!("not yet supported by this 0.2 front end: {what} in a specification"));
    }
}

/// `let b1 = v1; … body`, outermost first.
fn wrap_lets(lets: Vec<(Binder, Spec)>, body: Spec) -> Spec {
    lets.into_iter().rev().fold(body, |acc, (b, v)| {
        let (t, span) = (acc.ty.clone(), acc.span);
        Spec::new(SpecKind::Let(b, Box::new(v), Box::new(acc)), t, span)
    })
}
