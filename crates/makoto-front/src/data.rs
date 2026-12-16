//! [0.2] Data constructors and their eliminators in executable code (ch. 01 §8.4, §8.5): tuple
//! literals and tuple fields, variant constructors `E::V(..)`, `E::V { .. }`, `Ok(..)` and
//! `Err(..)`, tuple-struct constructors `S(..)`, inherent method calls `x.m(..)` and
//! `T::m(..)`, and the `?` operator.

use crate::body::{ItemCx, R};
use crate::codes;
use crate::env::VariantShape;
use crate::exec::{Ex, Lo, Pos2, Val};
use makoto_base::Span;
use makoto_core::*;
use makoto_syntax::ast::{self, BorrowKind, ExprKind};

impl<'e, 'a> ItemCx<'e, 'a> {
    /// `(a, b, …)`: a struct value of the tuple type, elements evaluated left to right.
    pub(crate) fn exec_tuple(&mut self, xs: &[ast::Expr], hint: Option<&Ty>, span: Span) -> Ex {
        let hints: Vec<Option<Ty>> = match hint.map(|h| self.env.strip(h)) {
            Some(Ty::Struct(id)) if self.env.is_tuple(&Ty::Struct(id)) => {
                let fs = self.env.struct_fields(id);
                if fs.len() == xs.len() {
                    fs.into_iter().map(|f| Some(f.ty)).collect()
                } else {
                    vec![None; xs.len()]
                }
            }
            _ => vec![None; xs.len()],
        };
        let list: Vec<(&ast::Expr, Option<Ty>)> = xs.iter().zip(hints).collect();
        let Some(ops) = self.exec_operand_list(&list)? else { return Ok(None) };
        let mut elems = Vec::new();
        for ((_, t), x) in ops.iter().zip(xs) {
            if !self.env.check_formation(t, crate::types::Pos::Field, x.span) {
                return Err(());
            }
            elems.push(t.clone());
        }
        let ty = self.env.tuple_ty(elems);
        let Ty::Struct(id) = ty else {
            self.err(codes::INTERNAL, span, "a tuple of fewer than two elements");
            return Err(());
        };
        Ok(Some(Val { lo: Lo::Rv(Rvalue::Struct { ty: id, fields: ops.into_iter().map(|(o, _)| o).collect() }), ty }))
    }

    /// The field index and type of `.k` on a tuple or tuple struct (`E0528` out of range).
    pub(crate) fn tuple_field_proj(&mut self, ty: &Ty, index: u32, span: Span) -> R<(u32, Ty)> {
        let Ty::Struct(id) = ty else {
            let t = self.env.ty_str(ty);
            self.err(codes::BAD_PROJECTION, span, format!("no field `{index}` on a value of type `{t}`"));
            return Err(());
        };
        let fields = self.env.struct_fields(*id);
        let positional = !fields.is_empty() && fields.iter().enumerate().all(|(k, f)| f.name == k.to_string());
        if !positional {
            let t = self.env.ty_str(ty);
            self.err(codes::BAD_PROJECTION, span, format!("`{t}` is not a tuple or a tuple struct and has no field `{index}`"));
            return Err(());
        }
        let Some(f) = fields.get(index as usize) else {
            let t = self.env.ty_str(ty);
            self.err(codes::TUPLE_INDEX_RANGE, span, format!("`{t}` has {} fields; `.{index}` is out of range", fields.len()));
            return Err(());
        };
        if self.env.struct_module(*id) != self.cx.module && self.env.struct_module(*id) != usize::MAX && !f.public {
            let n = self.env.type_name(*id);
            self.err(codes::PRIVATE_FIELD, span, format!("field `{index}` of `{n}` is private to its module"));
            return Err(());
        }
        Ok((index, f.ty.clone()))
    }

    /// `E::V(a, …)` for a variant with positional fields, or `E::V` for a unit variant.
    pub(crate) fn exec_variant(&mut self, id: TypeId, index: u32, args: Option<&[ast::Arg]>, span: Span) -> Ex {
        let vs = self.env.enum_variant_infos(id);
        let Some(v) = vs.get(index as usize).cloned() else { return Err(()) };
        let name = format!("{}::{}", self.env.ty_str(&Ty::Enum(id)), v.name);
        match (v.shape, args) {
            (VariantShape::Unit, None) => return Ok(Some(Val { lo: Lo::Rv(Rvalue::Variant { ty: id, index, fields: Vec::new() }), ty: Ty::Enum(id) })),
            (VariantShape::Unit, Some(_)) => {
                self.err(codes::BAD_ARGUMENTS, span, format!("`{name}` is a unit variant: write it without arguments"));
                return Err(());
            }
            (VariantShape::Named, _) => {
                self.err(codes::BAD_ARGUMENTS, span, format!("`{name}` has named fields: write `{name} {{ .. }}`"));
                return Err(());
            }
            (VariantShape::Tuple, None) => {
                self.err(codes::BAD_ARGUMENTS, span, format!("`{name}` has a payload of {} field(s): write `{name}(..)`", v.fields.len()));
                return Err(());
            }
            (VariantShape::Tuple, Some(_)) => {}
        }
        let args = args.unwrap_or_default();
        let tys: Vec<Ty> = v.fields.into_iter().map(|f| f.ty).collect();
        let Some(ops) = self.value_args(&name, args, &tys, span)? else { return Ok(None) };
        Ok(Some(Val { lo: Lo::Rv(Rvalue::Variant { ty: id, index, fields: ops }), ty: Ty::Enum(id) }))
    }

    /// Value arguments of a constructor, typed and evaluated left to right.
    fn value_args(&mut self, name: &str, args: &[ast::Arg], tys: &[Ty], span: Span) -> R<Option<Vec<Operand>>> {
        if args.len() != tys.len() {
            self.err(codes::BAD_ARGUMENTS, span, format!("`{name}` takes {} argument{}, {} given", tys.len(), if tys.len() == 1 { "" } else { "s" }, args.len()));
            return Err(());
        }
        if let Some(a) = args.iter().find(|a| a.borrow.is_some()) {
            self.err(codes::BAD_ARGUMENTS, a.span, format!("the fields of `{name}` are passed by value; remove the borrow"));
            return Err(());
        }
        let list: Vec<(&ast::Expr, Option<Ty>)> = args.iter().zip(tys).map(|(a, t)| (&a.expr, Some(t.clone()))).collect();
        let Some(ops) = self.exec_operand_list(&list)? else { return Ok(None) };
        Ok(Some(ops.into_iter().map(|(o, _)| o).collect()))
    }

    /// `Ok(x)` (`k` = 0) or `Err(e)` (`k` = 1): the other type argument comes from the expected
    /// type.
    pub(crate) fn exec_result_ctor(&mut self, k: u32, c: &ast::Call, hint: Option<&Ty>, span: Span) -> Ex {
        let name = if k == 0 { "Ok" } else { "Err" };
        let parts = hint.map(|h| self.env.strip(h)).and_then(|h| self.env.result_parts(&h));
        let Some((ok, err)) = parts else {
            self.err(
                codes::CANNOT_INFER,
                span,
                format!("cannot infer the `Result` type of `{name}(..)` here; give the binding or the function a `Result<T, E>` type"),
            );
            return Err(());
        };
        let pt = if k == 0 { ok.clone() } else { err.clone() };
        let Some(ops) = self.value_args(name, &c.args, &[pt], span)? else { return Ok(None) };
        let ty = self.env.result_ty(ok, err);
        let Ty::Enum(id) = ty else { return Err(()) };
        Ok(Some(Val { lo: Lo::Rv(Rvalue::Variant { ty: id, index: k, fields: ops }), ty }))
    }

    /// `S(a, …)` for a tuple struct.
    pub(crate) fn tuple_struct_signature(&mut self, id: TypeId, c: &ast::Call, span: Span) -> R<(String, Vec<Ty>)> {
        let fields = self.env.struct_fields(id);
        let positional = !fields.is_empty() && fields.iter().enumerate().all(|(k, f)| f.name == k.to_string());
        let name = self.env.ty_str(&Ty::Struct(id));
        if !positional {
            self.err(codes::WRONG_KIND, c.callee.span, format!("`{name}` is not a tuple struct: write `{name} {{ .. }}`"));
            return Err(());
        }
        if self.env.struct_module(id) != self.cx.module && fields.iter().any(|f| !f.public) {
            self.err(codes::PRIVATE_FIELD, span, format!("`{name}` has private fields and cannot be constructed outside its module"));
            return Err(());
        }
        Ok((name, fields.into_iter().map(|f| f.ty).collect()))
    }

    pub(crate) fn exec_tuple_struct(&mut self, id: TypeId, c: &ast::Call, span: Span) -> Ex {
        let (name, tys) = self.tuple_struct_signature(id, c, span)?;
        let Some(ops) = self.value_args(&name, &c.args, &tys, span)? else { return Ok(None) };
        Ok(Some(Val { lo: Lo::Rv(Rvalue::Struct { ty: id, fields: ops }), ty: Ty::Struct(id) }))
    }

    /// `E::V { x: a, … }` for a variant with named fields (fields evaluated in textual order).
    pub(crate) fn exec_variant_struct(&mut self, id: TypeId, index: u32, s: &ast::StructLit, span: Span) -> Ex {
        let vs = self.env.enum_variant_infos(id);
        let Some(v) = vs.get(index as usize).cloned() else { return Err(()) };
        let name = format!("{}::{}", self.env.ty_str(&Ty::Enum(id)), v.name);
        if v.shape != VariantShape::Named {
            self.err(codes::BAD_STRUCT_LITERAL, s.path.span, format!("`{name}` has no named fields"));
            return Err(());
        }
        let mut slots: Vec<Option<usize>> = vec![None; v.fields.len()];
        let mut list: Vec<(&ast::Expr, Option<Ty>)> = Vec::new();
        for fi in &s.fields {
            let Some(k) = v.fields.iter().position(|f| f.name == fi.name.name) else {
                self.err(codes::UNKNOWN_MEMBER, fi.name.span, format!("`{name}` has no field `{}`", fi.name.name));
                return Err(());
            };
            if slots[k].is_some() {
                self.err(codes::BAD_STRUCT_LITERAL, fi.name.span, format!("field `{}` is given twice", fi.name.name));
                return Err(());
            }
            slots[k] = Some(list.len());
            list.push((&fi.value, Some(v.fields[k].ty.clone())));
        }
        if let Some(k) = slots.iter().position(Option::is_none) {
            self.err(codes::BAD_STRUCT_LITERAL, span, format!("missing field `{}`", v.fields[k].name));
            return Err(());
        }
        let Some(ops) = self.exec_operand_list(&list)? else { return Ok(None) };
        let fields = slots.into_iter().map(|sl| ops[sl.unwrap_or(0)].0.clone()).collect();
        Ok(Some(Val { lo: Lo::Rv(Rvalue::Variant { ty: id, index, fields }), ty: Ty::Enum(id) }))
    }

    /// The type of a receiver expression, without evaluating it.
    fn receiver_ty(&mut self, e: &ast::Expr) -> Option<Ty> {
        self.env.quiet += 1;
        let t = self.exec_synth(e);
        self.env.quiet -= 1;
        t
    }

    /// `x.m(a, …)`: an inherent method of `x`'s type, with the receiver lent or passed as the
    /// method declares (ch. 01 §8.5). The receiver is the first argument of the call.
    pub(crate) fn exec_method_call(&mut self, mc: &ast::MethodCall, span: Span, pos: Pos2) -> Ex {
        let Some(rt) = self.receiver_ty(&mc.receiver) else {
            self.err(codes::CANNOT_INFER, mc.receiver.span, "cannot determine the type of this receiver; bind it to an annotated local first");
            return Err(());
        };
        let base = self.env.strip(&rt);
        if let Ty::Vec(elem) = &base {
            if matches!(mc.method.name.as_str(), "try_push" | "try_reserve" | "capacity" | "push_within_capacity" | "pop") {
                return self.vec_method(mc, elem, span, pos);
            }
        }
        let found = match self.env.trait_receiver(&base) {
            Some(id) => self.env.resolve_method(self.cx, id, &mc.method)?,
            None => None,
        };
        let Some(fi) = found else {
            let t = self.env.ty_str(&rt);
            self.err(codes::METHOD_NOT_FOUND, mc.method.span, format!("no method `{}` on a value of type `{t}`", mc.method.name));
            return Err(());
        };
        let has_receiver = self.env.fns[fi].head().1.self_param.is_some();
        if !has_receiver {
            let t = self.env.ty_str(&rt);
            self.err(
                codes::METHOD_NOT_FOUND,
                mc.method.span,
                format!("`{}` is an associated function of `{t}`, not a method: call it as `{t}::{}(..)`", mc.method.name, mc.method.name),
            );
            return Err(());
        }
        self.check_method_visible(fi, mc.method.span)?;
        let sig = self.env.force_fn_sig(fi)?;
        let borrow = match sig.params.first().map(|p| p.mode) {
            Some(ParamMode::Ref) => Some(BorrowKind::Shared),
            Some(ParamMode::RefMut) => Some(BorrowKind::Mut),
            _ => None,
        };
        let mut args = vec![ast::Arg { borrow, expr: (*mc.receiver).clone(), span: mc.receiver.span }];
        args.extend(mc.args.iter().cloned());
        let call = ast::Call {
            callee: ast::Path { prefix: None, name: mc.method.clone(), span: mc.method.span },
            generics: None,
            args,
        };
        self.exec_typed_call(crate::env::Env::fn_id(fi), sig, &call, span, pos)
    }

    /// A method of another module is callable only when it is `pub`.
    pub(crate) fn check_method_visible(&mut self, fi: usize, span: Span) -> R<()> {
        if self.env.fns[fi].module == self.cx.module {
            return Ok(());
        }
        let public = self.env.def_public(crate::env::Def::Fn(fi));
        if !public {
            let n = self.env.fns[fi].name.clone();
            self.err(codes::PRIVATE_ITEM, span, format!("method `{n}` is private to its module"));
            return Err(());
        }
        Ok(())
    }

    /// `e?` (ch. 01 §8.4): on `Ok(x)` or `Some(x)` the value `x`; on `Err(y)` a return of
    /// `Err(y)`, on `None` a return of `None`. The error types must be equal (the reflexive
    /// `From` impl; other `From` impls come with traits, plan lane L3).
    pub(crate) fn exec_try(&mut self, x: &ast::Expr, span: Span, pos: Pos2) -> Ex {
        let ret = self.fn_ret();
        let hint = match (self.env.result_parts(&ret), &ret) {
            (Some((_, e)), _) => self.result_hint_for(x, e),
            (None, Ty::Option(_)) => None,
            _ => None,
        };
        // A top-level `let x = f(&mut a)?;` first completes the entire
        // call and its write-back, then branches on the returned value.
        // An inner `?` in a larger expression keeps its nested position.
        let Some(v) = self.exec(x, hint.as_ref(), pos)? else { return Ok(None) };
        let vt = self.env.strip(&v.ty);
        let t = self.temp(v.ty.clone(), x.span);
        let rv = Self::rv_of(v);
        self.emit(StmtKind::Let { dst: t, rv }, x.span);
        let scrut = self.copy_or_move(t);
        match (self.env.result_parts(&vt), &vt) {
            (Some((ok, e1)), _) => {
                let Some((_, e2)) = self.env.result_parts(&ret) else {
                    let r = self.env.ty_str(&ret);
                    self.err(codes::BAD_TRY_RETURN, span, format!("`?` on a `Result` needs a function that returns `Result<_, _>`, and this one returns `{r}`"));
                    return Err(());
                };
                // The reflexive `From` is the identity; any other conversion is the instance the
                // monomorphiser resolves (lane L3), called on the error.
                let convert = if e1 == e2 { None } else { crate::mono::from_impl(self.env, &e1, &e2) };
                if e1 != e2 && convert.is_none() {
                    let (a, b) = (self.env.ty_str(&e1), self.env.ty_str(&e2));
                    self.err(codes::NO_FROM_FOR_TRY, span, format!("`?` converts the error with `From`: there is no impl of `From<{a}>` for `{b}` (only the reflexive one in this front end)"));
                    return Err(());
                }
                let Ty::Enum(ret_id) = ret.clone() else { return Err(()) };
                let xl = self.temp(ok.clone(), span);
                let yl = self.temp(e1.clone(), span);
                let (err_block, _, ()) = self.sub_block(|this| {
                    let mut y = this.copy_or_move(yl);
                    if let Some(f) = convert {
                        let z = this.temp(e2.clone(), span);
                        this.emit(StmtKind::Call { dst: Some(z), callee: Callee::Fn(f), args: vec![Arg::Value(y)], ghost_args: Vec::new() }, span);
                        y = this.copy_or_move(z);
                    }
                    let r = this.temp(ret.clone(), span);
                    this.emit(StmtKind::Let { dst: r, rv: Rvalue::Variant { ty: ret_id, index: 1, fields: vec![y] } }, span);
                    let o = this.copy_or_move(r);
                    this.emit(StmtKind::Return { value: Some(o) }, span);
                    this.reachable = false;
                });
                let arms = vec![
                    SwitchArm { pattern: Pattern::Bind { variant: 0, binds: vec![Some(xl)] }, body: Vec::new() },
                    SwitchArm { pattern: Pattern::Bind { variant: 1, binds: vec![Some(yl)] }, body: err_block },
                ];
                self.emit(StmtKind::Switch { scrutinee: scrut, arms }, span);
                Ok(Some(Val { lo: Lo::Op(self.copy_or_move(xl)), ty: ok }))
            }
            (None, Ty::Option(payload)) => {
                if !matches!(ret, Ty::Option(_)) {
                    let r = self.env.ty_str(&ret);
                    self.err(codes::BAD_TRY_RETURN, span, format!("`?` on an `Option` needs a function that returns `Option<_>`, and this one returns `{r}`"));
                    return Err(());
                }
                let payload = (**payload).clone();
                let xl = self.temp(payload.clone(), span);
                let (none_block, _, ()) = self.sub_block(|this| {
                    let r = this.temp(ret.clone(), span);
                    this.emit(StmtKind::Let { dst: r, rv: Rvalue::None }, span);
                    let o = this.copy_or_move(r);
                    this.emit(StmtKind::Return { value: Some(o) }, span);
                    this.reachable = false;
                });
                let some = if self.env.is_copy(&payload) { Pattern::Some(Some(xl)) } else { Pattern::Bind { variant: 1, binds: vec![Some(xl)] } };
                let arms = vec![SwitchArm { pattern: some, body: Vec::new() }, SwitchArm { pattern: Pattern::None, body: none_block }];
                self.emit(StmtKind::Switch { scrutinee: scrut, arms }, span);
                Ok(Some(Val { lo: Lo::Op(self.copy_or_move(xl)), ty: payload }))
            }
            _ => {
                let t = self.env.ty_str(&vt);
                self.err(codes::BAD_TRY_RETURN, x.span, format!("`?` applies to a `Result` or an `Option`, not to a value of type `{t}`"));
                Err(())
            }
        }
    }

    /// The expected type of `e` in `e?` when `e` is `Ok(..)`/`Err(..)` written directly: a
    /// `Result` with the function's error type (so that the constructor can be typed).
    fn result_hint_for(&mut self, e: &ast::Expr, err: Ty) -> Option<Ty> {
        let ExprKind::Call(c) = &e.kind else { return None };
        if c.callee.prefix.is_some() || c.callee.name.name != "Ok" {
            return None;
        }
        let a = c.args.first()?;
        let t = self.receiver_ty(&a.expr)?;
        Some(self.env.result_ty(t, err))
    }
}
