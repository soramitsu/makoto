//! Specification expressions (ch. 02): typing with literal inference, lifting of machine
//! integers to `int` (ch. 02 §2.1), the array/slice-to-sequence view, mixed equality, comparison
//! chains, quantifiers, `old`/`result`/`self` placement, and lowering to Core [`Spec`].
//!
//! Everything is made explicit (ch. 03 §1 rule 7): `Lift` exactly on the operands of
//! arithmetic and ordered comparisons whose type is not `int`, and on the non-`int` operands
//! of a mixed integer-like `==`/`!=`; `View` where an array or slice is used as a sequence;
//! `Coerce` at every change of scalar refinement; a comparison chain as strict `Let`s of all
//! operands (binders named `chain`) followed by the right-nested conjunction.

use crate::body::{ItemCx, Kind, ValueDef, Var, R};
use crate::codes;
use crate::consts::CValue;
use crate::env::Def;
use crate::patterns::{check_patterns, Pat};
use crate::types::{arithmetic_operand, int_ty, operator_note, Pos};
use makoto_base::Span;
use makoto_core::*;
use makoto_syntax::ast::{self, BinaryOp, CastKind, ExprKind, IntBound, UnaryOp};
use std::collections::BTreeSet;

/// Which locals a specification may mention.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Locals {
    /// None: a closed expression (examples, refinement predicates).
    Closed,
    /// Parameters only (contracts, measures of items, spec functions and lemma clauses).
    Params,
    /// Every local in scope (specifications inside a body).
    All,
}

/// The context of one specification expression.
#[derive(Clone, Copy, Debug)]
pub(crate) struct SMode {
    pub locals: Locals,
    pub old_ok: bool,
    pub in_old: bool,
    pub result: bool,
    pub quant_ok: bool,
    pub calls_ok: bool,
    /// Present only while elaborating an embedded heap postcondition (04 §9.8).
    pub heap_post: Option<HeapOp>,
}

impl SMode {
    pub fn closed() -> SMode {
        SMode { locals: Locals::Closed, old_ok: false, in_old: false, result: false, quant_ok: true, calls_ok: true, heap_post: None }
    }

    pub fn params() -> SMode {
        SMode { locals: Locals::Params, ..SMode::closed() }
    }

    /// Specifications inside an executable body (ghost statements, invariants, measures,
    /// ghost arguments): every initialized local, and `old`.
    pub fn body() -> SMode {
        SMode { locals: Locals::All, old_ok: true, ..SMode::closed() }
    }

    /// Specifications inside a lemma body: parameters and proof locals.
    pub fn proof() -> SMode {
        SMode { locals: Locals::All, ..SMode::closed() }
    }
}

fn sp(kind: SpecKind, ty: Ty, span: Span) -> Spec {
    Spec::new(kind, ty, span)
}

fn bx(s: Spec) -> Box<Spec> {
    Box::new(s)
}

fn spec_binop(op: BinaryOp) -> Option<SpecBinOp> {
    Some(match op {
        BinaryOp::Add => SpecBinOp::Add,
        BinaryOp::Sub => SpecBinOp::Sub,
        BinaryOp::Mul => SpecBinOp::Mul,
        BinaryOp::Div => SpecBinOp::Div,
        BinaryOp::Rem => SpecBinOp::Mod,
        BinaryOp::Eq => SpecBinOp::Eq,
        BinaryOp::Ne => SpecBinOp::Ne,
        BinaryOp::Lt => SpecBinOp::Lt,
        BinaryOp::Le => SpecBinOp::Le,
        BinaryOp::Gt => SpecBinOp::Gt,
        BinaryOp::Ge => SpecBinOp::Ge,
        BinaryOp::And => SpecBinOp::And,
        BinaryOp::Or => SpecBinOp::Or,
        BinaryOp::Implies => SpecBinOp::Implies,
        BinaryOp::Iff => SpecBinOp::Iff,
        _ => return None,
    })
}

fn machine_op(op: BinaryOp) -> Option<MachineOp> {
    Some(match op {
        BinaryOp::BitAnd => MachineOp::BitAnd,
        BinaryOp::BitOr => MachineOp::BitOr,
        BinaryOp::BitXor => MachineOp::BitXor,
        BinaryOp::Shl => MachineOp::Shl,
        BinaryOp::ShlWrap => MachineOp::ShlWrap,
        BinaryOp::Shr => MachineOp::Shr,
        BinaryOp::AddWrap => MachineOp::AddWrap,
        BinaryOp::SubWrap => MachineOp::SubWrap,
        BinaryOp::MulWrap => MachineOp::MulWrap,
        _ => return None,
    })
}

impl<'e, 'a> ItemCx<'e, 'a> {
    /// The result type for `result`, if this item has one.
    fn result_ty(&self) -> Option<Ty> {
        match &self.kind {
            Kind::Fn { ret, .. } => Some(ret.clone()),
            _ => None,
        }
    }

    fn self_ty(&self) -> Option<Ty> {
        match &self.kind {
            Kind::Pred { self_ty, .. } => Some(self_ty.clone()),
            _ => None,
        }
    }

    fn invariant_binder(&self, p: &ast::Path) -> Option<Ty> {
        match &self.kind {
            Kind::Pred { self_ty, binder: Some(b) } if p.prefix.is_none() && *b == p.name.name => Some(self_ty.clone()),
            _ => None,
        }
    }

    /// Elaborate at exactly type `ty` (with the coercions of ch. 02 §7).
    pub fn spec_at(&mut self, e: &ast::Expr, ty: &Ty, m: SMode) -> R<Spec> {
        // A closed example supplies a value for fresh storage. Type its
        // literals against the payload before wrapping the exact value.
        // Branches propagate the original expectation to their arms.
        let payload = match ty {
            Ty::Box(t) if self.env.v02() && matches!(self.kind, Kind::Example) => Some(t.as_ref()),
            _ => None,
        };
        let hint = if matches!(e.kind, ExprKind::If(_) | ExprKind::Match(_)) { ty } else { payload.unwrap_or(ty) };
        let s = self.spec(e, Some(hint), m)?;
        if payload == Some(&s.ty) && !self.env.contains_handle(&s.ty) {
            return Ok(sp(SpecKind::Coerce(bx(s)), ty.clone(), e.span));
        }
        self.spec_coerce(s, ty, e.span)
    }

    pub fn spec_bool(&mut self, e: &ast::Expr, m: SMode) -> R<Spec> {
        self.spec_at(e, &Ty::Bool, m)
    }

    /// Elaborate an integer-like expression and view it as `int`.
    pub fn spec_int(&mut self, e: &ast::Expr, m: SMode) -> R<Spec> {
        let s = self.spec(e, Some(&Ty::MathInt), m)?;
        self.lift(s, e.span)
    }

    /// `int` view of an integer-like specification value: `Lift` unless it already is `int`.
    pub fn lift(&mut self, s: Spec, span: Span) -> R<Spec> {
        if s.ty == Ty::MathInt {
            return Ok(s);
        }
        if self.env.is_int_like(&s.ty) {
            return Ok(sp(SpecKind::Lift(bx(s)), Ty::MathInt, span));
        }
        let t = self.env.ty_str(&s.ty);
        self.err(codes::BAD_OPERANDS, span, format!("expected an integer, found a value of type `{t}`"));
        Err(())
    }

    /// The sequence view of an array, slice or sequence.
    pub fn as_seq(&mut self, s: Spec, span: Span) -> R<Spec> {
        match &s.ty {
            Ty::Seq(_) => Ok(s),
            Ty::Array(t, _) | Ty::Slice(t) | Ty::Vec(t) => {
                let ty = Ty::Seq(t.clone());
                Ok(sp(SpecKind::View(bx(s)), ty, span))
            }
            _ => {
                let t = self.env.ty_str(&s.ty);
                self.err(codes::BAD_PROJECTION, span, format!("expected an array, slice or sequence, found `{t}`"));
                Err(())
            }
        }
    }

    /// Weaken a refined scalar (or `nat`) to its unrefined base by an explicit `Coerce`.
    pub fn weaken(&mut self, s: Spec, span: Span) -> Spec {
        let base = self.env.strip(&s.ty);
        if base == s.ty {
            s
        } else {
            sp(SpecKind::Coerce(bx(s)), base, span)
        }
    }

    /// Convert to exactly type `to`: identity, a scalar refinement change (`Coerce`), or the
    /// sequence view of an array or slice (`View`).
    pub fn spec_coerce(&mut self, s: Spec, to: &Ty, span: Span) -> R<Spec> {
        if s.ty == *to {
            return Ok(s);
        }
        let scalarish = |env: &mut crate::env::Env, t: &Ty| env.is_scalar(t) || matches!(t, Ty::MathInt | Ty::MathNat);
        if scalarish(self.env, &s.ty) && scalarish(self.env, to) && self.env.base(&s.ty) == self.env.base(to) {
            return Ok(sp(SpecKind::Coerce(bx(s)), to.clone(), span));
        }
        if let (Ty::Array(a, _) | Ty::Slice(a), Ty::Seq(b)) = (&s.ty, to) {
            if a == b {
                return Ok(sp(SpecKind::View(bx(s)), to.clone(), span));
            }
        }
        let (a, b) = (self.env.ty_str(&s.ty), self.env.ty_str(to));
        self.err(codes::TYPE_MISMATCH, span, format!("mismatched types: expected `{b}`, found `{a}`"));
        Err(())
    }

    // -----------------------------------------------------------------------------------------
    // The four Result observers of the 0.2 prelude are elaborated as ordinary Core
    // specifications. The opposite case of each partial projection must remain undefined
    // so an unguarded use has a well-definedness obligation (as in the prelude source).
    fn result_observer(&self, c: &ast::Call) -> bool {
        self.env.v02() && c.callee.prefix.is_none()
            && matches!(c.callee.name.name.as_str(), "is_ok" | "is_err" | "unwrap_spec" | "err_spec")
            && self.env.lookup_local_ns(self.cx.module, &c.callee.name.name).is_none()
    }

    fn vector_capacity(&self, c: &ast::Call) -> bool {
        c.callee.prefix.is_none() && c.callee.name.name == "capacity" && self.env.services_operations(self.cx.module)
    }

    fn spec_result_observer(&mut self, c: &ast::Call, m: SMode, span: Span) -> R<Spec> {
        if c.generics.is_some() || c.args.len() != 1 || c.args[0].borrow.is_some() {
            self.err(codes::BAD_ARGUMENTS, span, "a Result observer takes one value");
            return Err(());
        }
        let r = self.spec(&c.args[0].expr, None, m)?;
        let Some((ok, err)) = self.env.result_parts(&r.ty) else {
            self.err(codes::TYPE_MISMATCH, r.span, "expected a Result value");
            return Err(());
        };
        let name = c.callee.name.name.as_str();
        let variant = u32::from(matches!(name, "is_err" | "err_spec"));
        if matches!(name, "is_ok" | "is_err") {
            let tag = sp(SpecKind::Tag(bx(r)), Ty::MathInt, span);
            let index = sp(SpecKind::Int(variant.to_string()), Ty::MathInt, span);
            return Ok(sp(SpecKind::Binary(SpecBinOp::Eq, bx(tag), bx(index)), Ty::Bool, span));
        }
        let ty = if variant == 0 { ok } else { err };
        let b = self.binder("payload", ty.clone());
        let val = sp(SpecKind::Bound(b.id), ty.clone(), span);
        let empty = sp(SpecKind::SeqEmpty, Ty::Seq(Box::new(ty.clone())), span);
        let zero = sp(SpecKind::Int("0".into()), Ty::MathInt, span);
        let bad = sp(SpecKind::SeqIndex(bx(empty), bx(zero)), ty.clone(), span);
        let arms = vec![
            SpecArm { pattern: SpecPattern::Bind { variant, binders: vec![Some(b)] }, body: val },
            SpecArm { pattern: SpecPattern::Bind { variant: 1 - variant, binders: vec![None] }, body: bad },
        ];
        Ok(sp(SpecKind::Match(bx(r), arms), ty, span))
    }

    // Type synthesis (for literal inference)

    /// The type of a specification expression when it is fixed independently of the context;
    /// `None` for an untyped literal and other context-dependent expressions.
    pub fn spec_synth(&mut self, e: &ast::Expr) -> Option<Ty> {
        match &e.kind {
            ExprKind::ByteString(s) | ExprKind::Str(s) => Some(Ty::byte_array(s.bytes.len() as u32)),
            ExprKind::Int(l) => l.suffix.map(crate::types::suffix_ty),
            ExprKind::Bool(_) | ExprKind::Quant(_) | ExprKind::Chain { .. } => Some(Ty::Bool),
            ExprKind::Unit => Some(Ty::Unit),
            ExprKind::Paren(x) | ExprKind::Old(x) => self.spec_synth(x),
            ExprKind::IntBound { ty, .. } => Some(Ty::Int(int_ty(*ty))),
            ExprKind::Result => self.result_ty(),
            // [0.2] `self` in a method's contract is the receiver parameter (lane L2).
            ExprKind::SelfValue if self.self_ty().is_none() && self.lookup("self").is_some() => self.synth_path(&receiver(e.span)),
            ExprKind::SelfValue => self.self_ty(),
            ExprKind::Path(p) => self.synth_path(p),
            // [0.2] Lane L2 (spec02.rs).
            ExprKind::View(x) if self.env.v02() => self.synth_view(x),
            ExprKind::TupleField { base, index, .. } if self.env.v02() => self.synth_tuple_field(base, *index),
            ExprKind::MethodCall(c) if self.env.v02() && c.method.name == "view" => self.synth_view(&c.receiver),
            ExprKind::MethodCall(c) if self.env.v02() => self.synth_collection_method(c),
            ExprKind::Call(c) if self.is_collection_empty(c) => self.synth_empty(c),
            ExprKind::Call(c) if self.result_observer(c) => {
                match c.callee.name.name.as_str() {
                    "is_ok" | "is_err" => Some(Ty::Bool),
                    name => {
                        let arg = self.spec_synth(&c.args.first()?.expr)?;
                        let (ok, err) = self.env.result_parts(&arg)?;
                        Some(if name == "unwrap_spec" { ok } else { err })
                    }
                }
            }
            ExprKind::Call(c) if self.vector_capacity(c) => Some(Ty::MathInt),
            ExprKind::Call(c) if self.env.v02() && self.synth_ctor(c).is_some() => self.synth_ctor(c),
            ExprKind::Call(c) => {
                self.env.quiet += 1;
                let r = self.resolve_value(&c.callee);
                self.env.quiet -= 1;
                match r {
                    Ok(ValueDef::SpecFn(i)) if self.env.spec_template(i) => self.probe_spec(i, c),
                    Ok(ValueDef::SpecFn(i)) => self.env.force_spec_sig(i).ok().map(|s| s.ret),
                    Ok(ValueDef::Fn(i)) => self.env.force_fn_sig(i).ok().map(|s| s.ret),
                    _ => None,
                }
            }
            ExprKind::Cast { ty, .. } => {
                self.env.quiet += 1;
                let r = self.env.resolve_type(self.cx, ty).ok();
                self.env.quiet -= 1;
                r
            }
            ExprKind::Unary { op: UnaryOp::Not, operand, .. } => self.spec_synth(operand),
            ExprKind::Unary { op: UnaryOp::Neg, operand, .. } => match &operand.kind {
                ExprKind::Int(_) => self.spec_synth(operand),
                _ => Some(Ty::MathInt),
            },
            ExprKind::Binary { op, lhs, rhs, .. } => match op {
                BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Div | BinaryOp::Rem => Some(Ty::MathInt),
                BinaryOp::Shl | BinaryOp::Shr | BinaryOp::ShlWrap => self.spec_synth(lhs).map(|t| self.env.strip(&t)),
                BinaryOp::BitAnd | BinaryOp::BitOr | BinaryOp::BitXor | BinaryOp::AddWrap | BinaryOp::SubWrap | BinaryOp::MulWrap => {
                    self.spec_synth(lhs).or_else(|| self.spec_synth(rhs)).map(|t| self.env.strip(&t))
                }
                _ => Some(Ty::Bool),
            },
            ExprKind::Field { base, field } => {
                let t = self.spec_synth(base)?;
                let Ty::Struct(id) = self.env.strip(t.spec_field_base()) else { return None };
                self.env.struct_fields(id).into_iter().find(|f| f.name == field.name).map(|f| f.ty)
            }
            ExprKind::Index { base, .. } => match self.spec_synth(base)? {
                Ty::Array(t, _) | Ty::Slice(t) | Ty::Seq(t) => Some(*t),
                _ => None,
            },
            ExprKind::Len(_) => Some(Ty::MathInt),
            ExprKind::SeqUpdate { base, .. } => match self.spec_synth(base)? {
                t @ (Ty::Array(..) | Ty::Seq(_)) => Some(t),
                Ty::Slice(t) => Some(Ty::Seq(t)),
                _ => None,
            },
            ExprKind::SeqSubrange { base, .. } | ExprKind::SeqPush { base, .. } | ExprKind::SeqConcat { base, .. } => {
                match self.spec_synth(base)? {
                    Ty::Array(t, _) | Ty::Slice(t) | Ty::Seq(t) => Some(Ty::Seq(t)),
                    _ => None,
                }
            }
            ExprKind::StructLit(s) => {
                self.env.quiet += 1;
                let r = match self.env.resolve_item(self.cx, &s.path) {
                    Ok(Def::Type(idx)) => self.env.type_of_def(idx, s.path.span).ok(),
                    _ => None,
                };
                self.env.quiet -= 1;
                r
            }
            ExprKind::OptionSome(x) => self.spec_synth(x).map(|t| Ty::Option(Box::new(t))),
            ExprKind::Array(xs) => {
                let n = xs.len() as u32;
                xs.iter().find_map(|x| self.spec_synth(x)).map(|t| {
                    if self.env.is_scalar(&t) {
                        Ty::Array(Box::new(t), n)
                    } else {
                        Ty::Seq(Box::new(t))
                    }
                })
            }
            ExprKind::If(i) => {
                let t = i.then_block.tail.as_ref().and_then(|t| self.synth_in_block(&i.then_block, t));
                t.or_else(|| match &i.else_branch {
                    Some(ast::Else::Block(b)) => b.tail.as_ref().and_then(|t| self.synth_in_block(b, t)),
                    Some(ast::Else::If(x)) => {
                        let e = ast::Expr { kind: ExprKind::If((**x).clone()), span: x.span };
                        self.spec_synth(&e)
                    }
                    None => None,
                })
            }
            ExprKind::Match(m) => m.arms.iter().find_map(|a| match &a.pattern.kind {
                ast::PatternKind::OptionSome(ast::SomeBinding::Name(n)) => {
                    let mark = self.scope_mark();
                    self.bind(&n.name, Var::Synth(None));
                    let r = self.spec_synth(&a.body);
                    self.scope_reset(mark);
                    r
                }
                _ => self.spec_synth(&a.body),
            }),
            ExprKind::Block(b) => b.tail.as_ref().and_then(|t| self.synth_in_block(b, t)),
            _ => None,
        }
    }

    fn synth_in_block(&mut self, b: &ast::Block, tail: &ast::Expr) -> Option<Ty> {
        let mark = self.scope_mark();
        for s in &b.stmts {
            if let ast::StmtKind::Let(l) = &s.kind {
                let t = match &l.ty {
                    Some(t) => {
                        self.env.quiet += 1;
                        let r = self.env.resolve_type(self.cx, t).ok();
                        self.env.quiet -= 1;
                        r
                    }
                    None => self.spec_synth(&l.init),
                };
                self.bind(&l.name.name, Var::Synth(t));
            }
        }
        let r = self.spec_synth(tail);
        self.scope_reset(mark);
        r
    }

    fn synth_path(&mut self, p: &ast::Path) -> Option<Ty> {
        if p.prefix.is_none() {
            if let Some(v) = self.lookup(&p.name.name) {
                return match v.clone() {
                    Var::Local(l) => Some(self.local_ty(l)),
                    Var::Bound(_, t) => Some(t),
                    Var::Synth(t) => t,
                    Var::Poisoned => None,
                    Var::Alias(k) => Some(self.aliases[k].ty.clone()),
                };
            }
        }
        if let Some(ty) = self.invariant_binder(p) {
            return Some(ty);
        }
        if self.env.length_argument(self.cx, p).is_some() {
            return Some(Ty::Int(IntTy::Usize));
        }
        self.env.quiet += 1;
        let r = self.resolve_value(p);
        self.env.quiet -= 1;
        match r {
            Ok(ValueDef::Const(i)) => {
                let t = self.env.force_const(i, p.span).ok()?.0;
                Some(self.env.erase_leaves(&t))
            }
            Ok(ValueDef::Variant(id, _)) => Some(Ty::Enum(id)),
            _ => None,
        }
    }

    // -----------------------------------------------------------------------------------------
    // Elaboration

    /// Elaborate a specification expression; `hint` types untyped literals and empty
    /// constructors. The result has the expression's own type (callers coerce).
    pub fn spec(&mut self, e: &ast::Expr, hint: Option<&Ty>, m: SMode) -> R<Spec> {
        let span = e.span;
        match &e.kind {
            ExprKind::Int(l) => self.spec_int_lit(l, false, hint, span),
            ExprKind::Bool(b) => Ok(sp(SpecKind::Bool(*b), Ty::Bool, span)),
            ExprKind::Unit => Ok(sp(SpecKind::Unit, Ty::Unit, span)),
            ExprKind::ByteString(s) | ExprKind::Str(s) => {
                let bytes = s.bytes.iter().map(|b| sp(SpecKind::Int(b.to_string()), Ty::Int(IntTy::U8), span)).collect();
                Ok(sp(SpecKind::Array(bytes), Ty::byte_array(s.bytes.len() as u32), span))
            }
            ExprKind::Paren(x) => self.spec(x, hint, m),
            ExprKind::IntBound { ty, bound } => {
                let t = int_ty(*ty);
                let k = match bound {
                    IntBound::Min => SpecKind::IntMin(t),
                    IntBound::Max => SpecKind::IntMax(t),
                };
                Ok(sp(k, Ty::Int(t), span))
            }
            ExprKind::Path(p) => self.spec_path(p, hint, m),
            ExprKind::MethodCall(c) if self.env.v02() && c.method.name == "view" && c.args.is_empty() && c.generics.is_none() => {
                self.spec_view(&c.receiver, span, m)
            }
            ExprKind::MethodCall(c) if self.env.v02() => self.collection_method(c, hint, span, m),
            ExprKind::Call(c) if self.is_collection_empty(c) => self.collection_empty(c, hint, span),
            ExprKind::Call(c) if self.result_observer(c) => self.spec_result_observer(c, m, span),
            ExprKind::Call(c) if self.vector_capacity(c) => {
                if c.args.len() != 1 || c.args[0].borrow.is_some() || c.generics.is_some() {
                    self.err(codes::BAD_ARGUMENTS, span, "capacity takes one vector value");
                    return Err(());
                }
                let v = self.spec(&c.args[0].expr, None, m)?;
                if !matches!(v.ty, Ty::Vec(_)) {
                    self.err(codes::BAD_OPERANDS, span, "capacity requires a vector");
                    return Err(());
                }
                Ok(sp(SpecKind::Capacity(bx(v)), Ty::MathInt, span))
            }
            ExprKind::Call(c) if self.env.v02() && c.generics.is_none() => self.spec_ctor(c, hint, span, m).unwrap_or_else(|| self.spec_call(c, hint, span, m)),
            ExprKind::Call(c) => self.spec_call(c, hint, span, m),
            ExprKind::Unreachable => {
                self.err(codes::SPEC_IN_EXEC, span, "`unreachable` is executable code and cannot occur in a specification");
                Err(())
            }
            ExprKind::Old(x) => {
                if !m.old_ok {
                    self.err(codes::BAD_OLD, span, "`old` is allowed only in `ensures` clauses and in specifications inside a function body");
                    return Err(());
                }
                let inner = SMode { in_old: true, ..m };
                let s = self.spec(x, hint, inner)?;
                let t = s.ty.clone();
                Ok(sp(SpecKind::Old(bx(s)), t, span))
            }
            ExprKind::Result => {
                if !m.result {
                    self.err(codes::BAD_RESULT, span, "`result` is allowed only in `ensures` clauses of a function");
                    return Err(());
                }
                match self.result_ty() {
                    // A generic heap operation may be instantiated at unit.
                    // There is no result local then, only the unique unit value.
                    Some(Ty::Unit) if matches!(m.heap_post, Some(HeapOp::MemReplace | HeapOp::VecRemove)) => Ok(sp(SpecKind::Unit, Ty::Unit, span)),
                    Some(Ty::Unit) | None => {
                        self.err(codes::BAD_RESULT, span, "`result` is an error where the function returns `()`");
                        Err(())
                    }
                    Some(t) => Ok(sp(SpecKind::Result, t, span)),
                }
            }
            // [0.2] `self` in a method's contract is the receiver parameter (lane L2).
            ExprKind::SelfValue if self.self_ty().is_none() && self.lookup("self").is_some() => self.spec_path(&receiver(span), hint, m),
            ExprKind::SelfValue => match self.self_ty() {
                Some(t) => Ok(sp(SpecKind::SelfValue, t, span)),
                None => {
                    self.err(codes::BAD_REFINEMENT, span, "`self` occurs only in a refinement predicate");
                    Err(())
                }
            },
            ExprKind::SeqEmpty => match hint {
                Some(t @ Ty::Seq(_)) => Ok(sp(SpecKind::SeqEmpty, t.clone(), span)),
                _ => {
                    self.err(codes::CANNOT_INFER, span, "cannot infer the element type of `Seq::empty()`");
                    Err(())
                }
            },
            ExprKind::Field { base, field } => {
                let b = self.spec(base, None, m)?;
                let Ty::Struct(id) = self.env.strip(b.ty.spec_field_base()) else {
                    let t = self.env.ty_str(&b.ty);
                    self.err(codes::BAD_PROJECTION, field.span, format!("no field `{}` on a value of type `{t}`", field.name));
                    return Err(());
                };
                let (k, fty) = self.field_index(id, field)?;
                Ok(sp(SpecKind::Field(bx(b), k), fty, span))
            }
            ExprKind::Index { base, index } => {
                let b = self.spec(base, None, m)?;
                let s = self.as_seq(b, base.span)?;
                let Ty::Seq(et) = s.ty.clone() else { return Err(()) };
                let i = self.spec_int(index, m)?;
                Ok(sp(SpecKind::SeqIndex(bx(s), bx(i)), *et, span))
            }
            ExprKind::Len(base) => {
                let b = self.spec(base, None, m)?;
                if matches!(b.ty, Ty::MathSet(_)) {
                    return Ok(sp(SpecKind::SetLen(bx(b)), Ty::MathInt, span));
                }
                let s = self.as_seq(b, base.span)?;
                Ok(sp(SpecKind::SeqLen(bx(s)), Ty::MathInt, span))
            }
            ExprKind::SeqUpdate { base, index, value } => {
                let b = self.spec(base, hint, m)?;
                let s = if matches!(b.ty, Ty::Array(..)) { b } else { self.as_seq(b, base.span)? };
                let (Ty::Seq(et) | Ty::Array(et, _)) = s.ty.clone() else { return Err(()) };
                let i = self.spec_int(index, m)?;
                let v = self.spec_at(value, &et, m)?;
                let t = s.ty.clone();
                Ok(sp(SpecKind::SeqUpdate(bx(s), bx(i), bx(v)), t, span))
            }
            ExprKind::SeqSubrange { base, lo, hi } => {
                let s = self.spec_seq_base(base, hint, m)?;
                let a = self.spec_int(lo, m)?;
                let b = self.spec_int(hi, m)?;
                let t = s.ty.clone();
                Ok(sp(SpecKind::SeqSubrange(bx(s), bx(a), bx(b)), t, span))
            }
            ExprKind::SeqPush { base, value } => {
                let s = self.spec_seq_base(base, hint, m)?;
                let Ty::Seq(et) = s.ty.clone() else { return Err(()) };
                let v = self.spec_at(value, &et, m)?;
                let t = s.ty.clone();
                Ok(sp(SpecKind::SeqPush(bx(s), bx(v)), t, span))
            }
            ExprKind::SeqConcat { base, other } => {
                let s = self.spec_seq_base(base, hint, m)?;
                let t = s.ty.clone();
                let o = self.spec_at(other, &t, m)?;
                Ok(sp(SpecKind::SeqConcat(bx(s), bx(o)), t, span))
            }
            ExprKind::Unary { op: UnaryOp::Neg, operand, .. } => {
                if let ExprKind::Int(l) = &operand.kind {
                    return self.spec_int_lit(l, true, hint, span);
                }
                let x = self.spec_int(operand, m)?;
                Ok(sp(SpecKind::Neg(bx(x)), Ty::MathInt, span))
            }
            ExprKind::Unary { op: UnaryOp::Not, operand, .. } => {
                let t = self.spec_synth(operand).or_else(|| hint.cloned());
                let base = t.as_ref().map(|t| self.env.strip(t));
                match base {
                    Some(Ty::Int(it)) => {
                        let x = self.spec_at(operand, &Ty::Int(it), m)?;
                        Ok(sp(SpecKind::Machine(MachineOp::BitNot, it, vec![x]), Ty::Int(it), span))
                    }
                    Some(Ty::BigInt) => {
                        let x = self.spec_at(operand, &Ty::BigInt, m)?;
                        Ok(sp(SpecKind::BigBits(MachineOp::BitNot, vec![x]), Ty::BigInt, span))
                    }
                    _ => {
                        let x = self.spec_bool(operand, m)?;
                        Ok(sp(SpecKind::Not(bx(x)), Ty::Bool, span))
                    }
                }
            }
            ExprKind::Binary { op, lhs, rhs, .. } => self.spec_binary(*op, lhs, rhs, hint, span, m),
            ExprKind::Chain { first, rest } => self.spec_chain(first, rest, span, m),
            ExprKind::Cast { expr, kind, ty, .. } => {
                let to = self.env.resolve_type(self.cx, ty)?;
                if *kind == CastKind::AsWrap && !matches!(to, Ty::Int(_)) {
                    self.err(codes::SPEC_MACHINE_CAST, span, "`as%` requires a machine integer target");
                    return Err(());
                }
                if to != Ty::MathInt && !matches!(to, Ty::Int(_)) {
                    let t = self.env.ty_str(&to);
                    self.err(codes::BAD_CAST, ty.span, format!("expected an integer cast target, found `{t}`"));
                    return Err(());
                }
                let x = self.spec(expr, Some(&Ty::MathInt), m)?;
                if !self.env.is_int_like(&x.ty) {
                    let t = self.env.ty_str(&x.ty);
                    self.err(codes::BAD_CAST, expr.span, format!("expected an integer cast operand, found `{t}`"));
                    return Err(());
                }
                let value = self.lift(x, span)?;
                if let Ty::Int(t) = to {
                    let op = if *kind == CastKind::AsWrap { MachineOp::CastWrap } else { MachineOp::Cast };
                    Ok(sp(SpecKind::Machine(op, t, vec![value]), Ty::Int(t), span))
                } else {
                    Ok(value)
                }
            }
            ExprKind::Array(xs) => self.spec_array(xs, hint, span, m),
            ExprKind::Repeat { elem, len } => {
                let et = match hint {
                    Some(Ty::Array(t, _)) => Some((**t).clone()),
                    _ => self.spec_synth(elem),
                };
                let x = match &et {
                    Some(t) => self.spec_at(elem, t, m)?,
                    None => self.spec(elem, None, m)?,
                };
                let n = self.env.eval_array_len(self.cx, len)?;
                let t = x.ty.clone();
                if !self.env.v02() && !self.env.is_scalar(&t) {
                    let ts = self.env.ty_str(&t);
                    self.err(codes::BAD_TYPE_POSITION, elem.span, format!("array elements must be scalars, not `{ts}`"));
                    return Err(());
                }
                if self.env.v02() && !self.env.check_formation(&t, Pos::Exec, elem.span) {
                    return Err(());
                }
                Ok(sp(SpecKind::Repeat(bx(x), n), Ty::Array(Box::new(t), n), span))
            }
            ExprKind::StructLit(s) => self.spec_struct(s, span, m),
            ExprKind::OptionSome(x) => {
                let pt = match hint {
                    Some(Ty::Option(t)) => Some((**t).clone()),
                    _ => self.spec_synth(x),
                };
                let v = match &pt {
                    Some(t) => self.spec_at(x, t, m)?,
                    None => self.spec(x, None, m)?,
                };
                if !self.env.is_option_payload(&v.ty) && !(self.env.v02() && v.ty.is_spec_only()) {
                    let ts = self.env.ty_str(&v.ty);
                    self.err(codes::BAD_TYPE_POSITION, x.span, format!("the payload of `Option` must be an executable Copy type, not `{ts}`"));
                    return Err(());
                }
                let t = Ty::Option(Box::new(v.ty.clone()));
                Ok(sp(SpecKind::Some(bx(v)), t, span))
            }
            ExprKind::OptionNone => match hint {
                Some(t @ Ty::Option(_)) => Ok(sp(SpecKind::None, t.clone(), span)),
                _ => {
                    self.err(codes::CANNOT_INFER, span, "cannot infer the type of `None`");
                    Err(())
                }
            },
            ExprKind::If(i) => self.spec_if(i, hint, m),
            ExprKind::Match(mm) if self.env.v02() => self.spec_match_02(mm, hint, span, m),
            ExprKind::Match(mm) => self.spec_match(mm, hint, span, m),
            ExprKind::Block(b) => self.spec_block(b, hint, m),
            ExprKind::Quant(q) => {
                if !m.quant_ok {
                    self.err(codes::BAD_REFINEMENT, span, "a quantifier is not allowed here (refinement predicates and the `requires` of a recursive spec function are quantifier-free in 0.1)");
                    return Err(());
                }
                if matches!(self.kind, Kind::Pred { .. }) && q.binders.iter().any(|b| matches!(b.kind, ast::BinderKind::Typed(_))) {
                    self.err(codes::BAD_REFINEMENT, span, "each quantifier binder in a refinement must have a range in 0.2");
                    return Err(());
                }
                let mark = self.scope_mark();
                let binders = self.spec_binders(&q.binders, m);
                let binders = match binders {
                    Ok(b) => b,
                    Err(()) => {
                        self.scope_reset(mark);
                        return Err(());
                    }
                };
                let body = self.spec_bool(&q.body, m);
                self.scope_reset(mark);
                let body = body?;
                let k = match q.kind {
                    ast::QuantKind::Forall => SpecKind::Forall(binders, bx(body)),
                    ast::QuantKind::Exists => SpecKind::Exists(binders, bx(body)),
                };
                Ok(sp(k, Ty::Bool, span))
            }
            // [0.2] Lane L2 (spec02.rs).
            ExprKind::Tuple(xs) if self.env.v02() => self.spec_tuple(xs, hint, span, m),
            ExprKind::TupleField { base, index, index_span } if self.env.v02() => self.spec_tuple_field(base, *index, *index_span, m),
            ExprKind::View(x) if self.env.v02() => self.spec_view(x, span, m),
            ExprKind::Tuple(_)
            | ExprKind::TupleField { .. }
            | ExprKind::MethodCall(_)
            | ExprKind::Try(_)
            | ExprKind::Closure(_)
            | ExprKind::Deref(_)
            | ExprKind::View(_)
            | ExprKind::Subslice { .. } => {
                let (code, msg) = crate::node_beyond_0_1(crate::Beyond::Expr(&e.kind));
                self.err(code, span, msg);
                Err(())
            }
        }
    }

    /// Elaborate quantifier binders, binding each in scope (the caller resets the scope).
    /// Earlier binders are in scope in later endpoints; a binder is not in scope in its own.
    pub fn spec_binders(&mut self, bs: &[ast::Binder], m: SMode) -> R<Vec<Binder>> {
        let mut out = Vec::new();
        for b in bs {
            match &b.kind {
                ast::BinderKind::Typed(t) => {
                    let ty = self.env.resolve_type(self.cx, t)?;
                    if !self.env.check_formation(&ty, Pos::Spec, t.span) {
                        return Err(());
                    }
                    let bd = self.binder(&b.name.name, ty.clone());
                    self.bind(&b.name.name, Var::Bound(bd.id, ty));
                    out.push(bd);
                }
                ast::BinderKind::Range { lo, hi } => {
                    let l = self.spec_int(lo, m)?;
                    let h = self.spec_int(hi, m)?;
                    let mut bd = self.binder(&b.name.name, Ty::MathInt);
                    bd.range = Some(Box::new((l, h)));
                    self.bind(&b.name.name, Var::Bound(bd.id, Ty::MathInt));
                    out.push(bd);
                }
            }
        }
        Ok(out)
    }

    fn spec_seq_base(&mut self, base: &ast::Expr, hint: Option<&Ty>, m: SMode) -> R<Spec> {
        let b = self.spec(base, hint, m)?;
        self.as_seq(b, base.span)
    }

    fn spec_int_lit(&mut self, l: &ast::IntLit, negative: bool, hint: Option<&Ty>, span: Span) -> R<Spec> {
        let (ty, value) = self.env.integer_literal(l, negative, hint, span, true)?;
        Ok(sp(SpecKind::Int(value.to_string()), ty, span))
    }

    fn field_index(&mut self, id: TypeId, field: &ast::Ident) -> R<(u32, Ty)> {
        let fields = self.env.struct_fields(id);
        let Some(k) = fields.iter().position(|f| f.name == field.name) else {
            let n = self.env.type_name(id);
            self.err(codes::UNKNOWN_MEMBER, field.span, format!("struct `{n}` has no field `{}`", field.name));
            return Err(());
        };
        if self.env.struct_module(id) != self.cx.module && !fields[k].public {
            let n = self.env.type_name(id);
            self.err(codes::PRIVATE_FIELD, field.span, format!("field `{}` of `{n}` is private to its module", field.name));
            return Err(());
        }
        Ok((k as u32, fields[k].ty.clone()))
    }

    fn spec_path(&mut self, p: &ast::Path, hint: Option<&Ty>, m: SMode) -> R<Spec> {
        if self.env.is_alloc_error(self.cx, p) && self.lookup("AllocError").is_none() {
            let id = self.env.synth_id(crate::env::SynthType::AllocError);
            return Ok(sp(SpecKind::Struct(id, Vec::new()), Ty::Struct(id), p.span));
        }
        let span = p.span;
        if p.prefix.is_none() {
            if let Some(v) = self.lookup(&p.name.name).cloned() {
                return match v {
                    Var::Bound(id, t) => Ok(sp(SpecKind::Bound(id), t, span)),
                    Var::Poisoned | Var::Synth(_) => Err(()),
                    // [0.2] (lane L2) An in-place binding has no specification term yet.
                    Var::Alias(_) => {
                        self.err(
                            codes::WRONG_KIND,
                            span,
                            format!("not yet supported by this 0.2 front end: the in-place binding `{}` in a specification (mention the scrutinee instead)", p.name.name),
                        );
                        Err(())
                    }
                    Var::Local(l) => {
                        if m.in_old && l.index() >= self.nparams {
                            self.err(codes::BAD_OLD, span, format!("inside `old` only parameters may occur, and `{}` is not one", p.name.name));
                            return Err(());
                        }
                        match m.locals {
                            Locals::Closed => {
                                self.err(codes::NOT_CLOSED, span, format!("`{}` cannot be mentioned here: the expression must be closed", p.name.name));
                                Err(())
                            }
                            Locals::Params if l.index() >= self.nparams => {
                                self.err(codes::BAD_OLD, span, format!("only parameters may be mentioned here, and `{}` is not one", p.name.name));
                                Err(())
                            }
                            _ => {
                                let t = self.local_ty(l);
                                // A ghost argument or a specification in a body reads the
                                // local's value: a read for the loan rules.
                                if !m.in_old && matches!(self.kind, Kind::Fn { .. }) && !self.locals[l.index()].ghost {
                                    self.log.push(crate::body::Access { root: l, kind: crate::body::Acc::Read, span });
                                }
                                Ok(sp(SpecKind::Local(l), t, span))
                            }
                        }
                    }
                };
            }
        }
        if let Some(ty) = self.invariant_binder(p) {
            return Ok(sp(SpecKind::SelfValue, ty, span));
        }
        if let Some(n) = self.env.length_argument(self.cx, p) {
            return Ok(sp(SpecKind::Int(n.to_string()), Ty::Int(IntTy::Usize), span));
        }
        match self.resolve_value(p)? {
            ValueDef::Const(i) => {
                let (ty, v) = self.env.force_const(i, span)?;
                Ok(self.const_spec(&v, &ty, hint, span))
            }
            ValueDef::Variant(id, i) => Ok(sp(SpecKind::Variant(id, i, Vec::new()), Ty::Enum(id), span)),
            other => {
                let what = match other {
                    ValueDef::Fn(_) | ValueDef::Intrinsic(_) | ValueDef::SpecFn(_) => "a function",
                    ValueDef::Lemma(_) => "a lemma",
                    _ => "a type",
                };
                self.err(codes::WRONG_KIND, span, format!("`{}` is {what}, not a value", p.name.name));
                Err(())
            }
        }
    }

    /// A use of a constant in a specification: its literal tree at the hinted type when that
    /// has the same erased shape, else at the erased natural type (ch. 03 §2).
    pub fn const_spec(&mut self, v: &CValue, declared: &Ty, hint: Option<&Ty>, span: Span) -> Spec {
        let natural = self.env.erase_leaves(declared);
        let target = match hint {
            Some(t) if !self.env.is_scalar(t) && self.env.erase_leaves(t) == natural => t.clone(),
            _ => natural,
        };
        self.env.literal_tree(v, &target, span)
    }

    fn spec_call(&mut self, c: &ast::Call, hint: Option<&Ty>, span: Span, m: SMode) -> R<Spec> {
        let def = self.resolve_value(&c.callee)?;
        let idx = match def {
            ValueDef::SpecFn(i) => i,
            ValueDef::Fn(_) | ValueDef::Intrinsic(_) => {
                self.err(codes::EXEC_IN_SPEC, c.callee.span, format!("`{}` is an executable function and cannot be called from specification or proof code", c.callee.name.name));
                return Err(());
            }
            ValueDef::Lemma(_) => {
                self.err(codes::LEMMA_OUTSIDE_PROOF, c.callee.span, format!("`{}` is a lemma: call it as a proof step, not in an expression", c.callee.name.name));
                return Err(());
            }
            _ => {
                self.err(codes::WRONG_KIND, c.callee.span, format!("`{}` is not a function", c.callee.name.name));
                return Err(());
            }
        };
        if !m.calls_ok {
            self.err(codes::BAD_REFINEMENT, span, "a refinement predicate cannot call a spec function in 0.1");
            return Err(());
        }
        let idx = if self.env.spec_template(idx) {
            self.instance_for_spec(idx, c, hint)?
        } else if let Some(args) = &c.generics {
            self.err(codes::WRONG_TYPE_ARGUMENT_COUNT, args.span, "this spec function takes no generic arguments");
            return Err(());
        } else {
            idx
        };
        let sig = self.env.force_spec_sig(idx)?;
        if sig.params.len() != c.args.len() {
            self.err(
                codes::BAD_ARGUMENTS,
                span,
                format!("`{}` takes {} arguments, {} given", c.callee.name.name, sig.params.len(), c.args.len()),
            );
            return Err(());
        }
        let mut args = Vec::new();
        let mut ok = true;
        for (a, (_, _, pt)) in c.args.iter().zip(&sig.params) {
            if a.borrow.is_some() {
                self.err(codes::BAD_ARGUMENTS, a.span, "a borrow is not a specification expression");
                ok = false;
                continue;
            }
            match self.spec_at(&a.expr, pt, m) {
                Ok(s) => args.push(s),
                Err(()) => ok = false,
            }
        }
        if !ok {
            return Err(());
        }
        Ok(sp(SpecKind::Call(self.env.spec_id(idx), args), sig.ret, span))
    }

    /// Compare two elaborated operands (`op` a comparison), with the lifting rules of
    /// ch. 02 §2.1.
    fn spec_compare(&mut self, op: BinaryOp, a: Spec, b: Spec, span: Span, m: SMode) -> R<Spec> {
        let sop = spec_binop(op).ok_or(())?;
        let ordered = !matches!(op, BinaryOp::Eq | BinaryOp::Ne);
        let (ia, ib) = (self.env.is_int_like(&a.ty), self.env.is_int_like(&b.ty));
        if ordered {
            if !(ia && ib) {
                let (x, y) = (self.env.ty_str(&a.ty), self.env.ty_str(&b.ty));
                self.err(codes::BAD_OPERANDS, span, format!("ordered comparison needs integer operands, found `{x}` and `{y}`"));
                return Err(());
            }
            let a = self.lift(a, span)?;
            let b = self.lift(b, span)?;
            return Ok(sp(SpecKind::Binary(sop, bx(a), bx(b)), Ty::Bool, span));
        }
        // Only embedded heap operations preserve an opaque token. No
        // comparison here reads a cell's mutable contents.
        if self.env.v02() && m.heap_post.is_none() && self.env.contains_handle(&a.ty) {
            self.err(codes::BAD_OPERANDS, span, "cannot compare values containing Mutex, Atomic or Task in a specification");
            return Err(());
        }
        let seqish = |t: &Ty| matches!(t, Ty::Array(..) | Ty::Slice(_) | Ty::Seq(_));
        if seqish(&a.ty) && seqish(&b.ty) {
            // `==` on arrays and slices denotes sequence equality (ch. 02 §2.1).
            let a = self.as_seq(a, span)?;
            let b = self.as_seq(b, span)?;
            if a.ty != b.ty {
                let (x, y) = (self.env.ty_str(&a.ty), self.env.ty_str(&b.ty));
                self.err(codes::BAD_OPERANDS, span, format!("cannot compare `{x}` with `{y}` (element types must be identical)"));
                return Err(());
            }
            return Ok(sp(SpecKind::Binary(sop, bx(a), bx(b)), Ty::Bool, span));
        }
        if a.ty == b.ty {
            return Ok(sp(SpecKind::Binary(sop, bx(a), bx(b)), Ty::Bool, span));
        }
        if ia && ib {
            // Mixed integer-like equality: lift exactly the operands that are not `int`.
            let a = self.lift(a, span)?;
            let b = self.lift(b, span)?;
            return Ok(sp(SpecKind::Binary(sop, bx(a), bx(b)), Ty::Bool, span));
        }
        if self.env.is_scalar(&a.ty) && self.env.is_scalar(&b.ty) && self.env.strip(&a.ty) == self.env.strip(&b.ty) {
            let a = self.weaken(a, span);
            let b = self.weaken(b, span);
            return Ok(sp(SpecKind::Binary(sop, bx(a), bx(b)), Ty::Bool, span));
        }
        let (x, y) = (self.env.ty_str(&a.ty), self.env.ty_str(&b.ty));
        self.err(codes::BAD_OPERANDS, span, format!("cannot compare `{x}` with `{y}`"));
        Err(())
    }

    /// Hints for the two operands of a comparison: an untyped side takes the other side's
    /// type for `==`/`!=`, and `int` for ordered comparisons.
    fn compare_hints(&mut self, op: BinaryOp, lhs: &ast::Expr, rhs: &ast::Expr) -> (Option<Ty>, Option<Ty>) {
        if !matches!(op, BinaryOp::Eq | BinaryOp::Ne) {
            return (Some(Ty::MathInt), Some(Ty::MathInt));
        }
        let (a, b) = (self.spec_synth(lhs), self.spec_synth(rhs));
        (a.clone().or(b.clone()), b.or(a))
    }

    fn spec_binary(&mut self, op: BinaryOp, lhs: &ast::Expr, rhs: &ast::Expr, hint: Option<&Ty>, span: Span, m: SMode) -> R<Spec> {
        match op {
            BinaryOp::And | BinaryOp::Or | BinaryOp::Implies | BinaryOp::Iff => {
                let a = self.spec_bool(lhs, m);
                let b = self.spec_bool(rhs, m);
                let (a, b) = (a?, b?);
                let sop = spec_binop(op).ok_or(())?;
                Ok(sp(SpecKind::Binary(sop, bx(a), bx(b)), Ty::Bool, span))
            }
            BinaryOp::Eq | BinaryOp::Ne | BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge => {
                let (ha, hb) = self.compare_hints(op, lhs, rhs);
                let a = self.spec(lhs, ha.as_ref(), m);
                let b = self.spec(rhs, hb.as_ref(), m);
                let (a, b) = (a?, b?);
                // A1 §11.1 erases exactly the outer owner. Keep the operand types
                // in Core, so this cannot serve as any executable conversion or
                // erase an element refinement. An opaque cell stays opaque.
                if matches!(m.heap_post, Some(HeapOp::BoxTryNew | HeapOp::SharedTryNew)) && op == BinaryOp::Eq
                    && matches!(a.kind, SpecKind::Bound(_))
                    && matches!(b.kind, SpecKind::Local(LocalId(0)))
                    && matches!(&a.ty, Ty::Box(t) | Ty::Shared(t) if **t == b.ty)
                {
                    return Ok(sp(SpecKind::Binary(SpecBinOp::Eq, bx(a), bx(b)), Ty::Bool, span));
                }
                self.spec_compare(op, a, b, span, m)
            }
            BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Div | BinaryOp::Rem => {
                let a = self.spec_int(lhs, m);
                let b = self.spec_int(rhs, m);
                let (a, b) = (a?, b?);
                let sop = spec_binop(op).ok_or(())?;
                Ok(sp(SpecKind::Binary(sop, bx(a), bx(b)), Ty::MathInt, span))
            }
            BinaryOp::Shl | BinaryOp::Shr | BinaryOp::ShlWrap => {
                let hint_int = hint.map(|h| self.env.strip(h)).filter(|t| arithmetic_operand(t, op));
                let t = self.spec_synth(lhs).map(|t| self.env.strip(&t)).or(hint_int);
                if let Some(big) = t.clone().filter(|t| t.is_big() && arithmetic_operand(t, op)) {
                    let a = self.spec_at(lhs, &big, m);
                    let b = self.spec_at(rhs, &Ty::Int(IntTy::U32), m);
                    let (a, b) = (a?, b?);
                    let mop = machine_op(op).ok_or(())?;
                    return Ok(sp(SpecKind::BigBits(mop, vec![a, b]), big, span));
                }
                let Some(Ty::Int(it)) = t else {
                    let note = t.map_or(" (its type cannot be inferred here)", |t| operator_note(&t, op));
                    self.err(codes::BAD_OPERANDS, lhs.span, format!("`{}` needs an executable integer left operand{note}", op.as_str()));
                    return Err(());
                };
                let a = self.spec_at(lhs, &Ty::Int(it), m);
                let b = self.spec_at(rhs, &Ty::Int(IntTy::U32), m);
                let (a, b) = (a?, b?);
                let mop = machine_op(op).ok_or(())?;
                Ok(sp(SpecKind::Machine(mop, it, vec![a, b]), Ty::Int(it), span))
            }
            _ => {
                let hint_int = hint.map(|h| self.env.strip(h)).filter(|t| arithmetic_operand(t, op));
                let t = self
                    .spec_synth(lhs)
                    .or_else(|| self.spec_synth(rhs))
                    .map(|t| self.env.strip(&t))
                    .or(hint_int);
                if let Some(big) = t.clone().filter(|t| t.is_big() && arithmetic_operand(t, op)) {
                    let a = self.spec_at(lhs, &big, m);
                    let b = self.spec_at(rhs, &big, m);
                    let (a, b) = (a?, b?);
                    let mop = machine_op(op).ok_or(())?;
                    return Ok(sp(SpecKind::BigBits(mop, vec![a, b]), big, span));
                }
                let Some(Ty::Int(it)) = t else {
                    let note = t.map_or("", |t| operator_note(&t, op));
                    self.err(codes::BAD_OPERANDS, span, format!("`{}` needs executable integer operands of one type{note}", op.as_str()));
                    return Err(());
                };
                let a = self.spec_at(lhs, &Ty::Int(it), m);
                let b = self.spec_at(rhs, &Ty::Int(it), m);
                let (a, b) = (a?, b?);
                let mop = machine_op(op).ok_or(())?;
                Ok(sp(SpecKind::Machine(mop, it, vec![a, b]), Ty::Int(it), span))
            }
        }
    }

    /// `e₀ op₁ e₁ … opₙ eₙ`: strict `Let` bindings of all operands in textual order (binders
    /// named `chain`, each `Let` with its operand's span), then the right-nested conjunction
    /// of the adjacent comparisons of the bindings.
    fn spec_chain(&mut self, first: &ast::Expr, rest: &[ast::ChainLink], span: Span, m: SMode) -> R<Spec> {
        let mut operands: Vec<&ast::Expr> = vec![first];
        operands.extend(rest.iter().map(|l| &l.operand));
        let ordered = rest.iter().any(|l| !matches!(l.op, BinaryOp::Eq | BinaryOp::Ne));
        let common = if ordered { Some(Ty::MathInt) } else { operands.iter().find_map(|o| self.spec_synth(o)) };
        let mut values = Vec::new();
        let mut ok = true;
        for o in &operands {
            match self.spec(o, common.as_ref(), m) {
                Ok(s) => values.push(s),
                Err(()) => ok = false,
            }
        }
        if !ok {
            return Err(());
        }
        let binders: Vec<Binder> = values.iter().map(|v| v.ty.clone()).collect::<Vec<_>>().into_iter().map(|t| self.binder("chain", t)).collect();
        let mut comparisons = Vec::new();
        for (k, link) in rest.iter().enumerate() {
            let a = sp(SpecKind::Bound(binders[k].id), binders[k].ty.clone(), operands[k].span);
            let b = sp(SpecKind::Bound(binders[k + 1].id), binders[k + 1].ty.clone(), operands[k + 1].span);
            let cspan = operands[k].span.to(operands[k + 1].span);
            comparisons.push(self.spec_compare(link.op, a, b, cspan, m)?);
        }
        let mut body = comparisons.pop().ok_or(())?;
        while let Some(c) = comparisons.pop() {
            body = sp(SpecKind::Binary(SpecBinOp::And, bx(c), bx(body)), Ty::Bool, span);
        }
        // Each synthetic `Let` carries its operand's span (ch. 03 §5).
        for (b, v) in binders.into_iter().zip(values).rev() {
            let vspan = v.span;
            body = sp(SpecKind::Let(b, bx(v), bx(body)), Ty::Bool, vspan);
        }
        Ok(body)
    }

    fn spec_array(&mut self, xs: &[ast::Expr], hint: Option<&Ty>, span: Span, m: SMode) -> R<Spec> {
        let n = xs.len() as u32;
        // Pure constructors and closed examples can describe a vector with
        // capacity exactly its length. No executable allocation is implied.
        let vector = self.env.v02() && matches!(self.kind, Kind::Example | Kind::SpecFn);
        let (et, seq) = match hint {
            Some(Ty::Seq(t)) => (Some((**t).clone()), true),
            Some(Ty::Vec(t)) if vector => (Some((**t).clone()), true),
            Some(Ty::Array(t, _)) | Some(Ty::Slice(t)) => (Some((**t).clone()), false),
            _ => {
                let t = xs.iter().find_map(|x| self.spec_synth(x));
                match t {
                    Some(t) => {
                        let scalar = self.env.is_scalar(&t);
                        (Some(t), !scalar)
                    }
                    None if xs.is_empty() => {
                        self.err(codes::CANNOT_INFER, span, "cannot infer the element type of an empty array");
                        return Err(());
                    }
                    None => (Some(Ty::MathInt), true),
                }
            }
        };
        let et = et.ok_or(())?;
        let mut out = Vec::new();
        let mut ok = true;
        for x in xs {
            match self.spec_at(x, &et, m) {
                Ok(s) => out.push(s),
                Err(()) => ok = false,
            }
        }
        if !ok {
            return Err(());
        }
        if seq {
            let ty = match hint {
                Some(v @ Ty::Vec(_)) if vector => v.clone(),
                _ => Ty::Seq(Box::new(et)),
            };
            Ok(sp(SpecKind::SeqLit(out), ty, span))
        } else {
            if !self.env.v02() && !self.env.is_scalar(&et) {
                let ts = self.env.ty_str(&et);
                self.err(codes::BAD_TYPE_POSITION, span, format!("array elements must be scalars, not `{ts}`"));
                return Err(());
            }
            if self.env.v02() && !self.env.check_formation(&et, Pos::Exec, span) {
                return Err(());
            }
            if xs.len() > 65535 {
                self.err(codes::BAD_ARRAY_LENGTH, span, format!("an array literal of {} elements; arrays have at most 65535", xs.len()));
                return Err(());
            }
            Ok(sp(SpecKind::Array(out), Ty::Array(Box::new(et), n), span))
        }
    }

    fn spec_struct(&mut self, s: &ast::StructLit, span: Span, m: SMode) -> R<Spec> {
        if self.env.is_alloc_error(self.cx, &s.path) && s.fields.is_empty() {
            let id = self.env.synth_id(crate::env::SynthType::AllocError);
            return Ok(sp(SpecKind::Struct(id, Vec::new()), Ty::Struct(id), span));
        }
        let def = self.env.resolve_item(self.cx, &s.path)?;
        let t = match def {
            Def::Type(idx) => self.env.type_of_def(idx, s.path.span)?,
            other => {
                let n = self.env.def_name(other);
                self.err(codes::WRONG_KIND, s.path.span, format!("`{n}` is not a struct"));
                return Err(());
            }
        };
        let Ty::Struct(id) = self.env.strip(&t) else {
            let ts = self.env.ty_str(&t);
            self.err(codes::WRONG_KIND, s.path.span, format!("`{ts}` is not a struct"));
            return Err(());
        };
        let fields = self.env.struct_fields(id);
        let mut vals: Vec<Option<Spec>> = vec![None; fields.len()];
        let mut seen = BTreeSet::new();
        let mut ok = true;
        for fi in &s.fields {
            let (k, fty) = match self.field_index(id, &fi.name) {
                Ok(x) => x,
                Err(()) => {
                    ok = false;
                    continue;
                }
            };
            if !seen.insert(k) {
                self.err(codes::BAD_STRUCT_LITERAL, fi.name.span, format!("field `{}` is given twice", fi.name.name));
                ok = false;
                continue;
            }
            match self.spec_at(&fi.value, &fty, m) {
                Ok(v) => vals[k as usize] = Some(v),
                Err(()) => ok = false,
            }
        }
        if !ok {
            return Err(());
        }
        let mut out = Vec::new();
        for (k, v) in vals.into_iter().enumerate() {
            match v {
                Some(v) => out.push(v),
                None => {
                    self.err(codes::BAD_STRUCT_LITERAL, span, format!("missing field `{}`", fields[k].name));
                    return Err(());
                }
            }
        }
        let value = sp(SpecKind::Struct(id, out), Ty::Struct(id), span);
        if t == value.ty {
            Ok(value)
        } else {
            Ok(sp(SpecKind::Coerce(bx(value)), t, span))
        }
    }

    fn branch_type(&mut self, hint: Option<&Ty>, candidates: &[&ast::Expr]) -> Ty {
        if let Some(h) = hint {
            return h.clone();
        }
        candidates.iter().find_map(|c| self.spec_synth(c)).unwrap_or(Ty::MathInt)
    }

    fn spec_if(&mut self, i: &ast::IfExpr, hint: Option<&Ty>, m: SMode) -> R<Spec> {
        let Some(els) = &i.else_branch else {
            self.err(codes::SPEC_IF_WITHOUT_ELSE, i.span, "a specification `if` needs an `else` branch");
            return Err(());
        };
        let then_e = ast::Expr { kind: ExprKind::Block(i.then_block.clone()), span: i.then_block.span };
        let else_e = match els {
            ast::Else::Block(b) => ast::Expr { kind: ExprKind::Block(b.clone()), span: b.span },
            ast::Else::If(x) => ast::Expr { kind: ExprKind::If((**x).clone()), span: x.span },
        };
        let t = self.branch_type(hint, &[&then_e, &else_e]);
        let c = self.spec_bool(&i.cond, m);
        let a = self.spec_at(&then_e, &t, m);
        let b = self.spec_at(&else_e, &t, m);
        let (c, a, b) = (c?, a?, b?);
        Ok(sp(SpecKind::If(bx(c), bx(a), bx(b)), t, i.span))
    }

    /// Convert resolved patterns to Core specification patterns, allocating payload binders.
    pub fn spec_patterns(&mut self, scrut: &Ty, pats: Vec<Pat>) -> Vec<SpecPattern> {
        let payload = match self.env.strip(scrut) {
            Ty::Option(t) => Some(*t),
            _ => None,
        };
        pats.into_iter()
            .map(|p| match p {
                Pat::Wildcard => SpecPattern::Wildcard,
                Pat::Some(Some(n)) => SpecPattern::Some(Some(self.binder(&n.name, payload.clone().unwrap_or(Ty::Bool)))),
                Pat::Some(None) => SpecPattern::Some(None),
                Pat::None => SpecPattern::None,
                Pat::Variant(i) => SpecPattern::Variant(i),
                Pat::Int(v) => SpecPattern::Int(v.to_string()),
                Pat::Bool(b) => SpecPattern::Bool(b),
            })
            .collect()
    }

    fn spec_match(&mut self, mm: &ast::MatchExpr, hint: Option<&Ty>, span: Span, m: SMode) -> R<Spec> {
        let s = self.spec(&mm.scrutinee, None, m)?;
        let pats: Vec<&ast::Pattern> = mm.arms.iter().map(|a| &a.pattern).collect();
        let cx = self.cx;
        let resolved = check_patterns(self.env, cx, &s.ty, &pats, span)?;
        let bodies: Vec<&ast::Expr> = mm.arms.iter().map(|a| &a.body).collect();
        let t = match hint {
            Some(h) => h.clone(),
            None => {
                let mut found = None;
                for a in &mm.arms {
                    let mark = self.scope_mark();
                    if let ast::PatternKind::OptionSome(ast::SomeBinding::Name(n)) = &a.pattern.kind {
                        let pt = match self.env.strip(&s.ty) {
                            Ty::Option(t) => Some(*t),
                            _ => None,
                        };
                        self.bind(&n.name, Var::Synth(pt));
                    }
                    found = self.spec_synth(&a.body);
                    self.scope_reset(mark);
                    if found.is_some() {
                        break;
                    }
                }
                found.unwrap_or(Ty::MathInt)
            }
        };
        let _ = bodies;
        let spats = self.spec_patterns(&s.ty, resolved);
        let mut arms = Vec::new();
        let mut ok = true;
        for (a, pat) in mm.arms.iter().zip(spats) {
            let mark = self.scope_mark();
            if let SpecPattern::Some(Some(b)) = &pat {
                self.bind(&b.name, Var::Bound(b.id, b.ty.clone()));
            }
            let body = self.spec_at(&a.body, &t, m);
            self.scope_reset(mark);
            match body {
                Ok(body) => arms.push(SpecArm { pattern: pat, body }),
                Err(()) => ok = false,
            }
        }
        if !ok {
            return Err(());
        }
        Ok(sp(SpecKind::Match(bx(s), arms), t, span))
    }

    fn spec_block(&mut self, b: &ast::Block, hint: Option<&Ty>, m: SMode) -> R<Spec> {
        let Some(tail) = &b.tail else {
            self.err(codes::BAD_SPEC_BLOCK, b.span, "a specification block is `{ let x = e; … e }` and needs a final expression");
            return Err(());
        };
        let mark = self.scope_mark();
        let mut lets: Vec<(Binder, Spec)> = Vec::new();
        let mut failed = false;
        for s in &b.stmts {
            let ast::StmtKind::Let(l) = &s.kind else {
                self.err(codes::BAD_SPEC_BLOCK, s.span, "a specification block contains only `let` bindings and a final expression");
                failed = true;
                break;
            };
            if let Some(ms) = l.mutable {
                self.err(codes::BAD_SPEC_BLOCK, ms, "bindings in a specification are immutable (`let mut` is not allowed)");
                failed = true;
                break;
            }
            let v = match &l.ty {
                Some(t) => match self.env.resolve_type(self.cx, t) {
                    Ok(ty) if self.env.check_formation(&ty, Pos::Spec, t.span) => self.spec_at(&l.init, &ty, m),
                    _ => Err(()),
                },
                None => self.spec(&l.init, None, m),
            };
            match v {
                Ok(v) => {
                    let bd = self.binder(&l.name.name, v.ty.clone());
                    self.bind(&l.name.name, Var::Bound(bd.id, bd.ty.clone()));
                    lets.push((bd, v));
                }
                Err(()) => {
                    failed = true;
                    self.bind(&l.name.name, Var::Poisoned);
                }
            }
        }
        let body = if failed { Err(()) } else { self.spec(tail, hint, m) };
        self.scope_reset(mark);
        let mut body = body?;
        for (bd, v) in lets.into_iter().rev() {
            let t = body.ty.clone();
            body = sp(SpecKind::Let(bd, bx(v), bx(body)), t, b.span);
        }
        Ok(body)
    }
}

/// [0.2] The path naming a method's receiver parameter (lane L2).
fn receiver(span: Span) -> ast::Path {
    ast::Path { prefix: None, name: ast::Ident { name: "self".into(), span }, span }
}
