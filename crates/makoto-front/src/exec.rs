//! Executable code (ch. 01): typing with literal inference and no implicit conversions,
//! places and writability, call-scoped loans (ch. 01 §4.3), effects at call sites, and lowering
//! to Core statements in strict left-to-right evaluation order (ch. 03 §1): every operation in
//! its own `Let`, `BoundsCheck` before the right-hand side of an indexed assignment, fresh call
//! destinations, explicit `Coerce` at every change of refinement, short-circuit operators and
//! `if`/`match` expressions as control flow, and an explicit `Return` on every path.

use crate::body::{may_write, Acc, Access, ItemCx, Kind, ValueDef, Var, R};
use crate::codes;
use crate::consts::CValue;
use crate::env::Def;
use crate::patterns::{check_patterns, Pat};
use crate::spec::SMode;
use crate::types::{arithmetic_operand, int_ty, operator_note, Pos};
use makoto_base::Span;
use makoto_core::*;
use makoto_syntax::ast::{self, BinaryOp, BorrowKind, CastKind, ExprKind, IntBound, StmtKind as AStmt, UnaryOp};

/// A lowered expression: an operand ready to use, or one operation not yet bound to a local
/// (bound by the consumer: a `let` binds it to its own local, everything else to a temporary).
#[derive(Clone, Debug)]
pub(crate) enum Lo {
    Op(Operand),
    Rv(Rvalue),
}

#[derive(Clone, Debug)]
pub(crate) struct Val {
    pub lo: Lo,
    pub ty: Ty,
}

/// `Ok(None)`: the expression never completes normally (it returns or is unreachable).
pub(crate) type Ex = R<Option<Val>>;

/// Whether a call that takes a `&mut` argument may be lowered here (ch. 01 §6.3): only as an
/// expression statement or the entire right-hand side of a `let` or an assignment.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Pos2 {
    Free,
    Nested,
}

pub(crate) fn unit_op() -> Operand {
    Operand::Const(ConstVal::Unit)
}

pub(crate) fn op_val(o: Operand, ty: Ty) -> Option<Val> {
    Some(Val { lo: Lo::Op(o), ty })
}

fn exec_binop(op: BinaryOp) -> Option<BinOp> {
    Some(match op {
        BinaryOp::Add => BinOp::Add,
        BinaryOp::Sub => BinOp::Sub,
        BinaryOp::Mul => BinOp::Mul,
        BinaryOp::AddWrap => BinOp::AddWrap,
        BinaryOp::SubWrap => BinOp::SubWrap,
        BinaryOp::MulWrap => BinOp::MulWrap,
        BinaryOp::Div => BinOp::Div,
        BinaryOp::Rem => BinOp::Rem,
        BinaryOp::Shl => BinOp::Shl,
        BinaryOp::ShlWrap => BinOp::ShlWrap,
        BinaryOp::Shr => BinOp::Shr,
        BinaryOp::BitAnd => BinOp::BitAnd,
        BinaryOp::BitOr => BinOp::BitOr,
        BinaryOp::BitXor => BinOp::BitXor,
        BinaryOp::Eq => BinOp::Eq,
        BinaryOp::Ne => BinOp::Ne,
        BinaryOp::Lt => BinOp::Lt,
        BinaryOp::Le => BinOp::Le,
        BinaryOp::Gt => BinOp::Gt,
        BinaryOp::Ge => BinOp::Ge,
        _ => return None,
    })
}

/// A place under construction.
pub(crate) struct PlaceX {
    pub place: Place,
    pub ty: Ty,
}

impl<'e, 'a> ItemCx<'e, 'a> {
    pub(crate) fn fn_ret(&self) -> Ty {
        match &self.kind {
            Kind::Fn { ret, .. } => ret.clone(),
            _ => Ty::Unit,
        }
    }

    fn fn_effects(&self) -> Vec<Effect> {
        match &self.kind {
            Kind::Fn { effects, .. } => effects.clone(),
            _ => Vec::new(),
        }
    }

    pub(crate) fn copy_or_move(&self, l: LocalId) -> Operand {
        if self.env.is_copy(&self.locals[l.index()].ty) {
            Operand::Copy(l)
        } else {
            Operand::Move(l)
        }
    }

    /// Bind a lowered value to an operand (a pending operation goes to a fresh temporary).
    pub fn materialize(&mut self, v: Val, span: Span) -> Operand {
        match v.lo {
            Lo::Op(o) => o,
            Lo::Rv(rv) => {
                let t = self.temp(v.ty, span);
                self.emit(StmtKind::Let { dst: t, rv }, span);
                self.copy_or_move(t)
            }
        }
    }

    /// Capture an operand that reads a source local into a temporary, so that a later sibling
    /// that writes the local cannot change it (strict left-to-right evaluation).
    pub(crate) fn freeze(&mut self, o: Operand, ty: &Ty, span: Span) -> Operand {
        match o {
            Operand::Copy(l) | Operand::Move(l) if !self.is_temp(l) => {
                let t = self.temp(ty.clone(), span);
                self.emit(StmtKind::Let { dst: t, rv: Rvalue::Use(o) }, span);
                self.copy_or_move(t)
            }
            other => other,
        }
    }

    pub(crate) fn rv_of(v: Val) -> Rvalue {
        match v.lo {
            Lo::Op(o) => Rvalue::Use(o),
            Lo::Rv(r) => r,
        }
    }

    /// Convert a value to exactly type `to`: identity, or a change of scalar refinement.
    pub fn coerce_val(&mut self, v: Val, to: &Ty, span: Span) -> R<Val> {
        if v.ty == *to {
            return Ok(v);
        }
        if self.env.is_scalar(&v.ty) && self.env.is_scalar(to) && self.env.strip(&v.ty) == self.env.strip(to) {
            let o = self.materialize(v, span);
            return Ok(Val { lo: Lo::Rv(Rvalue::Coerce(o)), ty: to.clone() });
        }
        let (a, b) = (self.env.ty_str(&v.ty), self.env.ty_str(to));
        self.err(codes::TYPE_MISMATCH, span, format!("mismatched types: expected `{b}`, found `{a}`"));
        Err(())
    }

    /// Weaken a refined scalar operand to its unrefined base.
    pub(crate) fn weaken_op(&mut self, o: Operand, ty: &Ty, span: Span) -> (Operand, Ty) {
        let base = self.env.strip(ty);
        if base == *ty {
            return (o, base);
        }
        let t = self.temp(base.clone(), span);
        self.emit(StmtKind::Let { dst: t, rv: Rvalue::Coerce(o) }, span);
        (Operand::Copy(t), base)
    }

    /// Elaborate at exactly `ty`.
    pub fn exec_at(&mut self, e: &ast::Expr, ty: &Ty, pos: Pos2) -> Ex {
        let Some(v) = self.exec(e, Some(ty), pos)? else { return Ok(None) };
        Ok(Some(self.coerce_val(v, ty, e.span)?))
    }

    /// Elaborate to an operand (`hint` types literals).
    pub fn exec_operand(&mut self, e: &ast::Expr, hint: Option<&Ty>) -> R<Option<(Operand, Ty)>> {
        let Some(v) = self.exec(e, hint, Pos2::Nested)? else { return Ok(None) };
        let ty = v.ty.clone();
        Ok(Some((self.materialize(v, e.span), ty)))
    }

    /// Elaborate to an operand of exactly `ty`.
    pub fn exec_operand_at(&mut self, e: &ast::Expr, ty: &Ty) -> R<Option<Operand>> {
        let Some(v) = self.exec_at(e, ty, Pos2::Nested)? else { return Ok(None) };
        Ok(Some(self.materialize(v, e.span)))
    }

    pub(crate) fn dead(&mut self, span: Span) {
        self.err(codes::UNREACHABLE_CODE, span, "unreachable code: no path reaches this (an earlier part always returns or is unreachable)");
    }

    // -----------------------------------------------------------------------------------------
    // Synthesis (literal inference)

    pub fn exec_synth(&mut self, e: &ast::Expr) -> Option<Ty> {
        match &e.kind {
            ExprKind::ByteString(s) => Some(Ty::byte_array(s.bytes.len() as u32)),
            ExprKind::Int(l) => l.suffix.map(crate::types::suffix_ty),
            ExprKind::Bool(_) => Some(Ty::Bool),
            ExprKind::Unit => Some(Ty::Unit),
            ExprKind::Paren(x) => self.exec_synth(x),
            ExprKind::Deref(x) if self.env.v02() => match self.exec_synth(x)? {
                Ty::Box(t) | Ty::Shared(t) => Some(*t),
                _ => None,
            },
            ExprKind::IntBound { ty, .. } => Some(Ty::Int(int_ty(*ty))),
            ExprKind::Cast { ty, .. } => {
                self.env.quiet += 1;
                let r = self.env.resolve_type(self.cx, ty).ok();
                self.env.quiet -= 1;
                r
            }
            ExprKind::Unary { operand, .. } => self.exec_synth(operand).map(|t| self.env.strip(&t)),
            ExprKind::Binary { op, lhs, rhs, .. } => match op {
                BinaryOp::Eq | BinaryOp::Ne | BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge | BinaryOp::And | BinaryOp::Or => {
                    Some(Ty::Bool)
                }
                BinaryOp::Shl | BinaryOp::Shr | BinaryOp::ShlWrap => self.exec_synth(lhs).map(|t| self.env.strip(&t)),
                _ => self.exec_synth(lhs).or_else(|| self.exec_synth(rhs)).map(|t| self.env.strip(&t)),
            },
            ExprKind::SelfValue => self.receiver_path(e).and_then(|r| self.exec_synth(&r)),
            ExprKind::Path(p) => {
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
            ExprKind::Call(c) => {
                if let Some(i) = self.dispatch_target(c) {
                    return self.env.force_fn_sig(i).ok().map(|s| s.ret);
                }
                self.env.quiet += 1;
                let r = self.resolve_value(&c.callee);
                self.env.quiet -= 1;
                match r {
                    Ok(ValueDef::Fn(i)) if self.env.fns[i].template() => self.probe_call(i, c),
                    Ok(ValueDef::Fn(i)) => self.env.force_fn_sig(i).ok().map(|s| s.ret),
                    Ok(ValueDef::Intrinsic(i)) => i.return_type(),
                    Ok(ValueDef::Variant(id, _)) => Some(Ty::Enum(id)),
                    Ok(ValueDef::Type(idx)) => self.env.type_of_def(idx, c.callee.span).ok(),
                    _ => None,
                }
            }
            // [0.2]
            ExprKind::Tuple(xs) => {
                let ts: Option<Vec<Ty>> = xs.iter().map(|x| self.exec_synth(x)).collect();
                ts.map(|ts| self.env.tuple_ty(ts))
            }
            ExprKind::TupleField { base, index, .. } => match self.exec_synth(base)? {
                Ty::Struct(id) => self.env.struct_fields(id).into_iter().find(|f| f.name == index.to_string()).map(|f| f.ty),
                _ => None,
            },
            ExprKind::MethodCall(mc) => {
                let rt = self.exec_synth(&mc.receiver)?;
                let base = self.env.strip(&rt);
                match self.env.trait_receiver(&base) {
                    Some(id) => {
                        let fi = self.env.resolve_method(self.cx, id, &mc.method).ok()??;
                        self.env.force_fn_sig(fi).ok().map(|s| s.ret)
                    }
                    _ => None,
                }
            }
            ExprKind::Try(x) => {
                let t = self.exec_synth(x)?;
                match self.env.result_parts(&t) {
                    Some((ok, _)) => Some(ok),
                    None => match t {
                        Ty::Option(p) => Some(*p),
                        _ => None,
                    },
                }
            }
            ExprKind::Field { base, field } => {
                let t = self.exec_synth(base)?;
                let Ty::Struct(id) = self.env.strip(&t) else { return None };
                self.env.struct_fields(id).into_iter().find(|f| f.name == field.name).map(|f| f.ty)
            }
            ExprKind::Index { base, .. } => match self.exec_synth(base)? {
                Ty::Array(t, _) | Ty::Slice(t) | Ty::Vec(t) => Some(*t),
                _ => None,
            },
            ExprKind::Len(_) => Some(Ty::Int(IntTy::Usize)),
            ExprKind::StructLit(s) => {
                self.env.quiet += 1;
                let r = match self.env.resolve_item(self.cx, &s.path) {
                    Ok(Def::Type(idx)) => self.env.type_of_def(idx, s.path.span).ok(),
                    _ => None,
                };
                self.env.quiet -= 1;
                r
            }
            ExprKind::OptionSome(x) => self.exec_synth(x).map(|t| Ty::Option(Box::new(t))),
            ExprKind::Array(xs) => {
                let n = xs.len() as u32;
                xs.iter().find_map(|x| self.exec_synth(x)).map(|t| Ty::Array(Box::new(t), n))
            }
            ExprKind::If(i) => {
                let t = self.block_synth(&i.then_block);
                t.or_else(|| match &i.else_branch {
                    Some(ast::Else::Block(b)) => self.block_synth(b),
                    Some(ast::Else::If(x)) => {
                        let e = ast::Expr { kind: ExprKind::If((**x).clone()), span: x.span };
                        self.exec_synth(&e)
                    }
                    None => Some(Ty::Unit),
                })
            }
            ExprKind::Match(m) => m.arms.iter().find_map(|a| {
                let mark = self.scope_mark();
                if let ast::PatternKind::OptionSome(ast::SomeBinding::Name(n)) = &a.pattern.kind {
                    self.bind(&n.name, Var::Synth(None));
                }
                let r = self.exec_synth(&a.body);
                self.scope_reset(mark);
                r
            }),
            ExprKind::Block(b) => self.block_synth(b),
            _ => None,
        }
    }

    pub(crate) fn block_synth(&mut self, b: &ast::Block) -> Option<Ty> {
        let mark = self.scope_mark();
        for s in &b.stmts {
            if let AStmt::Let(l) = &s.kind {
                let t = match &l.ty {
                    Some(t) => {
                        self.env.quiet += 1;
                        let r = self.env.resolve_type(self.cx, t).ok();
                        self.env.quiet -= 1;
                        r
                    }
                    None => self.exec_synth(&l.init).or(Some(Ty::Int(IntTy::I32))),
                };
                self.bind(&l.name.name, Var::Synth(t));
            }
        }
        let r = match &b.tail {
            Some(t) => self.exec_synth(t),
            None => match b.stmts.last().map(|s| &s.kind) {
                Some(AStmt::Return(_)) => None,
                _ => Some(Ty::Unit),
            },
        };
        self.scope_reset(mark);
        r
    }

    // -----------------------------------------------------------------------------------------
    // Expressions

    pub fn exec(&mut self, e: &ast::Expr, hint: Option<&Ty>, pos: Pos2) -> Ex {
        let span = e.span;
        match &e.kind {
            ExprKind::Int(l) => self.exec_int_lit(l, false, hint, span),
            ExprKind::Bool(b) => Ok(op_val(Operand::Const(ConstVal::Bool(*b)), Ty::Bool)),
            ExprKind::Unit => Ok(op_val(unit_op(), Ty::Unit)),
            ExprKind::ByteString(s) => {
                let bytes = s.bytes.iter().map(|&b| Operand::Const(ConstVal::int(i128::from(b), IntTy::U8))).collect();
                Ok(Some(Val { lo: Lo::Rv(Rvalue::Array(bytes)), ty: Ty::byte_array(s.bytes.len() as u32) }))
            }
            ExprKind::Str(_) => {
                self.err(codes::BAD_ARGUMENTS, span, "not supported in 0.1: strings as values (a string literal is only the argument of `print_str`)");
                Err(())
            }
            ExprKind::Paren(x) => self.exec(x, hint, pos),
            ExprKind::IntBound { ty, bound } => {
                let t = int_ty(*ty);
                let v = match bound {
                    IntBound::Min => t.min_big(),
                    IntBound::Max => t.max_big(),
                };
                Ok(op_val(Operand::Const(ConstVal::int_big(&v, t)), Ty::Int(t)))
            }
            ExprKind::Path(p) => self.exec_path(p, hint),
            ExprKind::SelfValue if self.receiver_path(e).is_some() => match self.receiver_path(e) {
                Some(ast::Expr { kind: ExprKind::Path(p), .. }) => self.exec_path(&p, hint),
                _ => Err(()),
            },
            ExprKind::Call(c) => self.exec_call(c, hint, span, pos),
            ExprKind::Unreachable => {
                self.emit(StmtKind::Unreachable, span);
                self.reachable = false;
                Ok(None)
            }
            ExprKind::Field { .. } | ExprKind::Index { .. } => self.exec_read_place(e),
            ExprKind::Len(base) => {
                let Some(px) = self.exec_place_or_temp(base)? else { return Ok(None) };
                if !matches!(px.ty, Ty::Array(..) | Ty::Slice(_) | Ty::Vec(_)) {
                    let t = self.env.ty_str(&px.ty);
                    self.err(codes::BAD_PROJECTION, span, format!("`len()` of a value of type `{t}` (arrays and slices only)"));
                    return Err(());
                }
                Ok(Some(Val { lo: Lo::Rv(Rvalue::Len(px.place)), ty: Ty::Int(IntTy::Usize) }))
            }
            ExprKind::Unary { op: UnaryOp::Neg, operand, .. } => {
                if let ExprKind::Int(l) = &operand.kind {
                    return self.exec_int_lit(l, true, hint, span);
                }
                let h = hint.map(|t| self.env.strip(t));
                let Some((o, t)) = self.exec_operand(operand, h.as_ref())? else { return Ok(None) };
                let (o, t) = self.weaken_op(o, &t, span);
                if t != Ty::BigInt && !matches!(t, Ty::Int(i) if i.signed()) {
                    let ts = self.env.ty_str(&t);
                    self.err(codes::BAD_OPERANDS, span, format!("unary `-` is defined on signed integers only, not `{ts}`"));
                    return Err(());
                }
                Ok(Some(Val { lo: Lo::Rv(Rvalue::Unary { op: UnOp::Neg, arg: o }), ty: t }))
            }
            ExprKind::Unary { op: UnaryOp::Not, operand, .. } => {
                let h = hint.map(|t| self.env.strip(t));
                let Some((o, t)) = self.exec_operand(operand, h.as_ref())? else { return Ok(None) };
                let (o, t) = self.weaken_op(o, &t, span);
                let op = match t {
                    Ty::Bool => UnOp::Not,
                    Ty::Int(_) | Ty::BigInt => UnOp::BitNot,
                    _ => {
                        let ts = self.env.ty_str(&t);
                        let note = if t == Ty::BigUint { " (its complement is negative without a machine width)" } else { "" };
                        self.err(codes::BAD_OPERANDS, span, format!("cannot apply `!` to a value of type `{ts}`{note}"));
                        return Err(());
                    }
                };
                Ok(Some(Val { lo: Lo::Rv(Rvalue::Unary { op, arg: o }), ty: t }))
            }
            ExprKind::Binary { op, lhs, rhs, .. } => self.exec_binary(*op, lhs, rhs, hint, span),
            ExprKind::Cast { expr, kind, ty, .. } => {
                let to = self.env.resolve_type(self.cx, ty)?;
                if !matches!(to, Ty::Int(_) | Ty::BigInt | Ty::BigUint) {
                    let ts = self.env.ty_str(&to);
                    self.err(codes::BAD_CAST, ty.span, format!("casts are integer-to-integer only; `{ts}` is not an executable integer type"));
                    return Err(());
                }
                let Some((o, t)) = self.exec_operand(expr, to.is_big().then_some(&to))? else { return Ok(None) };
                let (o, t) = self.weaken_op(o, &t, span);
                if !matches!(t, Ty::Int(_) | Ty::BigInt | Ty::BigUint) {
                    let ts = self.env.ty_str(&t);
                    self.err(codes::BAD_CAST, expr.span, format!("casts are integer-to-integer only; the operand has type `{ts}`"));
                    return Err(());
                }
                if *kind == CastKind::AsWrap && (to.is_big() || t.is_big()) {
                    self.err(codes::BAD_CAST, span, "wrapping casts require machine integers");
                    return Err(());
                }
                let rv = match to {
                    Ty::Int(it) => Rvalue::Cast { arg: o, to: it, wrapping: *kind == CastKind::AsWrap },
                    _ if to == t => return Ok(op_val(o, to)),
                    _ => Rvalue::Coerce(o),
                };
                Ok(Some(Val { lo: Lo::Rv(rv), ty: to }))
            }
            ExprKind::Array(xs) => self.exec_array(xs, hint, span),
            ExprKind::Repeat { elem, len } => {
                // The length is a constant expression even when the element never returns.
                let n = self.env.eval_array_len(self.cx, len)?;
                let et = match hint {
                    Some(Ty::Array(t, _)) => Some((**t).clone()),
                    _ => self.exec_synth(elem),
                };
                let (o, et) = match &et {
                    Some(t) => {
                        let Some(o) = self.exec_operand_at(elem, t)? else { return Ok(None) };
                        (o, t.clone())
                    }
                    None => {
                        let Some(x) = self.exec_operand(elem, None)? else { return Ok(None) };
                        x
                    }
                };
                if !self.env.v02() && !self.env.is_scalar(&et) {
                    let ts = self.env.ty_str(&et);
                    self.err(codes::BAD_TYPE_POSITION, elem.span, format!("array elements must be scalars, not `{ts}`"));
                    return Err(());
                }
                if n != 1 && !self.env.is_copy(&et) {
                    self.err(codes::BAD_TYPE_POSITION, elem.span, "a repeated array element must be Copy");
                    return Err(());
                }
                Ok(Some(Val { lo: Lo::Rv(Rvalue::Repeat { elem: o, len: n }), ty: Ty::Array(Box::new(et), n) }))
            }
            ExprKind::StructLit(s) => self.exec_struct(s, span),
            ExprKind::OptionSome(x) => {
                let pt = match hint {
                    Some(Ty::Option(t)) => Some((**t).clone()),
                    _ => self.exec_synth(x),
                };
                let (o, pt) = match &pt {
                    Some(t) => {
                        let Some(o) = self.exec_operand_at(x, t)? else { return Ok(None) };
                        (o, t.clone())
                    }
                    None => {
                        let Some(v) = self.exec_operand(x, None)? else { return Ok(None) };
                        v
                    }
                };
                if !self.env.is_option_payload(&pt) {
                    let ts = self.env.ty_str(&pt);
                    self.err(codes::BAD_TYPE_POSITION, x.span, format!("the payload of `Option` must be an executable Copy type, not `{ts}`"));
                    return Err(());
                }
                Ok(Some(Val { lo: Lo::Rv(Rvalue::Some(o)), ty: Ty::Option(Box::new(pt)) }))
            }
            ExprKind::OptionNone => match hint {
                Some(t @ Ty::Option(_)) => Ok(Some(Val { lo: Lo::Rv(Rvalue::None), ty: t.clone() })),
                _ => {
                    self.err(codes::CANNOT_INFER, span, "cannot infer the type of `None` here; annotate the binding");
                    Err(())
                }
            },
            ExprKind::If(i) => self.exec_if(i, hint, pos),
            ExprKind::Match(m) if self.env.v02() => self.exec_match_02(m, hint, span, pos),
            ExprKind::Match(m) => self.exec_match(m, hint, span, pos),
            ExprKind::Block(b) => {
                let mark = self.scope_mark();
                let r = self.exec_block(b, hint, pos);
                self.scope_reset(mark);
                r
            }
            ExprKind::Old(_)
            | ExprKind::Result
            | ExprKind::SelfValue
            | ExprKind::SeqEmpty
            | ExprKind::SeqUpdate { .. }
            | ExprKind::SeqSubrange { .. }
            | ExprKind::SeqPush { .. }
            | ExprKind::SeqConcat { .. }
            | ExprKind::Quant(_)
            | ExprKind::Chain { .. } => {
                self.err(codes::SPEC_IN_EXEC, span, "a specification-only construct cannot be used in executable code");
                Err(())
            }
            // [0.2]
            ExprKind::Tuple(xs) if self.env.v02() => self.exec_tuple(xs, hint, span),
            ExprKind::TupleField { .. } if self.env.v02() => self.exec_read_place(e),
            ExprKind::MethodCall(mc) if self.env.v02() => self.exec_method_call(mc, span, pos),
            ExprKind::Try(x) if self.env.v02() => self.exec_try(x, span, pos),
            ExprKind::Deref(x) if self.env.v02() => self.exec_deref(x, span),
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

    fn exec_int_lit(&mut self, l: &ast::IntLit, negative: bool, hint: Option<&Ty>, span: Span) -> Ex {
        let (ty, value) = self.env.integer_literal(l, negative, hint, span, false)?;
        let literal = match ty {
            Ty::Int(t) => ConstVal::int_big(&value, t),
            _ => ConstVal::big_int(&value, ty == Ty::BigUint),
        };
        Ok(op_val(Operand::Const(literal), ty))
    }

    fn exec_path(&mut self, p: &ast::Path, hint: Option<&Ty>) -> Ex {
        let span = p.span;
        if self.env.is_alloc_error(self.cx, p) && self.lookup("AllocError").is_none() {
            let ty = self.env.synth_id(crate::env::SynthType::AllocError);
            return Ok(Some(Val { lo: Lo::Rv(Rvalue::Struct { ty, fields: Vec::new() }), ty: Ty::Struct(ty) }));
        }
        if p.prefix.is_none() {
            if let Some(v) = self.lookup(&p.name.name).cloned() {
                return match v {
                    Var::Local(l) => self.read_local(l, span),
                    Var::Bound(..) => {
                        self.err(codes::SPEC_IN_EXEC, span, format!("`{}` is a specification variable and cannot be used in executable code", p.name.name));
                        Err(())
                    }
                    Var::Poisoned | Var::Synth(_) => Err(()),
                    Var::Alias(k) => self.read_alias(k, &p.name.name, span),
                };
            }
        }
        if let Some(n) = self.env.length_argument(self.cx, p) {
            return Ok(op_val(Operand::Const(ConstVal::int(i128::from(n), IntTy::Usize)), Ty::Int(IntTy::Usize)));
        }
        match self.resolve_value(p)? {
            ValueDef::Const(i) => {
                let (ty, v) = self.env.force_const(i, span)?;
                Ok(Some(self.const_exec(&v, &ty, hint, span)))
            }
            ValueDef::Variant(id, index) if self.env.v02() => self.exec_variant(id, index, None, span),
            ValueDef::Variant(id, index) => Ok(Some(Val { lo: Lo::Rv(Rvalue::Variant { ty: id, index, fields: Vec::new() }), ty: Ty::Enum(id) })),
            other => {
                let what = match other {
                    ValueDef::Fn(_) | ValueDef::Intrinsic(_) | ValueDef::SpecFn(_) => "a function (there are no function values in 0.1)",
                    ValueDef::Lemma(_) => "a lemma",
                    _ => "a type",
                };
                self.err(codes::WRONG_KIND, span, format!("`{}` is {what}, not a value", p.name.name));
                Err(())
            }
        }
    }

    /// [0.2] A read of an in-place binding: a load of a Copy component; a non-Copy one cannot
    /// be moved out (`E0661`).
    fn read_alias(&mut self, k: usize, name: &str, span: Span) -> Ex {
        let ty = self.aliases[k].ty.clone();
        if !self.env.is_copy(&ty) {
            let t = self.env.ty_str(&ty);
            self.err(
                codes::MOVE_OUT_OF_BORROW,
                span,
                format!("cannot move out of `{name}`, an in-place binding of type `{t}` (ch. 01 §8.4); lend it with `&{name}`, read its Copy components, or match on an owned value to bind by move"),
            );
            return Err(());
        }
        let place = self.alias_place(k, span);
        self.log.push(Access { root: place.local, kind: Acc::Read, span });
        Ok(Some(Val { lo: Lo::Rv(Rvalue::Load(place)), ty }))
    }

    /// A whole-local read: a copy for a Copy type, else a move (ch. 01 §3.1).
    pub(crate) fn read_local(&mut self, l: LocalId, span: Span) -> Ex {
        if !self.loop_lent.is_empty() {
            self.check_not_loop_lent(l, span)?;
        }
        let d = &self.locals[l.index()];
        if d.ghost {
            let n = self.local_name(l);
            self.err(codes::SPEC_IN_EXEC, span, format!("`{n}` is a ghost variable and cannot be used in executable code"));
            return Err(());
        }
        let ty = d.ty.clone();
        if self.env.is_copy(&ty) {
            self.log.push(Access { root: l, kind: Acc::Read, span });
            return Ok(op_val(Operand::Copy(l), ty));
        }
        if matches!(self.mode_of(l), Some(ParamMode::Ref | ParamMode::RefMut)) {
            let n = self.local_name(l);
            self.err(codes::MOVE_OUT_OF_PLACE, span, format!("cannot move the non-Copy referent of reference parameter `{n}`; lend it with `&{n}` instead"));
            return Err(());
        }
        self.log.push(Access { root: l, kind: Acc::Move, span });
        Ok(op_val(Operand::Move(l), ty))
    }

    /// A use of a constant in executable code: its literal tree, scalar leaves at their erased
    /// base types, `Coerce` where the expected type is refined, temporaries in left-to-right
    /// postorder with the use-site span (ch. 03 §2).
    pub fn const_exec(&mut self, v: &CValue, declared: &Ty, hint: Option<&Ty>, span: Span) -> Val {
        let natural = self.env.erase_leaves(declared);
        let target = match hint {
            Some(t) if !self.env.is_scalar(t) && self.env.erase_leaves(t) == natural => t.clone(),
            _ => natural,
        };
        self.const_tree(v, &target, span)
    }

    fn const_tree(&mut self, v: &CValue, ty: &Ty, span: Span) -> Val {
        let leaf = |o: Operand, ty: &Ty| Val { lo: Lo::Op(o), ty: ty.clone() };
        match ty {
            Ty::Refined(_) => {
                let base = self.env.strip(ty);
                let inner = self.const_tree(v, &base, span);
                let o = self.materialize(inner, span);
                Val { lo: Lo::Rv(Rvalue::Coerce(o)), ty: ty.clone() }
            }
            Ty::Unit => leaf(unit_op(), ty),
            Ty::Bool => leaf(Operand::Const(ConstVal::Bool(matches!(v, CValue::Bool(true)))), ty),
            Ty::Int(_) | Ty::BigInt | Ty::BigUint => {
                let CValue::Int(n) = v else { unreachable!("checked integer constant") };
                let literal = match ty {
                    Ty::Int(t) => ConstVal::int_big(n, *t),
                    _ => ConstVal::big_int(n, *ty == Ty::BigUint),
                };
                leaf(Operand::Const(literal), ty)
            }
            Ty::Enum(id) => {
                let index = match v {
                    CValue::Variant(i) => *i,
                    _ => 0,
                };
                Val { lo: Lo::Rv(Rvalue::Variant { ty: *id, index, fields: Vec::new() }), ty: ty.clone() }
            }
            Ty::Array(et, _) => {
                let xs = match v {
                    CValue::Array(xs) => xs.clone(),
                    _ => Vec::new(),
                };
                let mut ops = Vec::new();
                for x in &xs {
                    let e = self.const_tree(x, et, span);
                    ops.push(self.materialize(e, span));
                }
                Val { lo: Lo::Rv(Rvalue::Array(ops)), ty: ty.clone() }
            }
            Ty::Option(et) => match v {
                CValue::Some(x) => {
                    let e = self.const_tree(x, et, span);
                    let o = self.materialize(e, span);
                    Val { lo: Lo::Rv(Rvalue::Some(o)), ty: ty.clone() }
                }
                _ => Val { lo: Lo::Rv(Rvalue::None), ty: ty.clone() },
            },
            Ty::Struct(id) => {
                let fields = self.env.struct_fields(*id);
                let xs = match v {
                    CValue::Struct(xs) => xs.clone(),
                    _ => Vec::new(),
                };
                let mut ops = Vec::new();
                for (x, f) in xs.iter().zip(&fields) {
                    let e = self.const_tree(x, &f.ty, span);
                    ops.push(self.materialize(e, span));
                }
                Val { lo: Lo::Rv(Rvalue::Struct { ty: *id, fields: ops }), ty: ty.clone() }
            }
            _ => leaf(unit_op(), &Ty::Unit),
        }
    }

    // -----------------------------------------------------------------------------------------
    // Places

    /// [0.2] `self` in the body of a method with a receiver, as the path naming the receiver
    /// parameter (`None` elsewhere: `self` of a refinement predicate is a specification value).
    pub(crate) fn receiver_path(&self, e: &ast::Expr) -> Option<ast::Expr> {
        if !matches!(e.kind, ExprKind::SelfValue) || !matches!(self.lookup("self"), Some(Var::Local(_) | Var::Alias(_))) {
            return None;
        }
        let name = ast::Ident { name: "self".into(), span: e.span };
        Some(ast::Expr { kind: ExprKind::Path(ast::Path { prefix: None, name, span: e.span }), span: e.span })
    }

    /// The root local of a place expression `x`, `x.f…`, `x[i]` (a local or parameter), if the
    /// expression is one.
    pub(crate) fn place_root(&self, e: &ast::Expr) -> Option<(LocalId, Span)> {
        if let Some(r) = self.receiver_path(e) {
            return self.place_root(&r);
        }
        match &e.kind {
            ExprKind::Path(p) if p.prefix.is_none() => match self.lookup(&p.name.name) {
                Some(Var::Local(l)) => Some((*l, p.span)),
                // [0.2] An in-place binding is rooted where its scrutinee is.
                Some(Var::Alias(k)) => Some((self.aliases[*k].place.local, p.span)),
                _ => None,
            },
            ExprKind::Field { base, .. } | ExprKind::Index { base, .. } | ExprKind::TupleField { base, .. } => self.place_root(base),
            ExprKind::Deref(base) | ExprKind::Paren(base) if self.env.v02() => self.place_root(base),
            _ => None,
        }
    }

    pub(crate) fn field_proj(&mut self, ty: &Ty, field: &ast::Ident) -> R<(u32, Ty)> {
        let stripped = self.env.strip(ty);
        let Ty::Struct(id) = &stripped else {
            let t = self.env.ty_str(ty);
            self.err(codes::BAD_PROJECTION, field.span, format!("no field `{}` on a value of type `{t}`", field.name));
            return Err(());
        };
        let fields = self.env.struct_fields(*id);
        let Some(k) = fields.iter().position(|f| f.name == field.name) else {
            let n = self.env.type_name(*id);
            self.err(codes::UNKNOWN_MEMBER, field.span, format!("struct `{n}` has no field `{}`", field.name));
            return Err(());
        };
        if self.env.struct_module(*id) != self.cx.module && !fields[k].public {
            let n = self.env.type_name(*id);
            self.err(codes::PRIVATE_FIELD, field.span, format!("field `{}` of `{n}` is private to its module", field.name));
            return Err(());
        }
        Ok((k as u32, fields[k].ty.clone()))
    }

    /// Lower a place expression rooted at a local: field projections, and an index (its
    /// operand evaluated and bounds-checked here). `Ok(None)`: the index never completes.
    pub(crate) fn exec_place(&mut self, e: &ast::Expr) -> R<Option<PlaceX>> {
        if let Some(r) = self.receiver_path(e) {
            return self.exec_place(&r);
        }
        match &e.kind {
            ExprKind::Path(p) => {
                if let Some(Var::Alias(k)) = self.lookup(&p.name.name).cloned() {
                    let place = self.alias_place(k, e.span);
                    return Ok(Some(PlaceX { place, ty: self.aliases[k].ty.clone() }));
                }
                let Some(Var::Local(l)) = self.lookup(&p.name.name).cloned() else {
                    self.err(codes::NOT_BORROWABLE, e.span, "not a place");
                    return Err(());
                };
                if !self.loop_lent.is_empty() {
                    self.check_not_loop_lent(l, e.span)?;
                }
                if self.locals[l.index()].ghost {
                    let n = self.local_name(l);
                    self.err(codes::SPEC_IN_EXEC, e.span, format!("`{n}` is a ghost variable and cannot be used in executable code"));
                    return Err(());
                }
                Ok(Some(PlaceX { place: Place::local(l), ty: self.local_ty(l) }))
            }
            ExprKind::Deref(base) if self.env.v02() => {
                let Some(px) = self.exec_place(base)? else { return Ok(None) };
                self.deref_place(px, e.span).map(Some)
            }
            ExprKind::Paren(base) if self.env.v02() => self.exec_place(base),
            ExprKind::Field { base, field } => {
                let Some(mut px) = self.exec_place(base)? else { return Ok(None) };
                if !self.env.v02() && px.place.proj.iter().any(|p| matches!(p, Proj::Index(_))) {
                    self.err(codes::BAD_PROJECTION, field.span, "array elements are scalars and have no fields");
                    return Err(());
                }
                let (k, t) = self.field_proj(&px.ty, field)?;
                px.place.proj.push(Proj::Field(k));
                px.ty = t;
                Ok(Some(px))
            }
            // [0.2] `t.k` on a tuple or tuple struct.
            ExprKind::TupleField { base, index, index_span } => {
                let Some(mut px) = self.exec_place(base)? else { return Ok(None) };
                let (k, t) = self.tuple_field_proj(&px.ty, *index, *index_span)?;
                px.place.proj.push(Proj::Field(k));
                px.ty = t;
                Ok(Some(px))
            }
            ExprKind::Index { base, index } => {
                let px = self.exec_place(base)?;
                self.index_place(px, index, e.span)
            }
            _ => {
                self.err(codes::NOT_BORROWABLE, e.span, "not a place");
                Err(())
            }
        }
    }

    fn index_place(&mut self, base: Option<PlaceX>, index: &ast::Expr, span: Span) -> R<Option<PlaceX>> {
        // Like a binary operand, the index cannot silently disappear after a diverging base.
        let Some(mut px) = base else {
            self.dead(index.span);
            return Err(());
        };
        let et = match &px.ty {
            Ty::Array(t, _) | Ty::Slice(t) | Ty::Vec(t) => (**t).clone(),
            other => {
                let t = self.env.ty_str(other);
                self.err(codes::BAD_PROJECTION, span, format!("cannot index a value of type `{t}`"));
                return Err(());
            }
        };
        if !self.env.v02() && px.place.proj.iter().any(|p| matches!(p, Proj::Index(_))) {
            self.err(codes::BAD_PROJECTION, span, "array elements are scalars and cannot be indexed");
            return Err(());
        }
        let before = self.log.len();
        let Some(io) = self.exec_operand_at(index, &Ty::Int(IntTy::Usize))? else { return Ok(None) };
        if self.env.v02() {
            self.index_reads.extend(before..self.log.len());
        }
        let t = self.temp(Ty::Int(IntTy::Usize), index.span);
        self.emit(StmtKind::BoundsCheck { dst: t, index: io, place: px.place.clone() }, span);
        px.place.proj.push(Proj::Index(t));
        px.ty = et;
        Ok(Some(px))
    }

    /// A place to read from: the place itself if the expression is one rooted at a local,
    /// else the value bound to a fresh temporary.
    fn exec_place_or_temp(&mut self, e: &ast::Expr) -> R<Option<PlaceX>> {
        if let Some((root, span)) = self.place_root(e) {
            let px = self.exec_place(e)?;
            if let (true, Some(px)) = (self.env.v02(), &px) {
                self.paths.insert(self.log.len(), px.place.proj.clone());
            }
            self.log.push(Access { root, kind: Acc::Read, span });
            return Ok(px);
        }
        match &e.kind {
            ExprKind::Field { base, field } => {
                let Some(mut px) = self.exec_place_or_temp(base)? else { return Ok(None) };
                let (k, t) = self.field_proj(&px.ty, field)?;
                px.place.proj.push(Proj::Field(k));
                px.ty = t;
                Ok(Some(px))
            }
            ExprKind::TupleField { base, index, index_span } if self.env.v02() => {
                let Some(mut px) = self.exec_place_or_temp(base)? else { return Ok(None) };
                let (k, t) = self.tuple_field_proj(&px.ty, *index, *index_span)?;
                px.place.proj.push(Proj::Field(k));
                px.ty = t;
                Ok(Some(px))
            }
            ExprKind::Index { base, index } => {
                let px = self.exec_place_or_temp(base)?;
                self.index_place(px, index, e.span)
            }
            ExprKind::Deref(base) if self.env.v02() => {
                let Some(px) = self.exec_place_or_temp(base)? else { return Ok(None) };
                self.deref_place(px, e.span).map(Some)
            }
            ExprKind::Paren(x) => self.exec_place_or_temp(x),
            _ => {
                let Some(v) = self.exec(e, None, Pos2::Nested)? else { return Ok(None) };
                let ty = v.ty.clone();
                let l = match v.lo {
                    Lo::Op(Operand::Copy(l)) | Lo::Op(Operand::Move(l)) if self.is_temp(l) => l,
                    lo => {
                        let t = self.temp(ty.clone(), e.span);
                        let rv = match lo {
                            Lo::Op(o) => Rvalue::Use(o),
                            Lo::Rv(r) => r,
                        };
                        self.emit(StmtKind::Let { dst: t, rv }, e.span);
                        t
                    }
                };
                Ok(Some(PlaceX { place: Place::local(l), ty }))
            }
        }
    }

    fn deref_place(&mut self, mut px: PlaceX, span: Span) -> R<PlaceX> {
        let (Ty::Box(t) | Ty::Shared(t)) = px.ty else {
            self.err(codes::BAD_PROJECTION, span, "dereference requires Box or Shared");
            return Err(());
        };
        px.place.proj.push(Proj::Deref);
        Ok(PlaceX { place: px.place, ty: *t })
    }

    /// An owned Box in value position is consumed. Borrowed and shared
    /// payloads may only be read by value when Copy.
    fn exec_deref(&mut self, x: &ast::Expr, span: Span) -> Ex {
        let Some(px) = self.exec_place_or_temp(x)? else { return Ok(None) };
        let l = px.place.local;
        if let Ty::Box(t) = &px.ty {
            if px.place.proj.is_empty() && matches!(self.mode_of(l), None | Some(ParamMode::Value)) {
                if self.place_root(x).is_some() {
                    // Replace the read logged by exec_place_or_temp with the whole-owner move.
                    if let Some(access) = self.log.last_mut() { access.kind = Acc::Move; }
                }
                return Ok(Some(Val { lo: Lo::Rv(Rvalue::Unbox(Operand::Move(l))), ty: (**t).clone() }));
            }
        }
        let px = self.deref_place(px, span)?;
        if !self.env.is_copy(&px.ty) {
            self.err(codes::MOVE_OUT_OF_BORROW, span, "cannot move this payload through a borrow, projection or shared pointer");
            return Err(());
        }
        Ok(Some(Val { lo: Lo::Rv(Rvalue::Load(px.place)), ty: px.ty }))
    }

    /// Every path through the payload of a Shared is immutable, even if
    /// the variable holding that Shared is mutable.
    pub(crate) fn through_shared(&mut self, e: &ast::Expr) -> bool {
        match &e.kind {
            ExprKind::Deref(base) => matches!(self.exec_synth(base), Some(Ty::Shared(_))) || self.through_shared(base),
            ExprKind::Paren(base) | ExprKind::Field { base, .. } | ExprKind::TupleField { base, .. } |
            ExprKind::Index { base, .. } | ExprKind::Subslice { base, .. } => self.through_shared(base),
            _ => false,
        }
    }

    /// Read a field or element: a `Load` of a Copy component.
    fn exec_read_place(&mut self, e: &ast::Expr) -> Ex {
        let Some(px) = self.exec_place_or_temp(e)? else { return Ok(None) };
        if !self.env.is_copy(&px.ty) {
            let t = self.env.ty_str(&px.ty);
            self.err(codes::MOVE_OUT_OF_PLACE, e.span, format!("cannot move a value of the non-Copy type `{t}` out of a field"));
            return Err(());
        }
        Ok(Some(Val { lo: Lo::Rv(Rvalue::Load(px.place)), ty: px.ty }))
    }

    // -----------------------------------------------------------------------------------------
    // Operators

    fn exec_binary(&mut self, op: BinaryOp, lhs: &ast::Expr, rhs: &ast::Expr, hint: Option<&Ty>, span: Span) -> Ex {
        match op {
            BinaryOp::And | BinaryOp::Or => {
                let Some(a) = self.exec_operand_at(lhs, &Ty::Bool)? else {
                    self.dead(rhs.span);
                    return Err(());
                };
                let r = self.temp(Ty::Bool, span);
                let (rhs_block, rhs_reach, rhs_val) = self.sub_block(|this| -> R<()> {
                    if let Some(b) = this.exec_operand_at(rhs, &Ty::Bool)? {
                        this.emit(StmtKind::Let { dst: r, rv: Rvalue::Use(b) }, rhs.span);
                    }
                    Ok(())
                });
                rhs_val?;
                let short = vec![Stmt {
                    kind: StmtKind::Let { dst: r, rv: Rvalue::Use(Operand::Const(ConstVal::Bool(op == BinaryOp::Or))) },
                    site: Site(0),
                    span,
                }];
                let (then_block, else_block) = if op == BinaryOp::And { (rhs_block, short) } else { (short, rhs_block) };
                let _ = rhs_reach;
                self.emit(StmtKind::If { cond: a, then_block, else_block }, span);
                Ok(op_val(Operand::Copy(r), Ty::Bool))
            }
            BinaryOp::Implies | BinaryOp::Iff => {
                self.err(codes::SPEC_IN_EXEC, span, format!("`{}` exists only in specifications", op.as_str()));
                Err(())
            }
            BinaryOp::Eq | BinaryOp::Ne | BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge => {
                let t = self.exec_synth(lhs).or_else(|| self.exec_synth(rhs));
                let Some((a, ta)) = self.exec_operand(lhs, t.as_ref())? else {
                    self.dead(rhs.span);
                    return Err(());
                };
                let a = if may_write(rhs) { self.freeze(a, &ta, lhs.span) } else { a };
                let Some((b, tb)) = self.exec_operand(rhs, Some(&ta))? else { return Ok(None) };
                let (a, b, t) = if ta == tb {
                    (a, b, ta)
                } else if self.env.is_scalar(&ta) && self.env.is_scalar(&tb) && self.env.strip(&ta) == self.env.strip(&tb) {
                    let (a, t) = self.weaken_op(a, &ta, span);
                    let (b, _) = self.weaken_op(b, &tb, span);
                    (a, b, t)
                } else {
                    let (x, y) = (self.env.ty_str(&ta), self.env.ty_str(&tb));
                    self.err(codes::BAD_OPERANDS, span, format!("cannot compare `{x}` with `{y}` (there are no implicit conversions)"));
                    return Err(());
                };
                let ordered = !matches!(op, BinaryOp::Eq | BinaryOp::Ne);
                let (a, b, t) = if ordered {
                    let (a, t2) = self.weaken_op(a, &t, span);
                    let (b, _) = self.weaken_op(b, &t, span);
                    if !matches!(t2, Ty::Int(_) | Ty::BigInt | Ty::BigUint) {
                        let x = self.env.ty_str(&t);
                        self.err(codes::BAD_OPERANDS, span, format!("ordered comparison of values of type `{x}` (integers only)"));
                        return Err(());
                    }
                    (a, b, t2)
                } else {
                    if !self.env.is_copy(&t) {
                        let x = self.env.ty_str(&t);
                        self.err(codes::EQ_NOT_COPY, span, format!("`{}` in executable code needs operands of a Copy type, not `{x}`", op.as_str()));
                        return Err(());
                    }
                    (a, b, t)
                };
                let _ = t;
                let bop = exec_binop(op).ok_or(())?;
                Ok(Some(Val { lo: Lo::Rv(Rvalue::Binary { op: bop, lhs: a, rhs: b }), ty: Ty::Bool }))
            }
            BinaryOp::Shl | BinaryOp::Shr | BinaryOp::ShlWrap => {
                let h = hint.map(|t| self.env.strip(t)).filter(|t| arithmetic_operand(t, op));
                let t = self.exec_synth(lhs).map(|t| self.env.strip(&t)).or(h);
                let Some((a, ta)) = self.exec_operand(lhs, t.as_ref())? else {
                    self.dead(rhs.span);
                    return Err(());
                };
                let a = if may_write(rhs) { self.freeze(a, &ta, lhs.span) } else { a };
                let (a, ta) = self.weaken_op(a, &ta, span);
                if !arithmetic_operand(&ta, op) {
                    let x = self.env.ty_str(&ta);
                    let note = operator_note(&ta, op);
                    self.err(codes::BAD_OPERANDS, span, format!("cannot shift a value of type `{x}`{note}"));
                    return Err(());
                }
                let Some((b, tb)) = self.exec_operand(rhs, Some(&Ty::Int(IntTy::U32)))? else { return Ok(None) };
                let (b, tb) = self.weaken_op(b, &tb, span);
                if tb != Ty::Int(IntTy::U32) {
                    let y = self.env.ty_str(&tb);
                    self.err(codes::BAD_OPERANDS, rhs.span, format!("a shift amount must have type `u32`, not `{y}`"));
                    return Err(());
                }
                let bop = exec_binop(op).ok_or(())?;
                Ok(Some(Val { lo: Lo::Rv(Rvalue::Binary { op: bop, lhs: a, rhs: b }), ty: ta }))
            }
            _ => {
                let h = hint.map(|t| self.env.strip(t)).filter(|t| arithmetic_operand(t, op));
                let t = self.exec_synth(lhs).or_else(|| self.exec_synth(rhs)).map(|t| self.env.strip(&t)).or(h);
                let Some((a, ta)) = self.exec_operand(lhs, t.as_ref())? else {
                    self.dead(rhs.span);
                    return Err(());
                };
                let a = if may_write(rhs) { self.freeze(a, &ta, lhs.span) } else { a };
                let (a, ta) = self.weaken_op(a, &ta, span);
                let Some((b, tb)) = self.exec_operand(rhs, Some(&ta))? else { return Ok(None) };
                let (b, tb) = self.weaken_op(b, &tb, span);
                if !arithmetic_operand(&ta, op) {
                    let x = self.env.ty_str(&ta);
                    let note = operator_note(&ta, op);
                    self.err(codes::BAD_OPERANDS, span, format!("`{}` is not defined on operands of type `{x}`{note}", op.as_str()));
                    return Err(());
                }
                if ta != tb {
                    let (x, y) = (self.env.ty_str(&ta), self.env.ty_str(&tb));
                    self.err(codes::BAD_OPERANDS, span, format!("the operands of `{}` have different types `{x}` and `{y}` (there are no implicit conversions)", op.as_str()));
                    return Err(());
                }
                let bop = exec_binop(op).ok_or(())?;
                Ok(Some(Val { lo: Lo::Rv(Rvalue::Binary { op: bop, lhs: a, rhs: b }), ty: ta }))
            }
        }
    }

    /// Lower operands left to right; an earlier operand that reads a local lazily is captured
    /// when a later one may write. `Ok(None)` if one never completes (later ones are
    /// unreachable code).
    pub(crate) fn exec_operand_list(&mut self, es: &[(&ast::Expr, Option<Ty>)]) -> R<Option<Vec<(Operand, Ty)>>> {
        let mut out = Vec::new();
        for (k, (e, ty)) in es.iter().enumerate() {
            let r = match ty {
                Some(t) => self.exec_operand_at(e, t)?.map(|o| (o, t.clone())),
                None => self.exec_operand(e, None)?,
            };
            let Some((o, t)) = r else {
                if let Some((next, _)) = es.get(k + 1) {
                    self.dead(next.span);
                    return Err(());
                }
                return Ok(None);
            };
            let o = if es[k + 1..].iter().any(|(x, _)| may_write(x)) { self.freeze(o, &t, e.span) } else { o };
            out.push((o, t));
        }
        Ok(Some(out))
    }

    fn exec_array(&mut self, xs: &[ast::Expr], hint: Option<&Ty>, span: Span) -> Ex {
        if xs.len() > 65535 {
            self.err(codes::BAD_ARRAY_LENGTH, span, format!("an array literal of {} elements; arrays have at most 65535", xs.len()));
            return Err(());
        }
        let et = match hint {
            Some(Ty::Array(t, _)) => Some((**t).clone()),
            _ => xs.iter().find_map(|x| self.exec_synth(x)),
        };
        let et = match et {
            Some(t) => t,
            None if xs.is_empty() => {
                self.err(codes::CANNOT_INFER, span, "cannot infer the element type of an empty array; annotate the binding");
                return Err(());
            }
            None => Ty::Int(IntTy::I32),
        };
        if !self.env.v02() && !self.env.is_scalar(&et) {
            let ts = self.env.ty_str(&et);
            self.err(codes::BAD_TYPE_POSITION, span, format!("array elements must be scalars, not `{ts}`"));
            return Err(());
        }
        let list: Vec<(&ast::Expr, Option<Ty>)> = xs.iter().map(|x| (x, Some(et.clone()))).collect();
        let Some(ops) = self.exec_operand_list(&list)? else { return Ok(None) };
        let n = ops.len() as u32;
        Ok(Some(Val { lo: Lo::Rv(Rvalue::Array(ops.into_iter().map(|(o, _)| o).collect())), ty: Ty::Array(Box::new(et), n) }))
    }

    fn exec_struct(&mut self, s: &ast::StructLit, span: Span) -> Ex {
        if self.env.is_alloc_error(self.cx, &s.path) {
            let ty = self.env.synth_id(crate::env::SynthType::AllocError);
            return self.exec_struct_of(Ty::Struct(ty), s, span);
        }
        // [0.2] `E::V { .. }` for a variant with named fields; `Self { .. }` in an `impl`.
        if self.env.v02() {
            if let Some(prefix) = &s.path.prefix {
                if prefix.name == "Self" || !self.env.is_module(&prefix.name) {
                    let cx = self.cx;
                    let (id, k) = crate::patterns::resolve_variant_path(self.env, cx, Some(prefix), &s.path.name)?;
                    return self.exec_variant_struct(id, k, s, span);
                }
            }
        }
        let def = if self.env.v02() && s.path.prefix.is_none() && s.path.name.name == "Self" {
            match self.env.impl_self_ty(self.cx) {
                Some(t @ (Ty::Struct(_) | Ty::Refined(_))) => return self.exec_struct_of(t, s, span),
                _ => {
                    self.err(codes::UNKNOWN_NAME, s.path.span, "`Self` is not a struct here");
                    return Err(());
                }
            }
        } else {
            self.env.resolve_item(self.cx, &s.path)?
        };
        let t = match def {
            Def::Type(idx) => self.env.type_of_def(idx, s.path.span)?,
            other => {
                let n = self.env.def_name(other);
                self.err(codes::WRONG_KIND, s.path.span, format!("`{n}` is not a struct"));
                return Err(());
            }
        };
        self.exec_struct_of(t, s, span)
    }

    fn exec_struct_of(&mut self, t: Ty, s: &ast::StructLit, span: Span) -> Ex {
        let Ty::Struct(id) = self.env.strip(&t) else {
            let ts = self.env.ty_str(&t);
            self.err(codes::WRONG_KIND, s.path.span, format!("`{ts}` is not a struct"));
            return Err(());
        };
        let fields = self.env.struct_fields(id);
        let mut slots: Vec<Option<usize>> = vec![None; fields.len()];
        let mut list: Vec<(&ast::Expr, Option<Ty>)> = Vec::new();
        for fi in &s.fields {
            let (k, fty) = self.field_proj(&Ty::Struct(id), &fi.name)?;
            if slots[k as usize].is_some() {
                self.err(codes::BAD_STRUCT_LITERAL, fi.name.span, format!("field `{}` is given twice", fi.name.name));
                return Err(());
            }
            slots[k as usize] = Some(list.len());
            list.push((&fi.value, Some(fty)));
        }
        for (k, sl) in slots.iter().enumerate() {
            if sl.is_none() {
                self.err(codes::BAD_STRUCT_LITERAL, span, format!("missing field `{}`", fields[k].name));
                return Err(());
            }
        }
        // Field initializers are evaluated in textual order.
        let Some(ops) = self.exec_operand_list(&list)? else { return Ok(None) };
        let fields_ops = slots.into_iter().map(|sl| ops[sl.unwrap_or(0)].0.clone()).collect();
        let raw = Val { lo: Lo::Rv(Rvalue::Struct { ty: id, fields: fields_ops }), ty: Ty::Struct(id) };
        // Coerce the whole value immediately, before its first use. No source binding
        // ever has the hidden representation type of an invariant struct.
        if t == raw.ty {
            return Ok(Some(raw));
        }
        let op = self.materialize(raw, span);
        Ok(Some(Val { lo: Lo::Rv(Rvalue::Coerce(op)), ty: t }))
    }

    // -----------------------------------------------------------------------------------------
    // Control flow expressions

    pub(crate) fn exec_if(&mut self, i: &ast::IfExpr, hint: Option<&Ty>, pos: Pos2) -> Ex {
        if let Some(p) = &i.let_pattern {
            return self.exec_if_let(i, p, hint, pos);
        }
        let Some(cond) = self.exec_operand_at(&i.cond, &Ty::Bool)? else {
            let empty_then = i.then_block.stmts.is_empty() && i.then_block.tail.is_none();
            if !empty_then || i.else_branch.is_some() {
                self.dead(i.then_block.span);
                return Err(());
            }
            return Ok(None);
        };
        let t = match &i.else_branch {
            None => Ty::Unit,
            Some(els) => match hint {
                Some(h) => h.clone(),
                None => {
                    let a = self.block_synth(&i.then_block);
                    let b = match els {
                        ast::Else::Block(b) => self.block_synth(b),
                        ast::Else::If(x) => {
                            let e = ast::Expr { kind: ExprKind::If((**x).clone()), span: x.span };
                            self.exec_synth(&e)
                        }
                    };
                    a.or(b).unwrap_or(Ty::Int(IntTy::I32))
                }
            },
        };
        let r = if t == Ty::Unit { None } else { Some(self.temp(t.clone(), i.span)) };
        let (then_block, then_reach, a) = self.sub_block(|this| this.exec_branch_block(&i.then_block, &t, r, pos));
        let (else_block, else_reach, b) = self.sub_block(|this| -> R<()> {
            match &i.else_branch {
                None => Ok(()),
                Some(ast::Else::Block(b)) => this.exec_branch_block(b, &t, r, pos),
                Some(ast::Else::If(x)) => {
                    let v = this.exec_if(x, Some(&t), pos)?;
                    if let Some(v) = v {
                        this.finish_branch(v, &t, r, x.span)?;
                    }
                    Ok(())
                }
            }
        });
        a?;
        b?;
        self.emit(StmtKind::If { cond, then_block, else_block }, i.span);
        self.reachable = then_reach || else_reach;
        if !self.reachable {
            return Ok(None);
        }
        Ok(Some(match r {
            Some(r) => Val { lo: Lo::Op(self.copy_or_move(r)), ty: t },
            None => Val { lo: Lo::Op(unit_op()), ty: Ty::Unit },
        }))
    }

    /// The end of a branch of an `if` or `match` expression: bind its value to the result
    /// temporary (or evaluate and drop it for `()`).
    pub(crate) fn finish_branch(&mut self, v: Val, t: &Ty, r: Option<LocalId>, span: Span) -> R<()> {
        let v = self.coerce_val(v, t, span)?;
        match r {
            Some(r) => {
                let rv = Self::rv_of(v);
                self.emit(StmtKind::Let { dst: r, rv }, span);
            }
            None => self.discard(v, span),
        }
        Ok(())
    }

    pub(crate) fn exec_branch_block(&mut self, b: &ast::Block, t: &Ty, r: Option<LocalId>, pos: Pos2) -> R<()> {
        let mark = self.scope_mark();
        let v = self.exec_block(b, Some(t), pos);
        self.scope_reset(mark);
        if let Some(v) = v? {
            let span = b.tail.as_ref().map(|x| x.span).unwrap_or(b.span);
            self.finish_branch(v, t, r, span)?;
        }
        Ok(())
    }

    fn exec_match(&mut self, m: &ast::MatchExpr, hint: Option<&Ty>, span: Span, pos: Pos2) -> Ex {
        let Some((scrut, st)) = self.exec_operand(&m.scrutinee, None)? else {
            if let Some(a) = m.arms.first() {
                self.dead(a.span);
                return Err(());
            }
            return Ok(None);
        };
        let pats: Vec<&ast::Pattern> = m.arms.iter().map(|a| &a.pattern).collect();
        let cx = self.cx;
        let resolved = check_patterns(self.env, cx, &st, &pats, span)?;
        let payload = match self.env.strip(&st) {
            Ty::Option(t) => Some(*t),
            _ => None,
        };
        let t = match hint {
            Some(h) => h.clone(),
            None => m
                .arms
                .iter()
                .find_map(|a| {
                    let mark = self.scope_mark();
                    if let ast::PatternKind::OptionSome(ast::SomeBinding::Name(n)) = &a.pattern.kind {
                        self.bind(&n.name, Var::Synth(payload.clone()));
                    }
                    let r = self.exec_synth(&a.body);
                    self.scope_reset(mark);
                    r
                })
                .unwrap_or(Ty::Int(IntTy::I32)),
        };
        let r = if t == Ty::Unit { None } else { Some(self.temp(t.clone(), span)) };
        let mut arms = Vec::new();
        let mut reach = false;
        let mut failed = false;
        for (a, pat) in m.arms.iter().zip(resolved) {
            let (body, arm_reach, (pattern, res)) = self.sub_block(|this| {
                let mark = this.scope_mark();
                let pattern = match pat {
                    Pat::Wildcard => Pattern::Wildcard,
                    Pat::Some(Some(n)) => {
                        let l = this.add_local(&n.name, payload.clone().unwrap_or(Ty::Bool), false, false, n.span);
                        this.bind(&n.name, Var::Local(l));
                        Pattern::Some(Some(l))
                    }
                    Pat::Some(None) => Pattern::Some(None),
                    Pat::None => Pattern::None,
                    Pat::Variant(i) => Pattern::Variant(i),
                    Pat::Int(v) => Pattern::Int(v.to_string()),
                    Pat::Bool(b) => Pattern::Bool(b),
                };
                let res = (|| -> R<()> {
                    if let Some(v) = this.exec(&a.body, Some(&t), pos)? {
                        this.finish_branch(v, &t, r, a.body.span)?;
                    }
                    Ok(())
                })();
                this.scope_reset(mark);
                (pattern, res)
            });
            if res.is_err() {
                failed = true;
            }
            reach |= arm_reach;
            arms.push(SwitchArm { pattern, body });
        }
        if failed {
            return Err(());
        }
        self.emit(StmtKind::Switch { scrutinee: scrut, arms }, span);
        self.reachable = reach;
        if !reach {
            return Ok(None);
        }
        Ok(Some(match r {
            Some(r) => Val { lo: Lo::Op(self.copy_or_move(r)), ty: t },
            None => Val { lo: Lo::Op(unit_op()), ty: Ty::Unit },
        }))
    }

    /// Evaluate a value for its effects and drop it. A pending operation is still performed (it
    /// may fault); a move still moves.
    pub fn discard(&mut self, v: Val, span: Span) {
        if self.env.v02() {
            let ty = v.ty.clone();
            let o = self.materialize(v, span);
            if let Operand::Move(_) = o {
                // A discarded owner is still moved. In particular a discarded
                // source binding cannot be used again after this statement.
                if let Operand::Move(id) = self.freeze(o, &ty, span) {
                    self.emit(StmtKind::Drop { place: Place::local(id) }, span);
                }
            }
            return;
        }
        match v.lo {
            Lo::Op(Operand::Move(_)) | Lo::Rv(_) => {
                let _ = self.materialize(v, span);
            }
            Lo::Op(_) => {}
        }
    }

    /// Mark the end of each potential owner's lifetime, including temporaries
    /// introduced by lowering. A marker is conditional: drops::elaborate uses
    /// path-specific move information to emit only live affine drops.
    pub(crate) fn end_scope(&mut self, first: usize, keep: Option<LocalId>, span: Span) {
        if !self.reachable || !self.env.v02() {
            return;
        }
        for k in (first..self.locals.len()).rev() {
            let local = &self.locals[k];
            let id = LocalId(k as u32);
            if Some(id) != keep && !local.ghost && !self.env.is_copy(&local.ty) {
                self.emit(StmtKind::Drop { place: Place::local(id) }, span);
            }
        }
    }

    /// The statements of a block, then its tail (the scope is the caller's). The value is the
    /// tail's, or `()`.
    pub fn exec_block(&mut self, b: &ast::Block, hint: Option<&Ty>, pos: Pos2) -> Ex {
        let first = self.locals.len();
        for s in &b.stmts {
            if !self.reachable {
                self.dead(s.span);
                return Err(());
            }
            self.exec_stmt(s)?;
        }
        let value = match &b.tail {
            Some(t) => {
                if !self.reachable {
                    self.dead(t.span);
                    return Err(());
                }
                self.exec(t, hint, pos)
            }
            None => {
                if self.reachable {
                    Ok(op_val(unit_op(), Ty::Unit))
                } else {
                    Ok(None)
                }
            }
        }?;
        let Some(v) = value else { return Ok(None) };
        if !self.env.v02() || self.locals[first..].iter().all(|l| l.ghost || self.env.is_copy(&l.ty)) {
            return Ok(Some(v));
        }
        // Evaluate the entire tail, including any final load, before releasing
        // its operands. Preserve an owned result for the enclosing expression.
        let ty = v.ty.clone();
        let o = self.materialize(v, b.tail.as_ref().map_or(b.span, |t| t.span));
        let keep = if let Operand::Move(id) = o { Some(id) } else { None };
        self.end_scope(first, keep, Span::new(b.span.file, b.span.hi.saturating_sub(1), b.span.hi));
        Ok(op_val(o, ty))
    }

    // -----------------------------------------------------------------------------------------
    // Calls

    fn exec_call(&mut self, c: &ast::Call, hint: Option<&Ty>, span: Span, pos: Pos2) -> Ex {
        if self.env.v02() {
            if let Some(result) = self.concurrency_call(c, hint, span, pos) {
                return result;
            }
        }
        if let Some(i) = self.dispatch_target(c) {
            if let Some(args) = &c.generics {
                self.err(codes::WRONG_TYPE_ARGUMENT_COUNT, args.span, "a function value takes no generic arguments");
                return Err(());
            }
            return self.exec_user_call(i, &self.dispatch_call(c), span, pos);
        }
        if self.env.v02() && c.callee.prefix.is_none() && self.env.lookup_local_ns(self.cx.module, &c.callee.name.name).is_none() {
            if let Some(i) = crate::env::intrinsic_by_name(&c.callee.name.name, true) {
                if matches!(i, Intrinsic::Heap(_) | Intrinsic::Sync(_) | Intrinsic::PrintBytes | Intrinsic::EprintBytes | Intrinsic::Host(_)) {
                    return self.exec_builtin(i, c, hint, span, pos);
                }
            }
        }
        // A turbofish may not be silently discarded by a non-generic constructor or function.
        if let Some(g) = &c.generics {
            if !matches!(self.resolve_value(&c.callee), Ok(ValueDef::Fn(i)) if self.env.fns[i].template()) {
                self.err(codes::WRONG_TYPE_ARGUMENT_COUNT, g.span, "this callee does not take generic arguments");
                return Err(());
            }
        }
        // [0.2] `Ok(..)` and `Err(..)` of the built-in `Result`, unless an item shadows them.
        if self.env.v02() && c.callee.prefix.is_none() && (c.callee.name.name == "Ok" || c.callee.name.name == "Err") && self.env.lookup_local_ns(self.cx.module, &c.callee.name.name).is_none() {
            return self.exec_result_ctor(u32::from(c.callee.name.name == "Err"), c, hint, span);
        }
        let def = self.resolve_value(&c.callee)?;
        match def {
            ValueDef::Variant(id, k) if self.env.v02() => self.exec_variant(id, k, Some(&c.args), span),
            ValueDef::Type(idx) if self.env.v02() => match self.env.type_of_def(idx, c.callee.span)? {
                Ty::Struct(id) => self.exec_tuple_struct(id, c, span),
                t => {
                    let ts = self.env.ty_str(&t);
                    self.err(codes::WRONG_KIND, c.callee.span, format!("`{ts}` is not a function or a tuple struct"));
                    Err(())
                }
            },
            ValueDef::Intrinsic(Intrinsic::Host(op)) => {
                if let Some(arg) = c.args.iter().find(|arg| arg.borrow.is_some() && matches!(&arg.expr.kind, ExprKind::Call(call) if call.is_scratch_bytes())) {
                    self.err(codes::BAD_ARGUMENTS, arg.span, "scratch_bytes requires an ordinary function parameter");
                    return Err(());
                }
                let fid = self.env.optional_id(Intrinsic::Host(op), span);
                let params = op.params().iter().enumerate().map(|(k, kind)| {
                    let (mode, ty) = kind.formal();
                    crate::env::ParamSig { utf8: false, name: format!("arg{k}"), span, ty, mode }
                }).collect();
                let sig = crate::env::FnSig { params, ret: Ty::Int(IntTy::I64), effects: vec![Effect::Io], public: true, test: false };
                self.exec_typed_call(fid, sig, c, span, pos)
            }
            ValueDef::Intrinsic(i) => self.exec_intrinsic(i, c, span),
            ValueDef::Fn(idx) => {
                let concrete = if self.env.fns[idx].template() { self.instance_for_call(idx, c, hint)? } else { idx };
                self.exec_user_call(concrete, c, span, pos)
            }
            ValueDef::SpecFn(_) => {
                self.err(codes::SPEC_IN_EXEC, c.callee.span, format!("`{}` is a spec function and cannot be called from executable code", c.callee.name.name));
                Err(())
            }
            ValueDef::Lemma(_) => {
                self.err(codes::LEMMA_OUTSIDE_PROOF, c.callee.span, format!("`{}` is a lemma: call it in a `proof {{ }}` block", c.callee.name.name));
                Err(())
            }
            _ => {
                self.err(codes::WRONG_KIND, c.callee.span, format!("`{}` is not a function", c.callee.name.name));
                Err(())
            }
        }
    }

    pub(crate) fn charge(&mut self, callee_effects: &[Effect], name: &str, span: Span) -> R<()> {
        let mine = self.fn_effects();
        for e in callee_effects {
            if let Some(lock) = self.lock_call.filter(|_| *e != Effect::Alloc) {
                self.err(codes::LOCK_BODY_EFFECT, lock, format!("a lock callback may only allocate, but `{name}` uses `{}`", e.name()));
                return Err(());
            }
            if !mine.contains(e) {
                self.err(
                    codes::EFFECT_NOT_DECLARED,
                    span,
                    format!("`{name}` uses `{}`, which this function does not declare (add `uses {}`)", e.name(), e.name()),
                );
                return Err(());
            }
            self.charged.insert(*e);
        }
        Ok(())
    }

    fn exec_intrinsic(&mut self, i: Intrinsic, c: &ast::Call, span: Span) -> Ex {
        let name = c.callee.name.name.clone();
        let param = match i {
            Intrinsic::Host(_) => unreachable!("typed host call"),
            Intrinsic::PrintInt => Some(Ty::Int(IntTy::I64)),
            Intrinsic::PrintUint => Some(Ty::Int(IntTy::U64)),
            Intrinsic::PrintBigInt => Some(Ty::BigInt),
            Intrinsic::PrintBigUint => Some(Ty::BigUint),
            Intrinsic::PrintBool => Some(Ty::Bool),
            Intrinsic::PrintStr | Intrinsic::Println | Intrinsic::ReadByte => None,
            // [0.2] Name resolution finds none of these in 0.1 (`intrinsic_by_name`).
            Intrinsic::PrintBytes | Intrinsic::EprintBytes | Intrinsic::Heap(_) | Intrinsic::Sync(_) => {
                self.err(codes::INTERNAL, span, format!("`{name}`: not supported in 0.1"));
                return Err(());
            }
        };
        let want = if matches!(i, Intrinsic::Println | Intrinsic::ReadByte) { 0 } else { 1 };
        if c.args.len() != want {
            self.err(codes::BAD_ARGUMENTS, span, format!("`{name}` takes {want} argument{}, {} given", if want == 1 { "" } else { "s" }, c.args.len()));
            return Err(());
        }
        if let Some(a) = c.args.first() {
            if a.borrow.is_some() {
                self.err(codes::BAD_ARGUMENTS, a.span, format!("`{name}` takes its argument by value"));
                return Err(());
            }
        }
        let args = match (i, param) {
            (Intrinsic::PrintStr, _) => {
                let ExprKind::Str(s) = &c.args[0].expr.kind else {
                    self.err(codes::BAD_ARGUMENTS, c.args[0].span, "`print_str` takes a string literal");
                    return Err(());
                };
                vec![Arg::Value(Operand::Const(ConstVal::Bytes(s.bytes.clone())))]
            }
            (_, Some(t)) => {
                let Some(o) = self.exec_operand_at(&c.args[0].expr, &t)? else { return Ok(None) };
                vec![Arg::Value(o)]
            }
            _ => Vec::new(),
        };
        self.charge(&[Effect::Io], &name, span)?;
        if i == Intrinsic::ReadByte {
            // Append the optional record after user functions to preserve existing Core identities.
            let fid = self.env.optional_id(i, span);
            let ty = i.return_type().expect("read_byte has a fixed result type");
            let dst = self.temp(ty.clone(), span);
            self.emit(StmtKind::Call { dst: Some(dst), callee: Callee::Fn(fid), args, ghost_args: Vec::new() }, span);
            return Ok(op_val(self.copy_or_move(dst), ty));
        }
        let fid = if matches!(i, Intrinsic::PrintBigInt | Intrinsic::PrintBigUint) {
            self.env.optional_id(i, span)
        } else {
            makoto_validate::build::intrinsic_id(i)
        };
        self.emit(StmtKind::Call { dst: None, callee: Callee::Fn(fid), args, ghost_args: Vec::new() }, span);
        Ok(op_val(unit_op(), Ty::Unit))
    }

    fn exec_user_call(&mut self, idx: usize, c: &ast::Call, span: Span, pos: Pos2) -> Ex {
        if let Some(lock) = self.lock_call.filter(|_| self.env.fns[idx].head().1.partial.is_some()) {
            self.err(codes::LOCK_BODY_EFFECT, lock, "a lock callback must be total");
            return Err(());
        }
        let sig = self.env.force_fn_sig(idx)?;
        self.exec_typed_call(crate::env::Env::fn_id(idx), sig, c, span, pos)
    }

    pub(crate) fn exec_typed_call(&mut self, fid: FnId, sig: crate::env::FnSig, c: &ast::Call, span: Span, pos: Pos2) -> Ex {
        let name = c.callee.name.name.clone();
        if sig.params.len() != c.args.len() {
            self.err(
                codes::BAD_ARGUMENTS,
                span,
                format!("`{name}` takes {} arguments (ghost parameters included), {} given", sig.params.len(), c.args.len()),
            );
            return Err(());
        }
        if sig.params.iter().any(|p| p.mode == ParamMode::RefMut) && pos != Pos2::Free {
            self.err(
                codes::MUT_CALL_POSITION,
                span,
                format!("a call that takes a `&mut` argument must be an expression statement or the entire right-hand side of a `let` or an assignment (ch. 01 §6.3)"),
            );
            return Err(());
        }
        let start = self.log.len();
        let mut args = Vec::new();
        let mut ghost_args = Vec::new();
        // The log entries of each ghost argument's mentions, with its parameter's name.
        let mut ghost_mentions: Vec<(std::ops::Range<usize>, String)> = Vec::new();
        let mut failed = false;
        for (k, (a, p)) in c.args.iter().zip(&sig.params).enumerate() {
            if p.utf8 {
                self.require_utf8(&a.expr)?;
            }
            if self.env.v02() && p.mode == ParamMode::Ref && a.borrow != Some(BorrowKind::Mut)
                && (a.borrow == Some(BorrowKind::Shared) || self.str_constant(&a.expr).is_some()) {
                if let Some(index) = self.byte_constant(&a.expr, &p.ty) {
                    args.push(Arg::Const(index as u32));
                    continue;
                }
            }
            match p.mode {
                ParamMode::Value => {
                    if a.borrow.is_some() {
                        self.err(codes::BAD_ARGUMENTS, a.span, format!("parameter `{}` of `{name}` is passed by value; remove the borrow", p.name));
                        failed = true;
                        continue;
                    }
                    let r = self.exec_operand_at(&a.expr, &p.ty);
                    match r {
                        Ok(Some(o)) => {
                            let later_writes = c.args[k + 1..]
                                .iter()
                                .zip(&sig.params[k + 1..])
                                .any(|(x, q)| q.mode == ParamMode::Value && x.borrow.is_none() && may_write(&x.expr));
                            let o = if later_writes { self.freeze(o, &p.ty, a.span) } else { o };
                            args.push(Arg::Value(o));
                        }
                        Ok(None) => {
                            if let Some(next) = c.args.get(k + 1) {
                                self.dead(next.span);
                                return Err(());
                            }
                            return Ok(None);
                        }
                        Err(()) => failed = true,
                    }
                }
                ParamMode::Ref if self.env.v02() && Self::is_literal_arg(&a.expr) && a.borrow != Some(BorrowKind::Mut) => match self.const_loan(&a.expr, &p.ty) {
                    Ok(arg) => args.push(arg),
                    Err(()) => failed = true,
                },
                ParamMode::Ref | ParamMode::RefMut => {
                    let want = if p.mode == ParamMode::Ref { BorrowKind::Shared } else { BorrowKind::Mut };
                    if a.borrow != Some(want) {
                        let w = if want == BorrowKind::Shared { "&" } else { "&mut " };
                        self.err(
                            codes::BAD_ARGUMENTS,
                            a.span,
                            format!("parameter `{}` of `{name}` is a reference: pass `{w}place`", p.name),
                        );
                        failed = true;
                        continue;
                    }
                    match self.exec_borrow(a, want, &p.ty) {
                        Ok(arg) => args.push(arg),
                        Err(()) => failed = true,
                    }
                }
                ParamMode::Ghost => {
                    if a.borrow.is_some() {
                        self.err(codes::BAD_ARGUMENTS, a.span, "a ghost argument is a specification expression, not a borrow");
                        failed = true;
                        continue;
                    }
                    let mark = self.log.len();
                    match self.spec_at(&a.expr, &p.ty, SMode::body()) {
                        Ok(s) => ghost_args.push(s),
                        Err(()) => failed = true,
                    }
                    // A ghost argument is evaluated at call entry, after every value argument:
                    // each local it mentions outside `old(·)` (logged as a read) is treated
                    // like a shared borrow of its root (ch. 01 §4.3 rule 4).
                    for x in &mut self.log[mark..] {
                        if x.kind == Acc::Read {
                            x.kind = Acc::Ghost;
                        }
                    }
                    ghost_mentions.push((mark..self.log.len(), p.name.clone()));
                }
            }
        }
        if failed {
            return Err(());
        }
        self.check_loans(start, span, &ghost_mentions)?;
        self.charge(&sig.effects, &name, span)?;
        let dst = if sig.ret == Ty::Unit { None } else { Some(self.temp(sig.ret.clone(), span)) };
        self.emit(StmtKind::Call { dst, callee: Callee::Fn(fid), args, ghost_args }, span);
        Ok(Some(match dst {
            Some(d) => Val { lo: Lo::Op(self.copy_or_move(d)), ty: sig.ret },
            None => Val { lo: Lo::Op(unit_op()), ty: Ty::Unit },
        }))
    }

    /// `&p` / `&mut p` at a reference parameter of referent type `formal` (ch. 01 §4.3).
    fn exec_borrow(&mut self, a: &ast::Arg, kind: BorrowKind, formal: &Ty) -> R<Arg> {
        if self.env.v02() && !matches!(&a.expr.kind, ExprKind::Call(call) if call.is_scratch_bytes()) {
            return self.exec_borrow_02(a, kind, formal);
        }
        if let ExprKind::Call(call) = &a.expr.kind {
            if call.is_scratch_bytes() {
                if kind != BorrowKind::Mut || *formal != Ty::Slice(Box::new(Ty::Int(IntTy::U8))) {
                    self.err(codes::BAD_ARGUMENTS, a.span, "scratch_bytes requires a mutable byte slice parameter");
                    return Err(());
                }
                let effect = if self.env.v02() { Effect::Alloc } else { Effect::Io };
                self.charge(&[effect], "scratch_bytes", a.span)?;
                let [cap] = call.args.as_slice() else {
                    self.err(codes::BAD_ARGUMENTS, a.span, "scratch_bytes takes a constant byte capacity");
                    return Err(());
                };
                if cap.borrow.is_some() {
                    self.err(codes::BAD_ARGUMENTS, cap.span, "scratch capacity cannot borrow a value");
                    return Err(());
                }
                return self.env.eval_scratch_capacity(self.cx, &cap.expr).map(Arg::Scratch);
            }
        }
        let Some((root, rspan)) = self.place_root(&a.expr) else {
            self.err(codes::NOT_BORROWABLE, a.expr.span, "only a local variable or a reference parameter, followed by field selections, can be borrowed");
            return Err(());
        };
        if self.locals[root.index()].ghost {
            let n = self.local_name(root);
            self.err(codes::SPEC_IN_EXEC, rspan, format!("`{n}` is a ghost variable and cannot be lent"));
            return Err(());
        }
        let Some(px) = self.exec_place(&a.expr)? else { return Err(()) };
        if px.place.proj.iter().any(|p| matches!(p, Proj::Index(_))) {
            self.err(codes::NOT_BORROWABLE, a.expr.span, "not supported in 0.1: borrowing of elements or subslices");
            return Err(());
        }
        let n = self.local_name(root);
        if kind == BorrowKind::Mut {
            match self.mode_of(root) {
                Some(ParamMode::RefMut) => {}
                Some(ParamMode::Ref) => {
                    self.err(codes::BORROW_NOT_WRITABLE, a.span, format!("`{n}` is a shared reference and can only be lent shared (`&{n}`)"));
                    return Err(());
                }
                Some(_) => {
                    self.err(codes::BORROW_NOT_WRITABLE, a.span, format!("`{n}` is a by-value parameter, an immutable binding; move it into a `let mut` to change it"));
                    return Err(());
                }
                None => {
                    if !self.locals[root.index()].mutable {
                        self.err(codes::BORROW_NOT_WRITABLE, a.span, format!("`{n}` is not declared `let mut` and cannot be lent `&mut`"));
                        return Err(());
                    }
                }
            }
        }
        let t = px.ty.clone();
        let array_to_slice = matches!((&t, formal), (Ty::Array(x, _) | Ty::Vec(x), Ty::Slice(y)) if x == y);
        let mut ok = t == *formal || array_to_slice;
        if !ok && kind == BorrowKind::Shared {
            let chain = self.env.refinement_chain(&t);
            ok = chain.iter().skip(1).any(|c| c == formal);
        }
        if !ok {
            let (x, y) = (self.env.ty_str(&t), self.env.ty_str(formal));
            let why = if kind == BorrowKind::Mut { " (a `&mut` referent must have exactly the parameter's referent type, refinements included)" } else { "" };
            self.err(codes::LOAN_TYPE, a.span, format!("a place of type `{x}` is lent where the referent type is `{y}`{why}"));
            return Err(());
        }
        let acc = if kind == BorrowKind::Mut { Acc::Mut } else { Acc::Shared };
        self.log.push(Access { root, kind: acc, span: a.span });
        Ok(if kind == BorrowKind::Mut { Arg::Mut(px.place) } else { Arg::Shared(px.place) })
    }

    /// The loan rules over one argument list, nested sub-expressions included (ch. 01 §4.3
    /// rule 4): a shared borrow — and a local mentioned by a ghost argument outside `old(·)`,
    /// which is treated like one — excludes a write, a move or an exclusive borrow of its
    /// root; an exclusive borrow and a move exclude every other access to their root.
    /// `ghosts` names the parameter of each of this call's ghost arguments by the range of
    /// log entries its mentions occupy.
    fn check_loans(&mut self, start: usize, span: Span, ghosts: &[(std::ops::Range<usize>, String)]) -> R<()> {
        if self.env.v02() {
            return self.check_loans_02(start, span, ghosts);
        }
        let accesses: Vec<Access> = self.log[start..].to_vec();
        let ghost_param = |i: usize| ghosts.iter().find(|(r, _)| r.contains(&(start + i))).map(|(_, n)| n.clone());
        let mut reported = std::collections::BTreeSet::new();
        let mut ok = true;
        for (i, a) in accesses.iter().enumerate() {
            if !matches!(a.kind, Acc::Shared | Acc::Ghost | Acc::Mut | Acc::Move) {
                continue;
            }
            for (j, b) in accesses.iter().enumerate() {
                if i == j || a.root != b.root {
                    continue;
                }
                let conflict = match a.kind {
                    Acc::Shared | Acc::Ghost => matches!(b.kind, Acc::Write | Acc::Move | Acc::Mut),
                    _ => true,
                };
                if conflict && reported.insert(a.root) {
                    let n = self.local_name(a.root);
                    let what = match a.kind {
                        Acc::Shared => "lent shared".to_string(),
                        Acc::Mut => "lent `&mut`".to_string(),
                        Acc::Ghost => match ghost_param(i) {
                            Some(g) => format!("read by the ghost argument for `{g}` (evaluated at call entry, after every value argument)"),
                            None => "read by a ghost argument (evaluated at call entry, after every value argument)".to_string(),
                        },
                        _ => "moved".to_string(),
                    };
                    let other = match b.kind {
                        Acc::Read => "read",
                        Acc::Move => "moved",
                        Acc::Write => "assigned",
                        Acc::Shared => "lent shared",
                        Acc::Mut => "lent `&mut`",
                        Acc::Ghost => "read by a ghost argument",
                    };
                    self.env.push_diag(
                        makoto_base::Diagnostic::error(
                            codes::LOAN_CONFLICT,
                            a.span,
                            format!("`{n}` is {what} here and also {other} in the same argument list (ch. 01 §4.3)"),
                        )
                        .with_label(b.span, format!("`{n}` {other} here"))
                        .with_label(span, "in this call"),
                    );
                    ok = false;
                }
            }
        }
        if ok {
            Ok(())
        } else {
            Err(())
        }
    }

    // -----------------------------------------------------------------------------------------
    // Statements

    pub fn exec_stmt(&mut self, s: &ast::Stmt) -> R<()> {
        let span = s.span;
        match &s.kind {
            AStmt::Let(l) => self.exec_let(l, span),
            AStmt::GhostLet(g) => {
                let ty = match &g.ty {
                    Some(t) => {
                        let ty = self.env.resolve_type(self.cx, t)?;
                        if !self.env.check_formation(&ty, Pos::Spec, t.span) {
                            return Err(());
                        }
                        Some(ty)
                    }
                    None => None,
                };
                let r = match &ty {
                    Some(t) => self.spec_at(&g.init.expr, t, SMode::body()),
                    None => self.spec(&g.init.expr, None, SMode::body()).and_then(|v| match v.ty.clone() {
                        Ty::Slice(et) => self.spec_coerce(v, &Ty::Seq(et), g.init.span()),
                        _ => Ok(v),
                    }),
                };
                match r {
                    Ok(value) => {
                        let l = self.add_local(&g.name.name, value.ty.clone(), true, false, g.name.span);
                        self.emit(StmtKind::Ghost(GhostKind::Let { dst: l, value }), span);
                        self.bind(&g.name.name, Var::Local(l));
                        Ok(())
                    }
                    Err(()) => {
                        self.bind(&g.name.name, Var::Poisoned);
                        Err(())
                    }
                }
            }
            AStmt::Assign(a) => self.exec_assign(a, span),
            AStmt::Expr(x) => {
                let v = self.exec(&x.expr, None, Pos2::Free)?;
                if let Some(v) = v {
                    if !x.semi && v.ty != Ty::Unit {
                        let t = self.env.ty_str(&v.ty);
                        self.err(codes::UNIT_EXPECTED, x.expr.span, format!("this `if`, `match` or block is followed by more statements, so its value must be `()`, not `{t}` (add `;`)"));
                        return Err(());
                    }
                    self.discard(v, x.expr.span);
                }
                Ok(())
            }
            AStmt::While(w) => self.exec_while(w, span),
            AStmt::Return(e) => self.exec_return(e.as_ref(), span),
            AStmt::Assert(a) => {
                let k = self.ghost_assert(a, SMode::body())?;
                self.emit(StmtKind::Ghost(k), span);
                Ok(())
            }
            AStmt::Assume(e) => {
                let prop = self.spec_bool(&e.expr, SMode::body())?;
                self.emit(StmtKind::Ghost(GhostKind::Assume { prop }), span);
                Ok(())
            }
            AStmt::Proof(pb) => {
                let mark = self.scope_mark();
                let r = self.proof_steps_inline(pb, SMode::body());
                self.scope_reset(mark);
                let steps = r?;
                for g in steps {
                    self.emit(StmtKind::Ghost(g.kind), g.span);
                }
                Ok(())
            }
            // [0.2]
            AStmt::Loop(l) if self.env.v02() => self.exec_loop(l, span),
            AStmt::For(f) if self.env.v02() => self.exec_for(f, span),
            AStmt::Break(l) if self.env.v02() => self.exec_jump(l.as_ref(), true, span),
            AStmt::Continue(l) if self.env.v02() => self.exec_jump(l.as_ref(), false, span),
            AStmt::LetPattern(l) if self.env.v02() => self.exec_let_pattern(l, span),
            AStmt::Loop(_) | AStmt::For(_) | AStmt::Break(_) | AStmt::Continue(_) | AStmt::LetPattern(_) => {
                let (code, msg) = crate::node_beyond_0_1(crate::Beyond::Stmt(&s.kind));
                self.err(code, span, msg);
                Err(())
            }
        }
    }

    pub(crate) fn exec_let(&mut self, l: &ast::LetStmt, span: Span) -> R<()> {
        let ann = match &l.ty {
            Some(t) => {
                let ty = self.env.resolve_type(self.cx, t)?;
                if !self.env.check_formation(&ty, Pos::Exec, t.span) {
                    return Err(());
                }
                Some(ty)
            }
            None => None,
        };
        let v = match &ann {
            Some(t) => self.exec_at(&l.init, t, Pos2::Free),
            None => self.exec(&l.init, None, Pos2::Free),
        };
        let v = match v {
            Ok(v) => v,
            Err(()) => {
                self.bind(&l.name.name, Var::Poisoned);
                return Err(());
            }
        };
        let Some(v) = v else {
            self.bind(&l.name.name, Var::Poisoned);
            return Ok(());
        };
        if ann.is_none() && !self.env.check_formation(&v.ty, Pos::Exec, l.init.span) {
            self.bind(&l.name.name, Var::Poisoned);
            return Err(());
        }
        let local = self.add_local(&l.name.name, v.ty.clone(), false, l.mutable.is_some(), l.name.span);
        let rv = Self::rv_of(v);
        self.emit(StmtKind::Let { dst: local, rv }, span);
        self.bind(&l.name.name, Var::Local(local));
        Ok(())
    }

    fn exec_assign(&mut self, a: &ast::AssignStmt, span: Span) -> R<()> {
        let Some((root, rspan)) = self.place_root(&a.place) else {
            if let ExprKind::Path(p) = &a.place.kind {
                if self.lookup(&p.name.name).is_none() {
                    let _ = self.resolve_value(p)?;
                }
            }
            self.err(codes::NOT_WRITABLE, a.place.span, "the left operand of an assignment must be a local variable or a `&mut` parameter, followed by field selections and an index");
            return Err(());
        };
        let n = self.local_name(root);
        if self.locals[root.index()].ghost {
            self.err(codes::SPEC_IN_EXEC, rspan, format!("`{n}` is a ghost variable: ghost variables are immutable"));
            return Err(());
        }
        if self.env.v02() && self.through_shared(&a.place) {
            self.err(codes::WRITE_THROUGH_SHARED, a.place.span, "cannot assign through Shared");
            return Err(());
        }
        let alias = self.base_alias(&a.place);
        match self.mode_of(root) {
            // [0.2] Through an in-place binding: the scrutinee place must be writable.
            _ if alias.is_some() => {
                if !self.place_writable(&a.place) {
                    self.err(codes::NOT_WRITABLE, rspan, "this in-place binding is of a place that is not writable (ch. 01 §8.4)");
                    return Err(());
                }
            }
            Some(ParamMode::RefMut) => {}
            Some(ParamMode::Ref) => {
                self.err(codes::NOT_WRITABLE, rspan, format!("cannot assign through the shared reference parameter `{n}`"));
                return Err(());
            }
            Some(_) => {
                self.err(codes::NOT_WRITABLE, rspan, format!("`{n}` is a by-value parameter, an immutable binding; move it into a `let mut` to change it"));
                return Err(());
            }
            None => {
                if !self.locals[root.index()].mutable {
                    self.err(codes::NOT_WRITABLE, rspan, format!("`{n}` is not declared `let mut` and cannot be assigned"));
                    return Err(());
                }
            }
        }
        // The index operands of the place are evaluated and bounds-checked first.
        let Some(px) = self.exec_place(&a.place)? else {
            self.dead(a.value.span);
            return Err(());
        };
        if px.place.proj.is_empty() && matches!(px.ty, Ty::Slice(_)) {
            self.err(codes::NOT_WRITABLE, a.place.span, format!("a slice referent cannot be assigned as a whole (`{n}` keeps its length); assign its elements"));
            return Err(());
        }
        self.log.push(Access { root, kind: Acc::Write, span: rspan });
        let pt = px.ty.clone();
        match a.op.binary_op() {
            None => {
                let Some(v) = self.exec_at(&a.value, &pt, Pos2::Free)? else { return Ok(()) };
                let src = self.materialize(v, a.value.span);
                self.emit(StmtKind::Assign { place: px.place, src }, span);
            }
            Some(op) => {
                if !self.env.is_copy(&pt) {
                    let t = self.env.ty_str(&pt);
                    self.err(codes::BAD_OPERANDS, a.op_span, format!("`{}` on a value of type `{t}`", a.op.as_str()));
                    return Err(());
                }
                // The old component is loaded once, after the bounds check and before the
                // right-hand side.
                let old = self.temp(pt.clone(), a.place.span);
                self.emit(StmtKind::Let { dst: old, rv: Rvalue::Load(px.place.clone()) }, a.place.span);
                let (old_op, base) = self.weaken_op(Operand::Copy(old), &pt, a.place.span);
                if !arithmetic_operand(&base, op) {
                    let t = self.env.ty_str(&pt);
                    let what = if base.is_big() { "a machine-integer" } else { "an integer" };
                    self.err(codes::BAD_OPERANDS, a.op_span, format!("`{}` needs {what} place, not `{t}`", a.op.as_str()));
                    return Err(());
                }
                let rt = if matches!(op, BinaryOp::Shl | BinaryOp::Shr) { Ty::Int(IntTy::U32) } else { base.clone() };
                // The entire right-hand side of an assignment: a `&mut` call is allowed here.
                let Some(v) = self.exec(&a.value, Some(&rt), Pos2::Free)? else { return Ok(()) };
                let rhs_t = v.ty.clone();
                let rhs = self.materialize(v, a.value.span);
                let (rhs, rhs_t) = self.weaken_op(rhs, &rhs_t, a.value.span);
                if rhs_t != rt {
                    let (x, y) = (self.env.ty_str(&rhs_t), self.env.ty_str(&rt));
                    self.err(codes::BAD_OPERANDS, a.value.span, format!("the right operand of `{}` has type `{x}`, expected `{y}`", a.op.as_str()));
                    return Err(());
                }
                let bop = exec_binop(op).ok_or(())?;
                let v = Val { lo: Lo::Rv(Rvalue::Binary { op: bop, lhs: old_op, rhs }), ty: base };
                let v = self.coerce_val(v, &pt, span)?;
                let src = self.materialize(v, span);
                self.emit(StmtKind::Assign { place: px.place, src }, span);
            }
        }
        Ok(())
    }

    pub(crate) fn exec_while(&mut self, w: &ast::WhileStmt, span: Span) -> R<()> {
        if let Some(p) = &w.let_pattern {
            return self.exec_while_let(w, p, span);
        }
        if self.env.v02() {
            self.invalidate_aliases();
        }
        let mut invariants = Vec::new();
        let mut decreases = Vec::new();
        let mut has_decreases = false;
        let mut failed = false;
        for c in &w.clauses {
            match &c.kind {
                ast::ClauseKind::Invariant(e) => match self.spec_bool(&e.expr, SMode::body()) {
                    Ok(prop) => invariants.push(Clause { prop, origin: ClauseOrigin::Inline, span: c.span }),
                    Err(()) => failed = true,
                },
                ast::ClauseKind::Decreases(es) => {
                    has_decreases = true;
                    for e in es {
                        match self.measure(e, SMode::body()) {
                            Ok(m) => decreases.push(m),
                            Err(()) => failed = true,
                        }
                    }
                }
                _ => {}
            }
        }
        if !has_decreases && !self.is_partial() {
            self.err(codes::LOOP_WITHOUT_DECREASES, span, "every `while` loop must carry a `decreases` measure (ch. 01 §5.3)");
            failed = true;
        }
        self.loops.push(crate::body::LoopCx { label: None, targetable: false, broken: false });
        let (head, head_reach, cond) = self.sub_block(|this| this.exec_operand_at(&w.cond, &Ty::Bool));
        self.loops.pop();
        let cond = cond?;
        self.loops.push(crate::body::LoopCx { label: w.label.as_ref().map(|l| l.name.clone()), targetable: true, broken: false });
        let (cond, body) = match cond {
            None => {
                if !w.body.stmts.is_empty() || w.body.tail.is_some() {
                    self.loops.pop();
                    self.dead(w.body.span);
                    return Err(());
                }
                (Operand::Const(ConstVal::Bool(false)), Vec::new())
            }
            Some(c) => {
                let (body, _reach, r) = self.sub_block(|this| -> R<()> {
                    let mark = this.scope_mark();
                    let v = this.exec_block(&w.body, Some(&Ty::Unit), Pos2::Free);
                    this.scope_reset(mark);
                    if let Some(v) = v? {
                        if v.ty != Ty::Unit {
                            let t = this.env.ty_str(&v.ty);
                            this.err(codes::UNIT_EXPECTED, w.body.span, format!("the body of a `while` loop must have the value `()`, not `{t}`"));
                            return Err(());
                        }
                        this.discard(v, w.body.span);
                    }
                    Ok(())
                });
                if r.is_err() {
                    self.loops.pop();
                    return Err(());
                }
                (c, body)
            }
        };
        let broken = self.loops.pop().is_some_and(|f| f.broken);
        if failed {
            return Err(());
        }
        self.emit(StmtKind::While { head, cond, invariants, decreases, body, unroll: w.unroll }, span);
        self.reachable = head_reach || broken;
        Ok(())
    }

    /// One component of a `decreases` measure: an integer-valued specification, as `int`
    /// (`nat` kept).
    pub fn measure(&mut self, e: &ast::SpecExpr, m: SMode) -> R<Spec> {
        let s = self.spec(&e.expr, Some(&Ty::MathInt), m)?;
        if s.ty == Ty::MathNat {
            return Ok(s);
        }
        self.lift(s, e.span())
    }

    pub(crate) fn exec_return(&mut self, e: Option<&ast::Expr>, span: Span) -> R<()> {
        let ret = self.fn_ret();
        match e {
            Some(e) => {
                if ret == Ty::Unit {
                    let Some(v) = self.exec_at(e, &Ty::Unit, Pos2::Free)? else { return Ok(()) };
                    self.discard(v, e.span);
                    self.emit(StmtKind::Return { value: None }, span);
                } else {
                    let Some(v) = self.exec_at(e, &ret, Pos2::Free)? else { return Ok(()) };
                    let o = self.materialize(v, e.span);
                    self.emit(StmtKind::Return { value: Some(o) }, span);
                }
            }
            None => {
                if ret != Ty::Unit {
                    let t = self.env.ty_str(&ret);
                    self.err(codes::MISSING_RETURN, span, format!("`return;` without a value in a function that returns `{t}`"));
                    return Err(());
                }
                self.emit(StmtKind::Return { value: None }, span);
            }
        }
        self.reachable = false;
        Ok(())
    }

    /// The body of a function: its block, then the value of its tail as an explicit `Return`
    /// (unit fall-through returns `()`; a non-unit function must return on every path).
    pub fn exec_fn_body(&mut self, b: &ast::Block, end_span: Span) -> R<()> {
        let ret = self.fn_ret();
        for s in &b.stmts {
            if !self.reachable {
                self.dead(s.span);
                return Err(());
            }
            self.exec_stmt(s)?;
        }
        match &b.tail {
            Some(t) => {
                if !self.reachable {
                    self.dead(t.span);
                    return Err(());
                }
                let Some(v) = self.exec_at(t, &ret, Pos2::Free)? else { return Ok(()) };
                if ret == Ty::Unit {
                    self.discard(v, t.span);
                    self.emit(StmtKind::Return { value: None }, end_span);
                } else {
                    let o = self.materialize(v, t.span);
                    self.emit(StmtKind::Return { value: Some(o) }, t.span);
                }
                self.reachable = false;
            }
            None => {
                if self.reachable {
                    if ret != Ty::Unit {
                        let ts = self.env.ty_str(&ret);
                        self.err(codes::MISSING_RETURN, end_span, format!("this function returns `{ts}`, but a path reaches the end of its body without a value"));
                        return Err(());
                    }
                    self.emit(StmtKind::Return { value: None }, end_span);
                    self.reachable = false;
                }
            }
        }
        Ok(())
    }
}
