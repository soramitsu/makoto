//! Constant functions execute only in the existing checked constant evaluator. No call,
//! local or loop from here enters Core. Unused bodies and skipped branches are typed in
//! dry mode, without performing writes or checking the domains of unexecuted operations.
use super::*;
use ast::{Arg, BorrowKind, ForIter, ForPatKind, StmtKind, TypeKind};

const STEPS: usize = 1_000_000;
const DEPTH: usize = 32;

pub(super) struct Local {
    pub name: String,
    pub ty: Ty,
    pub value: CValue,
    pub mutable: bool,
}

impl Env<'_> {
    pub(crate) fn check_const_functions(&mut self) -> R<()> {
        for index in 0..self.const_fns.len() {
            let (src, f) = self.const_fns[index];
            let mut ev = ConstEval::new(self, src.ctx());
            ev.dry = 1;
            ev.invoke(index, None, f.name.span)?;
        }
        Ok(())
    }
}

impl<'e, 'a> ConstEval<'e, 'a> {
    pub(super) fn new(env: &'e mut Env<'a>, cx: Ctx) -> Self {
        Self {
            env,
            cx,
            dry: 0,
            locals: vec![],
            in_function: false,
            remaining: STEPS,
        }
    }

    pub(super) fn step(&mut self, span: Span) -> R<()> {
        if self.remaining == 0 {
            self.err(
                codes::CONST_DOMAIN,
                span,
                "constant function evaluation exceeded its step limit",
            );
            return Err(());
        }
        self.remaining -= 1;
        Ok(())
    }

    pub(super) fn local(&self, path: &ast::Path) -> Option<usize> {
        if path.prefix.is_some() {
            return None;
        }
        self.locals.iter().rposition(|x| x.name == path.name.name)
    }

    fn value_ty(&mut self, cx: Ctx, t: &ast::Type) -> R<Ty> {
        let ty = self.env.resolve_type(cx, t)?;
        if !self.env.check_formation(&ty, Pos::Exec, t.span) {
            return Err(());
        }
        if !matches!(
            ty,
            Ty::Unit
                | Ty::Bool
                | Ty::Int(_)
                | Ty::BigInt
                | Ty::BigUint
                | Ty::Array(..)
                | Ty::Struct(_)
                | Ty::Enum(_)
                | Ty::Refined(_)
                | Ty::Option(_)
        ) {
            self.err(
                codes::NOT_CONSTANT,
                t.span,
                "a const fn requires a constant value type",
            );
            return Err(());
        }
        Ok(ty)
    }

    fn enter(&mut self, index: usize, span: Span) -> R<()> {
        if self.env.const_stack.contains(&index) || self.env.const_stack.len() >= DEPTH {
            self.err(
                codes::TYPE_CYCLE,
                span,
                "recursive or too deeply nested const fn call",
            );
            return Err(());
        }
        self.env.const_stack.push(index);
        Ok(())
    }

    fn result_type(&mut self, index: usize) -> R<Ty> {
        let (src, f) = self.env.const_fns[index];
        match &f.ret {
            Some(t) => self.value_ty(src.ctx(), t),
            None => Ok(Ty::Unit),
        }
    }

    pub(super) fn call_type(&mut self, c: &ast::Call) -> Option<Ty> {
        self.env.quiet += 1;
        let result = (|| {
            let Def::ConstFn(i) = self.env.resolve_item(self.cx, &c.callee).ok()? else {
                return None;
            };
            self.enter(i, c.callee.span).ok()?;
            let result = self.result_type(i);
            self.env.const_stack.pop();
            result.ok()
        })();
        self.env.quiet -= 1;
        result
    }

    pub(super) fn call(&mut self, c: &ast::Call, span: Span) -> R<(Ty, CValue)> {
        if !self.env.v02() || c.generics.is_some() || self.local(&c.callee).is_some() {
            self.err(
                codes::NOT_CONSTANT,
                span,
                "calls are not allowed in constant expressions unless they name a const fn in 0.2",
            );
            return Err(());
        }
        let Def::ConstFn(i) = self.env.resolve_item(self.cx, &c.callee)? else {
            self.err(
                codes::NOT_CONSTANT,
                span,
                "only a const fn can be called in a constant expression",
            );
            return Err(());
        };
        self.invoke(i, Some(&c.args), span)
    }

    // Evaluate actual arguments in the caller. Switch to the defining module and an
    // isolated set of locals only for the body. None checks an unused definition.
    fn invoke(&mut self, index: usize, args: Option<&[Arg]>, span: Span) -> R<(Ty, CValue)> {
        let (src, f) = self.env.const_fns[index];
        if args.is_some_and(|a| a.len() != f.params.len()) {
            self.err(
                codes::BAD_ARGUMENTS,
                span,
                format!(
                    "const fn '{}' expects {} arguments",
                    f.name.name,
                    f.params.len()
                ),
            );
            return Err(());
        }
        let mut bindings = Vec::new();
        for (i, param) in f.params.iter().enumerate() {
            if f.params[..i]
                .iter()
                .any(|other| other.name.name == param.name.name)
            {
                self.err(
                    codes::DUPLICATE_DEFINITION,
                    param.span,
                    "duplicate const fn parameter",
                );
                return Err(());
            }
            let (ty, slice, borrow) = match &param.ty.kind {
                TypeKind::SliceRef {
                    mutable: false,
                    elem,
                } => (&**elem, true, true),
                TypeKind::Ref {
                    mutable: false,
                    referent,
                } => (&**referent, false, true),
                TypeKind::Ref { mutable: true, .. } | TypeKind::SliceRef { mutable: true, .. } => {
                    self.err(
                        codes::NOT_CONSTANT,
                        param.span,
                        "a const fn cannot change its arguments",
                    );
                    return Err(());
                }
                _ => (&param.ty, false, false),
            };
            self.enter(index, span)?;
            let ty = self.value_ty(src.ctx(), ty);
            self.env.const_stack.pop();
            let mut ty = ty?;
            let value = if let Some(args) = args {
                let arg = &args[i];
                if arg.borrow == Some(BorrowKind::Mut) || (!borrow && arg.borrow.is_some()) {
                    self.err(
                        codes::BAD_ARGUMENTS,
                        arg.span,
                        "unexpected borrow in a const fn call",
                    );
                    return Err(());
                }
                if slice {
                    // The parameter supplies an element type, while the argument
                    // determines the length, including for an empty literal.
                    let hint = match arg.expr.kind {
                        ExprKind::Array(_) | ExprKind::Repeat { .. } => {
                            Some(Ty::Array(Box::new(ty.clone()), 0))
                        }
                        _ => None,
                    };
                    let (actual, v) = self.eval(&arg.expr, hint.as_ref())?;
                    if !matches!(&actual, Ty::Array(elem, _) if **elem == ty) {
                        self.err(
                            codes::TYPE_MISMATCH,
                            arg.span,
                            "expected an array matching the const fn slice parameter",
                        );
                        return Err(());
                    }
                    ty = actual;
                    v
                } else {
                    self.eval_at(&arg.expr, &ty)?
                }
            } else {
                if slice {
                    ty = Ty::Array(Box::new(ty), 0);
                }
                CValue::Unknown
            };
            bindings.push(Local {
                name: param.name.name.clone(),
                ty,
                value,
                mutable: false,
            });
        }
        self.enter(index, span)?;
        // A global constant forced by this call has its own evaluator. Only the
        // function body and nested blocks in this evaluator can use statements.
        let outer = std::mem::replace(&mut self.in_function, true);
        let caller = std::mem::replace(&mut self.locals, bindings);
        let caller_cx = std::mem::replace(&mut self.cx, src.ctx());
        let result = (|| {
            let ty = self.result_type(index)?;
            let body = f.body.as_ref().ok_or(())?;
            let (from, v) = self.const_block(body, Some(&ty))?;
            let value = self.coerce(v, &from, &ty, body.span)?;
            Ok((ty, value))
        })();
        self.cx = caller_cx;
        self.locals = caller;
        self.in_function = outer;
        self.env.const_stack.pop();
        result
    }

    pub(super) fn const_block(&mut self, b: &ast::Block, expected: Option<&Ty>) -> R<(Ty, CValue)> {
        let start = self.locals.len();
        let result = (|| {
            for stmt in &b.stmts {
                self.step(stmt.span)?;
                match &stmt.kind {
                    StmtKind::Let(l) => {
                        let (ty, value) = if let Some(t) = &l.ty {
                            let ty = self.value_ty(self.cx, t)?;
                            let v = self.eval_at(&l.init, &ty)?;
                            (ty, v)
                        } else {
                            self.eval(&l.init, None)?
                        };
                        self.locals.push(Local {
                            name: l.name.name.clone(),
                            ty,
                            value,
                            mutable: l.mutable.is_some(),
                        });
                    }
                    StmtKind::Assign(a) => self.write_local(a)?,
                    StmtKind::Expr(e) => {
                        if e.semi {
                            self.eval(&e.expr, None)?;
                        } else {
                            self.eval_at(&e.expr, &Ty::Unit)?;
                        }
                    }
                    StmtKind::For(f) => self.range(f, stmt.span)?,
                    _ => {
                        self.err(codes::NOT_CONSTANT, stmt.span, "a const fn supports local bindings, assignments, expressions and bounded for loops. Finish with a tail expression");
                        return Err(());
                    }
                }
            }
            match &b.tail {
                Some(e) => self.eval(e, expected),
                None => Ok((Ty::Unit, CValue::Unit)),
            }
        })();
        self.locals.truncate(start);
        result
    }

    fn range(&mut self, f: &ast::ForStmt, span: Span) -> R<()> {
        let ForIter::Range { lo, hi, inclusive } = &f.iter else {
            self.err(
                codes::NOT_CONSTANT,
                span,
                "a const fn loop needs an integer range",
            );
            return Err(());
        };
        if f.label.is_some() || !f.clauses.is_empty() || matches!(f.pat.kind, ForPatKind::Tuple(_))
        {
            self.err(
                codes::NOT_CONSTANT,
                span,
                "expected a simple const fn loop like 'for i in 0..n'",
            );
            return Err(());
        }
        let ty = self
            .synth(lo)
            .or_else(|| self.synth(hi))
            .unwrap_or(Ty::Int(IntTy::Usize));
        if !matches!(ty, Ty::Int(_)) {
            self.err(
                codes::BAD_OPERANDS,
                span,
                "a constant range needs integer bounds",
            );
            return Err(());
        }
        let lower = self.eval_at(lo, &ty)?;
        let upper = self.eval_at(hi, &ty)?;
        let visit = |ev: &mut Self, value| {
            ev.step(span)?;
            let len = ev.locals.len();
            if let ForPatKind::Name(n) = &f.pat.kind {
                ev.locals.push(Local {
                    name: n.name.clone(),
                    ty: ty.clone(),
                    value,
                    mutable: false,
                });
            }
            let (result, _) = ev.const_block(&f.body, Some(&Ty::Unit))?;
            ev.locals.truncate(len);
            if result != Ty::Unit {
                ev.err(
                    codes::UNIT_EXPECTED,
                    f.body.span,
                    "a const fn loop body must return unit",
                );
                return Err(());
            }
            Ok(())
        };
        if let (CValue::Int(mut i), CValue::Int(end)) = (lower, upper) {
            let stop = if *inclusive { end + 1 } else { end };
            if self.dry == 0 && i < stop {
                while i < stop {
                    visit(self, CValue::Int(i.clone()))?;
                    i += 1;
                }
                return Ok(());
            }
        }
        self.dry += 1;
        let result = visit(self, CValue::Unknown);
        self.dry -= 1;
        result
    }

    fn write_local(&mut self, a: &ast::AssignStmt) -> R<()> {
        let (base, index) = match &a.place.kind {
            ExprKind::Index { base, index } => (&**base, Some(&**index)),
            _ => (&a.place, None),
        };
        let slot = match &base.kind {
            ExprKind::Path(p) => self.local(p),
            _ => None,
        };
        let Some(slot) = slot.filter(|i| self.locals[*i].mutable) else {
            self.err(
                codes::NOT_CONSTANT,
                base.span,
                "only a mutable local or its array elements may change in a const fn",
            );
            return Err(());
        };
        let mut ty = self.locals[slot].ty.clone();
        let at = if let Some(ix) = index {
            let Ty::Array(elem, len) = ty else {
                self.err(codes::BAD_PROJECTION, ix.span, "expected a local array");
                return Err(());
            };
            ty = *elem;
            match self.eval_at(ix, &Ty::Int(IntTy::Usize))? {
                CValue::Int(i) if self.dry == 0 => {
                    let Some(i) = i.to_usize().filter(|n| *n < len as usize) else {
                        self.err(
                            codes::CONST_DOMAIN,
                            ix.span,
                            format!("constant array index {i} is out of bounds for length {len}"),
                        );
                        return Err(());
                    };
                    Some(i)
                }
                _ => None,
            }
        } else {
            None
        };
        let value = if let Some(op) = a.op.binary_op() {
            let base = self.env.strip(&ty);
            if !arithmetic_operand(&base, op) {
                self.err(
                    codes::BAD_OPERANDS,
                    a.op_span,
                    format!("expected a mutable integer for compound assignment{}", operator_note(&base, op)),
                );
                return Err(());
            };
            let left = if self.dry > 0 {
                CValue::Unknown
            } else {
                match (&self.locals[slot].value, at) {
                    (CValue::Array(xs), Some(i)) => xs[i].clone(),
                    (v, _) => v.clone(),
                }
            };
            let expected = if matches!(op, BinaryOp::Shl | BinaryOp::Shr) {
                Ty::Int(IntTy::U32)
            } else {
                base.clone()
            };
            let right = self.eval_at(&a.value, &expected)?;
            let (from, v) = self.int_op(op, base, left, right, a.op_span)?;
            self.coerce(v, &from, &ty, a.op_span)?
        } else {
            self.eval_at(&a.value, &ty)?
        };
        if self.dry == 0 {
            if let Some(i) = at {
                let CValue::Array(xs) = &mut self.locals[slot].value else {
                    return Err(());
                };
                xs[i] = value;
            } else {
                self.locals[slot].value = value;
            }
        }
        Ok(())
    }
}
