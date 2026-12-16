//! [0.2] Built-in owner types and calls. Instantiate a family once per type;
//! its actual arguments still go through ordinary value, loan and effect checking.
use crate::body::ItemCx;
use crate::codes;
use crate::env::{FnSig, ParamSig};
use crate::exec::{Ex, Pos2};
use crate::types::Pos;
use makoto_base::Span;
use makoto_core::*;
use makoto_syntax::ast;

pub(crate) fn owner_type(name: &str, elem: Ty) -> Option<Ty> {
    let e = Box::new(elem);
    Some(match name {
        "Box" => Ty::Box(e),
        "Vec" => Ty::Vec(e),
        "Shared" => Ty::Shared(e),
        "Mutex" => Ty::Mutex(e),
        "Atomic" => Ty::Atomic(e),
        "Task" => Ty::Task(e),
        _ => return None,
    })
}

pub(crate) fn is_owner(name: &str) -> bool {
    matches!(name, "Box" | "Vec" | "Shared" | "Mutex" | "Atomic" | "Task")
}

impl ItemCx<'_, '_> {
    fn infer_builtin(&mut self, i: Intrinsic, c: &ast::Call, hint: Option<&Ty>) -> Option<Ty> {
        use HeapOp::*;
        use SyncOp::*;
        let first = c.args.first().and_then(|a| self.exec_synth(&a.expr));
        match (i, first) {
            (Intrinsic::Heap(VecNew), _) => match hint {
                Some(Ty::Vec(e)) => Some((**e).clone()),
                _ => None,
            },
            (Intrinsic::Heap(MemReplace | MemSwap), t) => t,
            (Intrinsic::Heap(BoxTryNew | SharedTryNew), t) => t.or_else(|| match hint {
                Some(Ty::Option(b)) => match &**b {
                    Ty::Box(e) | Ty::Shared(e) => Some((**e).clone()),
                    _ => None,
                },
                _ => None,
            }),
            (Intrinsic::Sync(MutexNew | AtomicNew), t) => t.or_else(|| match hint {
                Some(Ty::Mutex(e) | Ty::Atomic(e)) => Some((**e).clone()),
                _ => None,
            }),
            (Intrinsic::Heap(VecReverse | SliceSwap), Some(Ty::Slice(e) | Ty::Array(e, _))) => {
                Some(*e)
            }
            (Intrinsic::Heap(SharedClone), Some(Ty::Shared(e))) => Some(*e),
            (Intrinsic::Heap(_), Some(Ty::Vec(e))) => Some(*e),
            (Intrinsic::Sync(_), Some(Ty::Mutex(e) | Ty::Atomic(e) | Ty::Task(e))) => Some(*e),
            _ => None,
        }
    }

    pub(crate) fn exec_builtin(
        &mut self,
        i: Intrinsic,
        c: &ast::Call,
        hint: Option<&Ty>,
        span: Span,
        pos: Pos2,
    ) -> Ex {
        if c.args.iter().any(|a| {
            a.borrow.is_some()
                && matches!(&a.expr.kind, ast::ExprKind::Call(call) if call.is_scratch_bytes())
        }) {
            self.err(
                codes::BAD_ARGUMENTS,
                span,
                "scratch_bytes requires an ordinary function parameter",
            );
            return Err(());
        }
        let arity = match i {
            Intrinsic::Heap(op) => op.type_params(),
            Intrinsic::Sync(op) => op.type_params(),
            _ => 0,
        };
        let mut types = Vec::new();
        if let Some(g) = &c.generics {
            let [ast::GenericArg::Type(t)] = g.args.as_slice() else {
                self.err(
                    codes::WRONG_TYPE_ARGUMENT_COUNT,
                    g.span,
                    format!("expected {arity} type arguments"),
                );
                return Err(());
            };
            if arity != 1 {
                self.err(
                    codes::WRONG_TYPE_ARGUMENT_COUNT,
                    g.span,
                    "this operation takes no type arguments",
                );
                return Err(());
            }
            types.push(self.env.resolve_type(self.cx, t)?);
        } else if arity > 0 {
            let Some(t) = self.infer_builtin(i, c, hint) else {
                self.err(
                    codes::CANNOT_INFER_TYPE_ARGUMENTS,
                    span,
                    format!("cannot infer the type argument of `{}`", c.callee.name.name),
                );
                return Err(());
            };
            types.push(t);
        }
        if let [t] = types.as_slice() {
            if !self.env.check_formation(t, Pos::Exec, span) {
                return Err(());
            }
            match i {
                Intrinsic::Heap(op) if op.requires_copy() && !self.env.is_copy(t) => {
                    self.err(
                        codes::UNSATISFIED_BOUND,
                        span,
                        "this operation requires Copy elements",
                    );
                    return Err(());
                }
                Intrinsic::Sync(op) if op.is_atomic() && self.env.machine_int(t).is_none() => {
                    self.err(
                        codes::NON_INTEGER_ATOMIC,
                        span,
                        "an atomic requires a machine integer or a refinement of one",
                    );
                    return Err(());
                }
                Intrinsic::Sync(SyncOp::AtomicFetchAddWrap) if !matches!(t, Ty::Int(_)) => {
                    self.err(
                        codes::NON_INTEGER_ATOMIC,
                        span,
                        "wrapping atomic addition requires an unrefined machine integer",
                    );
                    return Err(());
                }
                _ => {}
            }
        }
        let (params, ret) = match i {
            Intrinsic::Heap(_) | Intrinsic::Sync(_) => {
                let schema = match i {
                    Intrinsic::Heap(op) => op.signature(&types),
                    Intrinsic::Sync(op) => op.signature(&types),
                    _ => None,
                };
                let Some(s) = schema else {
                    self.err(
                        codes::WRONG_TYPE_ARGUMENT_COUNT,
                        span,
                        "invalid type arguments to built-in operation",
                    );
                    return Err(());
                };
                let params = s
                    .params
                    .into_iter()
                    .map(|p| ParamSig {
                        utf8: false,
                        name: p.name.into(),
                        span,
                        ty: p.ty,
                        mode: p.mode,
                    })
                    .collect();
                (params, s.ret)
            }
            _ => {
                let f = makoto_validate::build::intrinsic_func(i);
                let params = f
                    .params
                    .iter()
                    .map(|p| {
                        let local = &f.locals[p.local.index()];
                        ParamSig {
                            utf8: false,
                            name: format!("arg{}", p.local.index()),
                            span,
                            ty: local.ty.clone(),
                            mode: p.mode,
                        }
                    })
                    .collect();
                (params, f.ret)
            }
        };
        let sig = FnSig {
            params,
            ret,
            effects: i.effect().into_iter().collect(),
            public: true,
            test: false,
        };
        let id = self.env.instance_id(i, types, span);
        self.exec_typed_call(id, sig, c, span, pos)
    }
}

impl ItemCx<'_, '_> {
    /// Route vector methods through ordinary call elaboration so the complete argument
    /// list is checked for aliasing, type, position and effects. Reserve only after
    /// evaluating the receiver and the element exactly once.
    pub(crate) fn vec_method(
        &mut self,
        mc: &ast::MethodCall,
        elem: &Ty,
        span: Span,
        pos: Pos2,
    ) -> Ex {
        use crate::exec::{op_val, unit_op};
        if let Some(g) = &mc.generics {
            self.err(
                codes::WRONG_TYPE_ARGUMENT_COUNT,
                g.span,
                "a vector method has no type arguments",
            );
            return Err(());
        }
        let op = match mc.method.name.as_str() {
            "try_reserve" => HeapOp::VecTryReserve,
            "capacity" => HeapOp::VecCapacity,
            "pop" => HeapOp::VecPop,
            _ => HeapOp::VecPush,
        };
        let borrow = if op == HeapOp::VecCapacity {
            ast::BorrowKind::Shared
        } else {
            ast::BorrowKind::Mut
        };
        let mut args = vec![ast::Arg {
            borrow: Some(borrow),
            expr: (*mc.receiver).clone(),
            span: mc.receiver.span,
        }];
        args.extend(mc.args.iter().cloned());
        let c = ast::Call {
            callee: ast::Path {
                prefix: None,
                name: mc.method.clone(),
                span: mc.method.span,
            },
            generics: None,
            args,
        };
        let Some(v) = self.exec_builtin(Intrinsic::Heap(op), &c, None, span, pos)? else {
            return Ok(None);
        };
        let mut on_success = None;
        let cond = match mc.method.name.as_str() {
            "try_reserve" => self.materialize(v, span),
            "try_push" => {
                self.charge(&[Effect::Alloc], "try_push", span)?;
                // The checked push itself belongs only in the success arm. The argument
                // evaluation and moves stay before reservation, even on allocation failure.
                let mut push = self.cur.pop().expect("a returning push emits its call");
                let StmtKind::Call { args, .. } = &mut push.kind else {
                    unreachable!()
                };
                let Arg::Value(x) = &mut args[1] else {
                    unreachable!()
                };
                *x = self.freeze(x.clone(), elem, mc.args[0].span);
                let dst = self.temp(Ty::Bool, span);
                let reserve = self
                    .env
                    .instance_id(Intrinsic::Heap(HeapOp::VecTryReserve), vec![elem.clone()], span);
                let n = Arg::Value(Operand::Const(ConstVal::int(1, IntTy::Usize)));
                self.emit(
                    StmtKind::Call {
                        dst: Some(dst),
                        callee: Callee::Fn(reserve),
                        args: vec![args[0].clone(), n],
                        ghost_args: Vec::new(),
                    },
                    span,
                );
                on_success = Some(push);
                Operand::Copy(dst)
            }
            _ => return Ok(Some(v)),
        };
        let alloc = self.env.synth_id(crate::env::SynthType::AllocError);
        let result = self.env.result_ty(Ty::Unit, Ty::Struct(alloc));
        let Ty::Enum(ty) = result else { unreachable!() };
        let dst = self.temp(result.clone(), span);
        let (then_block, _, ()) = self.sub_block(|this| {
            if let Some(push) = on_success {
                this.cur.push(push);
            }
            this.emit(
                StmtKind::Let {
                    dst,
                    rv: Rvalue::Variant {
                        ty,
                        index: 0,
                        fields: vec![unit_op()],
                    },
                },
                span,
            );
        });
        let (else_block, _, ()) = self.sub_block(|this| {
            let e = this.temp(Ty::Struct(alloc), span);
            this.emit(
                StmtKind::Let {
                    dst: e,
                    rv: Rvalue::Struct {
                        ty: alloc,
                        fields: Vec::new(),
                    },
                },
                span,
            );
            this.emit(
                StmtKind::Let {
                    dst,
                    rv: Rvalue::Variant {
                        ty,
                        index: 1,
                        fields: vec![Operand::Copy(e)],
                    },
                },
                span,
            );
        });
        self.emit(
            StmtKind::If {
                cond,
                then_block,
                else_block,
            },
            span,
        );
        Ok(op_val(self.copy_or_move(dst), result))
    }
}
