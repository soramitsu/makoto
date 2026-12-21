//! Scoped lock callbacks and owned task callbacks (ch. 01 §8.12).
//! Lift the body into an ordinary function. Check all executable arguments with
//! the usual loan, effect and ownership machinery before emitting WithLock or Spawn.

use crate::body::ItemCx;
use crate::codes;
use crate::env::{Def, Env, SynthType};
use crate::exec::{op_val, Ex, Pos2};
use crate::fn_values::{arg, borrow, captures, ident, item, parameter, reference, value};
use makoto_base::{Diagnostic, Diagnostics, Span};
use makoto_core::*;
use makoto_syntax::ast::{self as a, ExprKind as E, ItemKind as I, StmtKind as S};
use std::collections::BTreeMap;

const LOCK: &str = "{with_lock}";
const SPAWN: &str = "{spawn}";
type Scope = BTreeMap<String, Option<a::Type>>;

/// Infer a directly called function's declared effects and result in the
/// enclosing module. Elaboration subsequently verifies the actual call.
pub(crate) struct Callbacks {
    task_import: bool,
    signatures: BTreeMap<String, (Option<a::Type>, Option<a::Clause>)>,
}

pub(crate) struct Enclosing<'a> {
    context: &'a Callbacks,
    name: &'a str,
    lifted: &'a mut Vec<a::Item>,
    diags: &'a mut Diagnostics,
}

impl Callbacks {
    pub(crate) fn new(file: &a::File) -> Self {
        let mut signatures = BTreeMap::new();
        let mut task_import = false;
        for it in &file.items {
            match &it.kind {
                I::Use(u) if u.module.name == "std" && u.names().iter().any(|n| n.name == "task") => task_import = true,
                I::Fn(f) if f.generics.is_none() => {
                    let uses = f.clauses.iter().find(|c| matches!(c.kind, a::ClauseKind::Uses(_))).cloned();
                    signatures.insert(f.name.name.clone(), (f.ret.clone(), uses));
                }
                _ => {}
            }
        }
        Self { task_import, signatures }
    }

    pub(crate) fn enclosing<'a>(&'a self, name: &'a str, lifted: &'a mut Vec<a::Item>, diags: &'a mut Diagnostics) -> Enclosing<'a> {
        Enclosing {
            context: self,
            name,
            lifted,
            diags,
        }
    }
}

impl Enclosing<'_> {
    fn block(&mut self, b: &mut a::Block, outer: &Scope, k: &mut u32, expected: Option<&a::Type>) {
        let mut locals = outer.clone();
        for s in &mut b.stmts {
            self.statement(s, &locals, k);
            match &s.kind {
                S::Let(l) => {
                    locals.insert(l.name.name.clone(), l.ty.clone());
                }
                S::GhostLet(g) => {
                    locals.insert(g.name.name.clone(), None);
                }
                S::LetPattern(_) => return,
                _ => {}
            }
        }
        if let Some(e) = &mut b.tail {
            self.expression(e, &locals, k, expected);
        }
    }

    pub(crate) fn statement(&mut self, s: &mut a::Stmt, locals: &Scope, k: &mut u32) {
        match &mut s.kind {
            S::Expr(e) => self.expression(&mut e.expr, locals, k, None),
            S::Let(l) => self.expression(&mut l.init, locals, k, l.ty.as_ref()),
            S::Return(Some(e)) => {
                let expected = self.context.signatures.get(self.name).and_then(|(ret, _)| ret.as_ref());
                self.expression(e, locals, k, expected);
            }
            S::While(w) if w.let_pattern.is_none() => self.block(&mut w.body, locals, k, None),
            S::Loop(l) => self.block(&mut l.body, locals, k, None),
            _ => {}
        }
    }

    pub(crate) fn expression(&mut self, e: &mut a::Expr, locals: &Scope, k: &mut u32, expected: Option<&a::Type>) {
        let (receiver, args) = match &mut e.kind {
            E::Match(m) => return self.expression(&mut m.scrutinee, locals, k, None),
            E::Block(b) => return self.block(b, locals, k, expected),
            E::If(i) if i.let_pattern.is_none() => {
                self.block(&mut i.then_block, locals, k, expected);
                if let Some(a::Else::Block(b)) = &mut i.else_branch {
                    self.block(b, locals, k, expected);
                }
                return;
            }
            E::MethodCall(m) if m.method.name == "with_lock" && m.generics.is_none() => (Some(&*m.receiver), &m.args),
            E::Call(c)
                if c.callee.name.name == "spawn"
                    && c.generics.is_none()
                    && c.callee
                        .prefix
                        .as_ref()
                        .is_some_and(|p| p.name == "std::task" || (p.name == "task" && self.context.task_import)) =>
            {
                (None, &c.args)
            }
            _ => return,
        };
        let [a::Arg {
            borrow: None,
            expr: a::Expr { kind: E::Closure(c), span },
            ..
        }] = args.as_slice()
        else {
            return;
        };
        let span = *span;
        let task = receiver.is_none();
        if task && c.is_move.is_none() {
            self.diags.push(Diagnostic::error(
                codes::SPAWN_CAPTURES_BORROW,
                e.span,
                "a spawned callback must own its captures",
            ));
            return;
        }
        if c.params.len() != usize::from(!task) {
            return;
        }
        let Some(fields) = captures(c, locals) else { return };
        if fields.iter().any(|(_, t)| borrow(t).is_some()) {
            if task {
                self.diags.push(Diagnostic::error(
                    codes::SPAWN_CAPTURES_BORROW,
                    e.span,
                    "a spawned callback cannot capture a reference parameter",
                ));
            }
            return;
        }
        let mut params = Vec::new();
        let mut args = Vec::new();
        if let Some(r) = receiver {
            let p = &c.params[0];
            let Some(t) = &p.ty else { return };
            if !matches!(t.kind, a::TypeKind::Ref { mutable: true, .. }) {
                return;
            }
            params.push(parameter(p.name.clone(), t.clone()));
            args.push(arg(r.clone(), Some(a::BorrowKind::Shared)));
        }
        for (name, ty) in fields {
            if c.is_move.is_some() {
                args.push(arg(value(&name), None));
                params.push(parameter(name, ty));
            } else {
                args.push(arg(value(&name), Some(a::BorrowKind::Shared)));
                params.push(parameter(name, reference(ty)));
            }
        }
        let mut ret = c.ret.clone();
        if let E::Path(path) = &c.body.kind {
            if path.prefix.is_none() && ret.is_none() && !c.params.iter().any(|p| p.name.name == path.name.name) {
                ret = locals.get(&path.name.name).cloned().flatten();
            }
        }
        let mut clauses = c.clauses.clone();
        if let E::Call(call) = &c.body.kind {
            if call.callee.prefix.is_none() && !locals.contains_key(&call.callee.name.name) {
                if let Some((ty, uses)) = self.context.signatures.get(&call.callee.name.name) {
                    if ret.is_none() {
                        ret = ty.clone();
                        clauses.extend(uses.iter().cloned());
                    }
                }
            }
        }
        // WithLock returns the callback's value directly. The ordinary
        // function checker still has to type-check the lifted body at this
        // type. Spawn wraps the return value in a task handle.
        if !task && ret.is_none() {
            ret = expected.cloned();
        }
        let name = ident(names::closure_name(self.name, *k), span);
        *k += 1;
        let body = match &c.body.kind {
            E::Block(b) => b.clone(),
            _ => a::Block {
                stmts: Vec::new(),
                tail: Some(c.body.clone()),
                span,
            },
        };
        self.lifted.push(item(
            I::Fn(a::FnItem {
                constant: None,
                partial: None,
                name: name.clone(),
                generics: None,
                self_param: None,
                params,
                ret,
                clauses,
                body: Some(body),
            }),
            span,
        ));
        let prefix = Some(ident(if task { SPAWN } else { LOCK }, span));
        e.kind = E::Call(a::Call {
            callee: a::Path { prefix, name, span },
            generics: None,
            args,
        });
    }
}

impl ItemCx<'_, '_> {
    pub(crate) fn concurrency_call(&mut self, c: &a::Call, hint: Option<&Ty>, span: Span, pos: Pos2) -> Option<Ex> {
        let p = &c.callee.prefix.as_ref()?.name;
        match p.as_str() {
            "Mutex" if c.callee.name.name == "new" && !self.env.is_module(p) && self.env.lookup_local_ns(self.cx.module, p).is_none() => {
                Some(self.exec_builtin(Intrinsic::Sync(SyncOp::MutexNew), c, hint, span, pos))
            }
            LOCK | SPAWN => Some(self.callback_call(c, p == SPAWN, span, pos)),
            _ => None,
        }
    }

    fn callback_call(&mut self, c: &a::Call, task: bool, span: Span, pos: Pos2) -> Ex {
        let Some(Def::Fn(i)) = self.env.lookup_local_ns(self.cx.module, &c.callee.name.name) else {
            self.err(codes::INTERNAL, span, "missing generated callback");
            return Err(());
        };
        let mut sig = self.env.force_fn_sig(i)?;
        let callee = Env::fn_id(i);
        let mut call = c.clone();
        let result = sig.ret.clone();
        if task {
            sig.ret = Ty::Option(Box::new(Ty::Task(Box::new(result.clone()))));
            sig.effects.push(Effect::Alloc);
        } else {
            self.env.lock_callbacks.insert(i, span);
            if sig.effects.iter().any(|x| *x != Effect::Alloc) || self.env.fns[i].head().1.partial.is_some() {
                self.err(codes::LOCK_BODY_EFFECT, span, "a lock callback must be total and may only allocate");
                return Err(());
            }
            let first = &mut sig.params[0];
            first.mode = ParamMode::Ref;
            first.ty = Ty::Mutex(Box::new(first.ty.clone()));
            let r = &mut call.args[0].expr;
            if matches!(self.exec_synth(r), Some(Ty::Shared(_))) {
                r.kind = E::Deref(Box::new(r.clone()));
            }
        }
        sig.effects.push(Effect::Thread);
        let Some(v) = self.exec_typed_call(callee, sig, &call, span, pos)? else {
            return Ok(None);
        };
        let mut stmt = self.cur.pop().expect("successful call elaboration emitted its statement");
        let StmtKind::Call { dst, mut args, .. } = stmt.kind else {
            unreachable!()
        };
        if !task {
            let Arg::Shared(mutex) = args.remove(0) else { unreachable!() };
            stmt.kind = StmtKind::WithLock { dst, mutex, callee, args };
            self.cur.push(stmt);
            return Ok(Some(v));
        }
        let args = args
            .into_iter()
            .map(|a| match a {
                Arg::Value(x) => x,
                _ => unreachable!(),
            })
            .collect();
        let handle = dst.expect("spawn returns an option");
        stmt.kind = StmtKind::Spawn { dst: handle, callee, args };
        self.cur.push(stmt);
        // Core's Option<Task<R>> becomes the source Result<Task<R>, AllocError>.
        // Both branches consume the option. The success arm moves the linear
        // handle exactly once into the returned value.
        let task_ty = Ty::Task(Box::new(result));
        let task = self.temp(task_ty.clone(), span);
        let error = self.env.synth_id(SynthType::AllocError);
        let ret = self.env.result_ty(task_ty, Ty::Struct(error));
        let Ty::Enum(ty) = ret else { unreachable!() };
        let dst = self.temp(ret.clone(), span);
        let (ok, _, ()) = self.sub_block(|this| {
            this.emit(
                StmtKind::Let {
                    dst,
                    rv: Rvalue::Variant {
                        ty,
                        index: 0,
                        fields: vec![Operand::Move(task)],
                    },
                },
                span,
            );
        });
        let (err, _, ()) = self.sub_block(|this| {
            let tmp = this.temp(Ty::Struct(error), span);
            this.emit(
                StmtKind::Let {
                    dst: tmp,
                    rv: Rvalue::Struct {
                        ty: error,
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
                        fields: vec![Operand::Copy(tmp)],
                    },
                },
                span,
            );
        });
        let arms = vec![
            SwitchArm {
                pattern: Pattern::Bind {
                    variant: 1,
                    binds: vec![Some(task)],
                },
                body: ok,
            },
            SwitchArm {
                pattern: Pattern::None,
                body: err,
            },
        ];
        self.emit(
            StmtKind::Switch {
                scrutinee: Operand::Move(handle),
                arms,
            },
            span,
        );
        Ok(op_val(self.copy_or_move(dst), ret))
    }
}

#[cfg(test)]
mod tests {
    use crate::{codes, lower_02};
    use makoto_core::{IntTy, Program, StmtKind, Ty};
    fn checked(src: &str) -> Program {
        let p = lower_02(&[("src/main.mkt", src)]).expect("lower callback");
        makoto_validate::validate(&p).expect("valid callback");
        p
    }
    fn refused(src: &str, code: &str) {
        let e = lower_02(&[("src/main.mkt", src)]).expect_err("must reject");
        assert!(e.iter().any(|d| d.code == code), "{e:?}");
    }
    #[test]
    fn lock_result_uses_the_expected_type_and_checks_the_callback_body() {
        let src = "
            struct Cell { v: u64 }
            fn read() -> u64 uses thread {
                let m = Mutex::new(Cell { v: 0 });
                let n: u64 = m.with_lock(|c: &mut Cell| c.v);
                if n == 0 { return m.with_lock(|c: &mut Cell| c.v); }
                m.with_lock(|c: &mut Cell| c.v)
            }
            fn main() uses thread { let x = read(); }";
        let p = checked(src);
        let closures: Vec<_> = p.fns.iter().filter(|f| f.name.name.starts_with("read::{closure#")).collect();
        assert_eq!(closures.len(), 3);
        assert!(closures.iter().all(|f| f.ret == Ty::Int(IntTy::U64)));
        refused(&src.replace("let n: u64", "let n: u8"), codes::TYPE_MISMATCH);
    }
    #[test]
    fn lock_content_is_a_mutable_parameter_and_captures_are_lent() {
        let p = checked(
            "struct Count { n: u64, }
            fn main() uses thread {
                let m = Mutex::new(Count { n: 0 });
                let n: u64 = 4;
                m.with_lock(|c: &mut Count| { c.n = n; });
            }",
        );
        let main = p.func(p.entry.unwrap());
        assert!(main
            .body
            .as_ref()
            .unwrap()
            .iter()
            .any(|s| matches!(&s.kind, StmtKind::WithLock {args, ..} if args.len() == 1)));
    }
    #[test]
    fn lock_cannot_hide_io() {
        refused(
            "struct Count { n: u64, }
            fn body(c: &mut Count) uses io { println(); }
            fn main() uses thread, io {
                let m = Mutex::new(Count { n: 0 });
                m.with_lock(|c: &mut Count| body(&mut c));
            }",
            codes::LOCK_BODY_EFFECT,
        );
    }
    #[test]
    fn nested_lock_effect_is_attributed_to_the_lock_call() {
        let src = "struct Count { n: u64, }
            fn main() uses thread, net {
                let m = Mutex::new(Count { n: 0 });
                m.with_lock(|c: &mut Count| { let r: i64 = os_shutdown(-1, 2); c.n = 0; });
            }";
        let d = lower_02(&[("src/main.mkt", src)]).unwrap_err();
        assert!(d.iter().any(|d| d.code == codes::LOCK_BODY_EFFECT && d.span.lo as usize == src.find("m.with_lock").unwrap()), "{d:?}");
    }

    #[test]
    fn spawned_callback_must_own_its_captures() {
        refused(
            "use std::task; fn main() uses thread, alloc {
            let n: u64 = 4; let h = task::spawn(|| n);
        }",
            codes::SPAWN_CAPTURES_BORROW,
        );
        refused(
            "use std::task; fn launch(n: &u64) uses thread, alloc {
            let h = task::spawn(move || n);
        } fn main() {}",
            codes::SPAWN_CAPTURES_BORROW,
        );
    }
    #[test]
    fn task_import_requires_an_unambiguous_namespace() {
        let src = "mod task; use std::task; fn main() {}";
        let errors = lower_02(&[("src/main.mkt", src), ("src/task.mkt", "pub fn spawn() {}")]).unwrap_err();
        assert!(errors.iter().any(|e| e.code == codes::AMBIGUOUS_PATH), "{errors:?}");
    }
    #[test]
    fn a_shared_mutex_can_be_initialized_and_locked() {
        let p = checked(
            "struct Count { n: u64, }
            fn main() uses thread, alloc {
                let m: Shared<Mutex<Count>> = match shared_try_new(Mutex::new(Count { n: 0 })) {
                    Some(s) => s, None => { return; }
                };
                m.with_lock(|c: &mut Count| { c.n = 2; });
            }",
        );
        let main = p.func(p.entry.unwrap());
        assert!(main
            .body
            .as_ref()
            .unwrap()
            .iter()
            .any(|s| matches!(&s.kind, StmtKind::WithLock {mutex, ..} if !mutex.proj.is_empty())));
    }
    #[test]
    fn grouped_imports_bring_the_task_namespace_into_scope() {
        checked(
            "use std::{task};
            fn run() {}
            fn main() uses thread, alloc {
                match task::spawn(move || run()) { Ok(t) => task_detach(t), Err(_) => {} }
            }",
        );
    }
    #[test]
    fn spawned_callback_captures_a_value_and_consumes_the_handle() {
        let p = checked(
            "use std::task;
            fn run(n: u64) { let x: u64 = n; }
            fn main() uses thread, alloc {
                let n: u64 = 4;
                match task::spawn(move || run(n)) { Ok(t) => task_detach(t), Err(_) => {} }
            }",
        );
        let main = p.func(p.entry.unwrap());
        assert!(main
            .body
            .as_ref()
            .unwrap()
            .iter()
            .any(|s| matches!(&s.kind, StmtKind::Spawn {args, ..} if args.len() == 1)));
    }
}
