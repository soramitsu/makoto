//! The elaboration context of one item (function, spec function, lemma, refinement predicate,
//! example): its locals table, temporaries, shadow discriminators and bound variables in
//! lowering order (ch. 03 §5), the lexical scope, the block under construction and the access
//! log that the loan rules inspect.

use crate::codes;
use crate::env::{Ctx, Def, Env};
use makoto_base::Span;
use makoto_core::*;
use makoto_syntax::ast;
use std::collections::{BTreeMap, BTreeSet};

/// What a name in scope denotes.
#[derive(Clone, Debug)]
pub(crate) enum Var {
    Local(LocalId),
    Bound(BoundId, Ty),
    /// A binding whose initializer failed to elaborate: uses are silently errors.
    Poisoned,
    /// A binding seen only while synthesizing a type (never lowered).
    Synth(Option<Ty>),
}

/// What kind of item is being elaborated.
#[derive(Clone, Debug)]
pub(crate) enum Kind {
    /// An executable function: its index, result type and declared effects.
    Fn { ret: Ty, effects: Vec<Effect> },
    SpecFn,
    Lemma,
    /// A refinement predicate; `self` has the given type.
    Pred { self_ty: Ty },
    /// An example: closed expressions.
    Example,
}

/// What an access in an argument list does to its root (ch. 01 §4.3 rule 4).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Acc {
    Read,
    Move,
    Write,
    Shared,
    Mut,
    /// A local mentioned by a ghost argument outside `old(·)`: ghost arguments are evaluated
    /// at call entry, after every value argument, so the mention is treated like a shared
    /// borrow of its root (incompatible with a write, a move or an exclusive borrow).
    Ghost,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct Access {
    pub root: LocalId,
    pub kind: Acc,
    pub span: Span,
}

pub(crate) struct ItemCx<'e, 'a> {
    pub env: &'e mut Env<'a>,
    /// Module and file role for name resolution (switches between a contract declaration in
    /// a spec file and the body in the implementation file).
    pub cx: Ctx,
    pub kind: Kind,
    pub locals: Vec<LocalDecl>,
    pub nparams: usize,
    pub modes: Vec<ParamMode>,
    shadows: BTreeMap<String, u32>,
    temps: u32,
    next_bound: u32,
    pub scope: Vec<(String, Var)>,
    /// The block under construction.
    pub cur: Vec<Stmt>,
    /// Whether the end of `cur` is structurally reachable.
    pub reachable: bool,
    pub log: Vec<Access>,
    /// Effects charged by the calls of a function body.
    pub charged: BTreeSet<Effect>,
}

pub(crate) type R<T> = Result<T, ()>;

impl<'e, 'a> ItemCx<'e, 'a> {
    pub fn new(env: &'e mut Env<'a>, cx: Ctx, kind: Kind) -> Self {
        ItemCx {
            env,
            cx,
            kind,
            locals: Vec::new(),
            nparams: 0,
            modes: Vec::new(),
            shadows: BTreeMap::new(),
            temps: 0,
            next_bound: 0,
            scope: Vec::new(),
            cur: Vec::new(),
            reachable: true,
            log: Vec::new(),
            charged: BTreeSet::new(),
        }
    }

    pub fn err(&mut self, code: &str, span: Span, msg: impl Into<String>) {
        self.env.err(code, span, msg);
    }

    // -----------------------------------------------------------------------------------------
    // Locals and binders

    fn source_origin(&mut self, name: &str) -> LocalOrigin {
        let n = self.shadows.entry(name.to_string()).or_insert(0);
        let origin = LocalOrigin::Source { name: name.to_string(), shadow: *n };
        *n += 1;
        origin
    }

    pub fn add_param(&mut self, name: &str, ty: Ty, mode: ParamMode, span: Span) -> LocalId {
        let origin = self.source_origin(name);
        self.locals.push(LocalDecl { origin, ty, ghost: mode == ParamMode::Ghost, mutable: false, span });
        self.nparams += 1;
        self.modes.push(mode);
        let id = LocalId(self.locals.len() as u32 - 1);
        self.scope.push((name.to_string(), Var::Local(id)));
        id
    }

    pub fn add_local(&mut self, name: &str, ty: Ty, ghost: bool, mutable: bool, span: Span) -> LocalId {
        let origin = self.source_origin(name);
        self.locals.push(LocalDecl { origin, ty, ghost, mutable, span });
        LocalId(self.locals.len() as u32 - 1)
    }

    pub fn temp(&mut self, ty: Ty, span: Span) -> LocalId {
        let origin = LocalOrigin::Temp(self.temps);
        self.temps += 1;
        self.locals.push(LocalDecl { origin, ty, ghost: false, mutable: false, span });
        LocalId(self.locals.len() as u32 - 1)
    }

    pub fn binder(&mut self, name: &str, ty: Ty) -> Binder {
        let id = BoundId(self.next_bound);
        self.next_bound += 1;
        Binder { id, name: name.to_string(), ty, range: None }
    }

    pub fn local_ty(&self, l: LocalId) -> Ty {
        self.locals[l.index()].ty.clone()
    }

    pub fn is_temp(&self, l: LocalId) -> bool {
        matches!(self.locals[l.index()].origin, LocalOrigin::Temp(_))
    }

    pub fn mode_of(&self, l: LocalId) -> Option<ParamMode> {
        self.modes.get(l.index()).copied()
    }

    pub fn local_name(&self, l: LocalId) -> String {
        match &self.locals[l.index()].origin {
            LocalOrigin::Source { name, .. } => name.clone(),
            LocalOrigin::Temp(n) => format!("%t{n}"),
        }
    }

    // -----------------------------------------------------------------------------------------
    // Scope

    pub fn lookup(&self, name: &str) -> Option<&Var> {
        self.scope.iter().rev().find(|(n, _)| n == name).map(|(_, v)| v)
    }

    pub fn scope_mark(&self) -> usize {
        self.scope.len()
    }

    pub fn scope_reset(&mut self, mark: usize) {
        self.scope.truncate(mark);
    }

    pub fn bind(&mut self, name: &str, v: Var) {
        self.scope.push((name.to_string(), v));
    }

    // -----------------------------------------------------------------------------------------
    // Emission

    pub fn emit(&mut self, kind: StmtKind, span: Span) {
        self.cur.push(Stmt { kind, site: Site(0), span });
    }

    /// Run `f` on a fresh block (starting reachable) and return the block and whether its end
    /// is reachable. The enclosing block and its reachability are restored.
    pub fn sub_block<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> (Vec<Stmt>, bool, T) {
        let saved = std::mem::take(&mut self.cur);
        let saved_reach = self.reachable;
        self.reachable = true;
        let r = f(self);
        let block = std::mem::replace(&mut self.cur, saved);
        let reach = self.reachable;
        self.reachable = saved_reach;
        (block, reach, r)
    }

    // -----------------------------------------------------------------------------------------
    // Value paths

    /// Resolve a path in value position that is not a local variable.
    pub fn resolve_value(&mut self, p: &ast::Path) -> R<ValueDef> {
        let cx = self.cx;
        resolve_value(self.env, cx, p)
    }
}

/// What a value path denotes (other than a local).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ValueDef {
    Fn(usize),
    Intrinsic(Intrinsic),
    SpecFn(usize),
    Lemma(usize),
    Const(usize),
    Type(usize),
    Variant(TypeId, u32),
}

/// Resolve a value path: `x` (an item, an import or a built-in), `m::x` (an item of module
/// `m`) or `E::V` (a variant of enum `E` in scope).
pub(crate) fn resolve_value(env: &mut Env, cx: Ctx, p: &ast::Path) -> R<ValueDef> {
    if let Some(prefix) = &p.prefix {
        let enum_def = env.lookup_local_ns(cx.module, &prefix.name).filter(|d| matches!(d, Def::Type(_)));
        let is_mod = env.is_module(&prefix.name);
        if is_mod && enum_def.is_some() {
            env.err(codes::AMBIGUOUS_PATH, prefix.span, format!("`{}` names both a module and a type in scope", prefix.name));
            return Err(());
        }
        if !is_mod {
            let tp = ast::Path { prefix: None, name: prefix.clone(), span: prefix.span };
            let def = env.resolve_item(cx, &tp)?;
            let Def::Type(idx) = def else {
                let n = env.def_name(def);
                env.err(codes::WRONG_KIND, prefix.span, format!("`{n}` is not an enum"));
                return Err(());
            };
            let t = env.type_of_def(idx, prefix.span)?;
            let Ty::Enum(id) = t else {
                let n = env.ty_str(&t);
                env.err(codes::WRONG_KIND, prefix.span, format!("`{n}` is not an enum"));
                return Err(());
            };
            let vs = env.enum_variants(id);
            return match vs.iter().position(|v| *v == p.name.name) {
                Some(i) => Ok(ValueDef::Variant(id, i as u32)),
                None => {
                    env.err(codes::UNKNOWN_MEMBER, p.name.span, format!("enum `{}` has no variant `{}`", prefix.name, p.name.name));
                    Err(())
                }
            };
        }
    } else if env.lookup_local_ns(cx.module, &p.name.name).is_none() {
        if let Some(i) = crate::env::intrinsic_by_name(&p.name.name) {
            return Ok(ValueDef::Intrinsic(i));
        }
    }
    Ok(match env.resolve_item(cx, p)? {
        Def::Fn(i) => ValueDef::Fn(i),
        Def::SpecFn(i) => ValueDef::SpecFn(i),
        Def::Lemma(i) => ValueDef::Lemma(i),
        Def::Const(i) => ValueDef::Const(i),
        Def::Type(i) => ValueDef::Type(i),
    })
}

// ---------------------------------------------------------------------------------------------
// Sites (ch. 03 §3.1): dense from 0 in pre-order.

pub(crate) fn number_sites(body: &mut [Stmt]) {
    let mut next = 0u32;
    number_block(body, &mut next);
}

fn number_block(b: &mut [Stmt], next: &mut u32) {
    for s in b.iter_mut() {
        s.site = Site(*next);
        *next += 1;
        match &mut s.kind {
            StmtKind::If { then_block, else_block, .. } => {
                number_block(then_block, next);
                number_block(else_block, next);
            }
            StmtKind::Switch { arms, .. } => {
                for a in arms {
                    number_block(&mut a.body, next);
                }
            }
            StmtKind::While { head, body, .. } => {
                number_block(head, next);
                number_block(body, next);
            }
            StmtKind::Ghost(k) => number_ghost_kind(k, next),
            _ => {}
        }
    }
}

fn number_ghost_kind(k: &mut GhostKind, next: &mut u32) {
    match k {
        GhostKind::AssertBy { steps, .. } | GhostKind::AssertForall { steps, .. } => number_steps(steps, next),
        GhostKind::If { then_steps, else_steps, .. } => {
            number_steps(then_steps, next);
            number_steps(else_steps, next);
        }
        GhostKind::Match { arms, .. } => {
            for a in arms {
                number_steps(&mut a.steps, next);
            }
        }
        _ => {}
    }
}

pub(crate) fn number_steps(steps: &mut [GhostStmt], next: &mut u32) {
    for g in steps.iter_mut() {
        g.site = Site(*next);
        *next += 1;
        number_ghost_kind(&mut g.kind, next);
    }
}

/// Whether an expression may write a local or lend one `&mut` anywhere inside it (a
/// syntactic over-approximation used to decide when an earlier operand that reads a local
/// lazily must be captured first, so that evaluation stays strictly left to right).
pub(crate) fn may_write(e: &ast::Expr) -> bool {
    use ast::ExprKind as K;
    match &e.kind {
        K::Int(_) | K::Bool(_) | K::Str(_) | K::ByteString(_) | K::Unit | K::Path(_) | K::IntBound { .. } | K::OptionNone | K::Unreachable
        | K::Result | K::SelfValue | K::SeqEmpty => false,
        K::Call(c) => c.args.iter().any(|a| a.borrow == Some(ast::BorrowKind::Mut) || may_write(&a.expr)),
        K::Paren(x) | K::OptionSome(x) | K::Old(x) | K::Len(x) => may_write(x),
        K::Array(xs) => xs.iter().any(may_write),
        K::Repeat { elem, len } => may_write(elem) || may_write(len),
        K::StructLit(s) => s.fields.iter().any(|f| may_write(&f.value)),
        K::If(i) => may_write_if(i),
        K::Match(m) => may_write(&m.scrutinee) || m.arms.iter().any(|a| may_write(&a.body)),
        K::Block(b) => may_write_block(b),
        K::Field { base, .. } => may_write(base),
        K::Index { base, index } => may_write(base) || may_write(index),
        K::SeqUpdate { base, index, value } => may_write(base) || may_write(index) || may_write(value),
        K::SeqSubrange { base, lo, hi } => may_write(base) || may_write(lo) || may_write(hi),
        K::SeqPush { base, value } => may_write(base) || may_write(value),
        K::SeqConcat { base, other } => may_write(base) || may_write(other),
        K::Unary { operand, .. } => may_write(operand),
        K::Binary { lhs, rhs, .. } => may_write(lhs) || may_write(rhs),
        K::Chain { first, rest } => may_write(first) || rest.iter().any(|l| may_write(&l.operand)),
        K::Cast { expr, .. } => may_write(expr),
        K::Quant(q) => may_write(&q.body),
        // The 0.2 nodes never reach this front end (they are refused at load); "may write" is
        // the safe answer for them.
        K::Tuple(_)
        | K::TupleField { .. }
        | K::MethodCall(_)
        | K::Try(_)
        | K::Closure(_)
        | K::Deref(_)
        | K::View(_)
        | K::Subslice { .. } => true,
    }
}

fn may_write_if(i: &ast::IfExpr) -> bool {
    may_write(&i.cond)
        || may_write_block(&i.then_block)
        || match &i.else_branch {
            Some(ast::Else::Block(b)) => may_write_block(b),
            Some(ast::Else::If(x)) => may_write_if(x),
            None => false,
        }
}

fn may_write_block(b: &ast::Block) -> bool {
    b.stmts.iter().any(|s| match &s.kind {
        ast::StmtKind::Assign(_) => true,
        ast::StmtKind::Let(l) => may_write(&l.init),
        ast::StmtKind::Expr(x) => may_write(&x.expr),
        ast::StmtKind::While(w) => may_write(&w.cond) || may_write_block(&w.body),
        ast::StmtKind::Return(Some(e)) => may_write(e),
        _ => false,
    }) || b.tail.as_ref().is_some_and(|t| may_write(t))
}
