//! Shimenawa over lowered Core: definite initialization and moves (ch. 01 §3.1) — through
//! branches, joins and loops (a fixpoint at every loop head) — including the locals that
//! specifications inside a body mention and the clauses of loops (ch. 02 §3.1); and the
//! totality rules of the call graphs (ch. 01 §5.3): acyclic apart from direct self-recursion,
//! which needs `decreases`.
//!
//! Core makes every move (`Operand::Move`) and every re-initialization (`Let`, whole `Assign`)
//! explicit and puts each in evaluation order, so the analysis is exact on it. Diagnostics name
//! source locals and point at the statement's source span; a temporary is initialized by
//! construction.

use crate::codes;
use makoto_base::{Diagnostic, Diagnostics, Span};
use makoto_core::*;
use std::collections::BTreeSet;

type Init = Vec<bool>;

fn join(a: Option<Init>, b: Option<Init>) -> Option<Init> {
    match (a, b) {
        (None, x) | (x, None) => x,
        (Some(x), Some(y)) => Some(x.iter().zip(&y).map(|(p, q)| *p && *q).collect()),
    }
}

/// [0.2] The states that leave an enclosing `While` by `break` and that reach its head by
/// `continue`.
#[derive(Default)]
struct LoopFrame {
    breaks: Option<Init>,
    continues: Option<Init>,
}

struct Checker<'f> {
    f: &'f Func,
    quiet: u32,
    /// [0.2] Enclosing loops, innermost last.
    loops: Vec<LoopFrame>,
    reported: BTreeSet<(u32, Span)>,
    diags: Diagnostics,
}

/// The direct sub-expressions of a specification, binder endpoints included.
pub(crate) fn children(e: &Spec) -> Vec<&Spec> {
    let mut out: Vec<&Spec> = Vec::new();
    match &e.kind {
        SpecKind::Local(_)
        | SpecKind::Bound(_)
        | SpecKind::SelfValue
        | SpecKind::Result
        | SpecKind::Int(_)
        | SpecKind::Bool(_)
        | SpecKind::Unit
        | SpecKind::IntMin(_)
        | SpecKind::IntMax(_)
        | SpecKind::SeqEmpty
        | SpecKind::None
        | SpecKind::MapEmpty
        | SpecKind::SetEmpty => {}
        SpecKind::Variant(_, _, xs) => out.extend(xs.iter()),
        SpecKind::Old(a)
        | SpecKind::Lift(a)
        | SpecKind::Coerce(a)
        | SpecKind::Not(a)
        | SpecKind::Neg(a)
        | SpecKind::Field(a, _)
        | SpecKind::View(a)
        | SpecKind::SeqLen(a)
        | SpecKind::Repeat(a, _)
        | SpecKind::Some(a)
        | SpecKind::MapDom(a)
        | SpecKind::SetLen(a)
        | SpecKind::Tag(a)
        | SpecKind::Capacity(a) => out.push(a),
        SpecKind::Binary(_, a, b)
        | SpecKind::SeqIndex(a, b)
        | SpecKind::SeqPush(a, b)
        | SpecKind::SeqConcat(a, b)
        | SpecKind::MapRemove(a, b)
        | SpecKind::MapGet(a, b)
        | SpecKind::SetInsert(a, b)
        | SpecKind::SetRemove(a, b)
        | SpecKind::SetContains(a, b) => {
            out.push(a);
            out.push(b);
        }
        SpecKind::SeqUpdate(a, b, c) | SpecKind::SeqSubrange(a, b, c) | SpecKind::If(a, b, c) | SpecKind::MapInsert(a, b, c) => {
            out.push(a);
            out.push(b);
            out.push(c);
        }
        SpecKind::Machine(_, _, xs) | SpecKind::BigBits(_, xs) | SpecKind::SeqLit(xs) | SpecKind::Call(_, xs) | SpecKind::Struct(_, xs) | SpecKind::Array(xs) => {
            out.extend(xs.iter())
        }
        SpecKind::Match(s, arms) => {
            out.push(s);
            out.extend(arms.iter().map(|a| &a.body));
        }
        SpecKind::Let(_, v, body) => {
            out.push(v);
            out.push(body);
        }
        SpecKind::Forall(bs, body) | SpecKind::Exists(bs, body) => {
            for b in bs {
                if let Some(r) = &b.range {
                    out.push(&r.0);
                    out.push(&r.1);
                }
            }
            out.push(body);
        }
    }
    out
}

/// Locals a specification mentions outside `old(·)` (inside `old` only parameters occur,
/// read in the entry snapshot).
fn mentioned(e: &Spec, out: &mut Vec<LocalId>) {
    match &e.kind {
        SpecKind::Old(_) => {}
        SpecKind::Local(l) => out.push(*l),
        _ => {
            for c in children(e) {
                mentioned(c, out);
            }
        }
    }
}

impl<'f> Checker<'f> {
    fn name(&self, l: LocalId) -> Option<String> {
        match &self.f.locals.get(l.index())?.origin {
            LocalOrigin::Source { name, .. } => Some(name.clone()),
            LocalOrigin::Temp(_) => None,
        }
    }

    fn report(&mut self, code: &str, l: LocalId, span: Span, msg: String) {
        if self.quiet > 0 || !self.reported.insert((l.0, span)) {
            return;
        }
        self.diags.push(Diagnostic::error(code, span, msg));
    }

    fn use_local(&mut self, l: LocalId, st: &Init, span: Span) {
        if !st.get(l.index()).copied().unwrap_or(true) {
            if let Some(n) = self.name(l) {
                self.report(codes::USE_AFTER_MOVE, l, span, format!("use of `{n}`, which was moved on some path to here and not assigned again"));
            }
        }
    }

    fn operand(&mut self, o: &Operand, st: &mut Init, span: Span) {
        match o {
            Operand::Copy(l) => self.use_local(*l, st, span),
            Operand::Move(l) => {
                self.use_local(*l, st, span);
                if let Some(x) = st.get_mut(l.index()) {
                    *x = false;
                }
            }
            Operand::Const(_) => {}
        }
    }

    fn place(&mut self, p: &Place, st: &Init, span: Span) {
        self.use_local(p.local, st, span);
    }

    fn spec(&mut self, e: &Spec, st: &Init, span: Span, code: &str) {
        let mut ls = Vec::new();
        mentioned(e, &mut ls);
        for l in ls {
            if !st.get(l.index()).copied().unwrap_or(true) {
                if let Some(n) = self.name(l) {
                    let msg = if code == codes::CLAUSE_UNINIT {
                        format!("this loop clause mentions `{n}`, which is not definitely initialized before the loop head")
                    } else {
                        format!("this specification mentions `{n}`, which was moved on some path to here")
                    };
                    self.report(code, l, span, msg);
                }
            }
        }
    }

    fn rvalue(&mut self, rv: &Rvalue, st: &mut Init, span: Span) {
        match rv {
            Rvalue::Use(o) | Rvalue::Coerce(o) | Rvalue::Unary { arg: o, .. } | Rvalue::Cast { arg: o, .. } | Rvalue::Some(o) => self.operand(o, st, span),
            Rvalue::Repeat { elem, .. } => self.operand(elem, st, span),
            Rvalue::Binary { lhs, rhs, .. } => {
                self.operand(lhs, st, span);
                self.operand(rhs, st, span);
            }
            Rvalue::Load(p) | Rvalue::Len(p) => self.place(p, st, span),
            Rvalue::Struct { fields: xs, .. } | Rvalue::Array(xs) => {
                for o in xs {
                    self.operand(o, st, span);
                }
            }
            Rvalue::None => {}
            Rvalue::Variant { fields, .. } => {
                for o in fields {
                    self.operand(o, st, span);
                }
            }
            Rvalue::Tag(p) => self.place(p, st, span),
            Rvalue::Unbox(o) | Rvalue::Unpack(o) => self.operand(o, st, span),
        }
    }

    fn block(&mut self, b: &[Stmt], st: Init) -> Option<Init> {
        let mut cur = Some(st);
        for s in b {
            cur = self.stmt(s, cur?);
        }
        cur
    }

    fn set(st: &mut Init, l: LocalId) {
        if let Some(x) = st.get_mut(l.index()) {
            *x = true;
        }
    }

    fn ghost(&mut self, k: &GhostKind, st: &mut Init, span: Span) {
        match k {
            GhostKind::Assert { prop, .. } | GhostKind::Assume { prop } => self.spec(prop, st, span, codes::USE_AFTER_MOVE),
            GhostKind::AssertBy { prop, steps } => {
                self.spec(prop, st, span, codes::USE_AFTER_MOVE);
                let mut inner = st.clone();
                for g in steps {
                    self.ghost(&g.kind, &mut inner, g.span);
                }
            }
            GhostKind::AssertForall { binders, guard, prop, steps } => {
                for b in binders {
                    if let Some(r) = &b.range {
                        self.spec(&r.0, st, span, codes::USE_AFTER_MOVE);
                        self.spec(&r.1, st, span, codes::USE_AFTER_MOVE);
                    }
                }
                if let Some(g) = guard {
                    self.spec(g, st, span, codes::USE_AFTER_MOVE);
                }
                self.spec(prop, st, span, codes::USE_AFTER_MOVE);
                let mut inner = st.clone();
                for g in steps {
                    self.ghost(&g.kind, &mut inner, g.span);
                }
            }
            GhostKind::Let { dst, value } => {
                self.spec(value, st, span, codes::USE_AFTER_MOVE);
                Self::set(st, *dst);
            }
            GhostKind::LemmaCall { args, .. } => {
                for a in args {
                    self.spec(a, st, span, codes::USE_AFTER_MOVE);
                }
            }
            GhostKind::If { cond, then_steps, else_steps } => {
                self.spec(cond, st, span, codes::USE_AFTER_MOVE);
                let mut a = st.clone();
                for g in then_steps {
                    self.ghost(&g.kind, &mut a, g.span);
                }
                let mut b = st.clone();
                for g in else_steps {
                    self.ghost(&g.kind, &mut b, g.span);
                }
                *st = join(Some(a), Some(b)).unwrap_or_default();
            }
            GhostKind::Match { scrutinee, arms } => {
                self.spec(scrutinee, st, span, codes::USE_AFTER_MOVE);
                let mut out: Option<Init> = None;
                for arm in arms {
                    let mut a = st.clone();
                    for g in &arm.steps {
                        self.ghost(&g.kind, &mut a, g.span);
                    }
                    out = join(out, Some(a));
                }
                if let Some(o) = out {
                    *st = o;
                }
            }
        }
    }

    fn stmt(&mut self, s: &Stmt, mut st: Init) -> Option<Init> {
        let span = s.span;
        match &s.kind {
            StmtKind::Let { dst, rv } => {
                self.rvalue(rv, &mut st, span);
                Self::set(&mut st, *dst);
                Some(st)
            }
            StmtKind::BoundsCheck { dst, index, place } => {
                self.operand(index, &mut st, span);
                self.place(place, &st, span);
                Self::set(&mut st, *dst);
                Some(st)
            }
            StmtKind::Assign { place, src } => {
                self.operand(src, &mut st, span);
                if place.proj.is_empty() {
                    Self::set(&mut st, place.local);
                } else {
                    self.place(place, &st, span);
                }
                Some(st)
            }
            StmtKind::Call { dst, args, ghost_args, .. } => {
                let pre = st.clone();
                for g in ghost_args {
                    self.spec(g, &pre, span, codes::USE_AFTER_MOVE);
                }
                for a in args {
                    match a {
                        Arg::Scratch(_) | Arg::Const(_) => {},
                        Arg::Value(o) => self.operand(o, &mut st, span),
                        Arg::Shared(p) | Arg::Mut(p) => self.place(p, &pre, span),
                    }
                }
                if let Some(d) = dst {
                    Self::set(&mut st, *d);
                }
                Some(st)
            }
            StmtKind::If { cond, then_block, else_block } => {
                self.operand(cond, &mut st, span);
                let a = self.block(then_block, st.clone());
                let b = self.block(else_block, st);
                join(a, b)
            }
            StmtKind::Switch { scrutinee, arms } => {
                self.operand(scrutinee, &mut st, span);
                let mut out = None;
                for a in arms {
                    let mut arm = st.clone();
                    match &a.pattern {
                        Pattern::Some(Some(l)) => Self::set(&mut arm, *l),
                        // [0.2] Each present bind local is initialised with its payload field.
                        Pattern::Bind { binds, .. } => {
                            for l in binds.iter().flatten() {
                                Self::set(&mut arm, *l);
                            }
                        }
                        Pattern::Some(None) | Pattern::None | Pattern::Variant(_) | Pattern::Int(_) | Pattern::Bool(_) | Pattern::Wildcard => {}
                    }
                    out = join(out, self.block(&a.body, arm));
                }
                out
            }
            StmtKind::While { head, cond, invariants, decreases, body, .. } => {
                let mut pre = st;
                self.quiet += 1;
                for _ in 0..=self.f.locals.len() + 1 {
                    // [0.2] A `continue` reaches the head like the end of the body.
                    self.loops.push(LoopFrame::default());
                    let end = match self.block(head, pre.clone()) {
                        Some(mut h) => {
                            self.operand(cond, &mut h, span);
                            self.block(body, h)
                        }
                        None => None,
                    };
                    let frame = self.loops.pop().unwrap_or_default();
                    let back = join(end, frame.continues);
                    let next: Init = match back {
                        Some(b) => pre.iter().zip(&b).map(|(x, y)| *x && *y).collect(),
                        None => pre.clone(),
                    };
                    if next == pre {
                        break;
                    }
                    pre = next;
                }
                self.quiet -= 1;
                for c in invariants {
                    self.spec(&c.prop, &pre, c.span, codes::CLAUSE_UNINIT);
                }
                for m in decreases {
                    self.spec(m, &pre, m.span, codes::CLAUSE_UNINIT);
                }
                self.loops.push(LoopFrame::default());
                let exit = match self.block(head, pre) {
                    Some(mut h) => {
                        self.operand(cond, &mut h, span);
                        let _ = self.block(body, h.clone());
                        Some(h)
                    }
                    None => None,
                };
                let frame = self.loops.pop().unwrap_or_default();
                // [0.2] The loop is left when the condition is false or by a `break`.
                join(exit, frame.breaks)
            }
            StmtKind::Return { value } => {
                if let Some(o) = value {
                    self.operand(o, &mut st, span);
                }
                None
            }
            StmtKind::Unreachable => None,
            StmtKind::Ghost(k) => {
                self.ghost(k, &mut st, span);
                Some(st)
            }
            // [0.2] `break` and `continue` end the path here and join the loop's exit or head.
            StmtKind::Break { depth } | StmtKind::Continue { depth } => {
                let is_break = matches!(s.kind, StmtKind::Break { .. });
                let k = self.loops.len().checked_sub(1 + *depth as usize);
                match k.and_then(|k| self.loops.get_mut(k)) {
                    Some(frame) => {
                        let slot = if is_break { &mut frame.breaks } else { &mut frame.continues };
                        *slot = join(slot.take(), Some(st));
                    }
                    None => self.diags.push(Diagnostic::error(codes::INTERNAL, span, format!("`{}` outside a loop of this depth", s.kind.kind_name()))),
                }
                None
            }
            StmtKind::VariantCheck { place, .. } => {
                self.place(place, &st, span);
                Some(st)
            }
            StmtKind::RangeCheck { place, lo, hi, lo_dst, hi_dst } => {
                self.operand(lo, &mut st, span);
                self.operand(hi, &mut st, span);
                self.place(place, &st, span);
                Self::set(&mut st, *lo_dst);
                Self::set(&mut st, *hi_dst);
                Some(st)
            }
            // At this stage a whole-local drop marks the end of a scope.
            // Elaboration later omits it on paths where the owner already moved.
            StmtKind::Drop { place } => {
                if place.proj.is_empty() {
                    if let Some(x) = st.get_mut(place.local.index()) {
                        *x = false;
                    }
                } else {
                    self.place(place, &st, span);
                }
                Some(st)
            }
            StmtKind::Spawn { dst, args, .. } => {
                for o in args {
                    self.operand(o, &mut st, span);
                }
                Self::set(&mut st, *dst);
                Some(st)
            }
            StmtKind::WithLock { dst, mutex, args, .. } => {
                let pre = st.clone();
                self.place(mutex, &pre, span);
                for a in args {
                    match a {
                        Arg::Scratch(_) | Arg::Const(_) => {}
                        Arg::Value(o) => self.operand(o, &mut st, span),
                        Arg::Shared(p) | Arg::Mut(p) => self.place(p, &pre, span),
                    }
                }
                if let Some(d) = dst {
                    Self::set(&mut st, *d);
                }
                Some(st)
            }
        }
    }
}

/// Definite initialization and moves over one lowered function body.
pub(crate) fn check_init(f: &Func) -> Diagnostics {
    let mut c = Checker { f, quiet: 0, loops: Vec::new(), reported: BTreeSet::new(), diags: Diagnostics::new() };
    if let Some(body) = &f.body {
        let mut st = vec![false; f.locals.len()];
        for s in st.iter_mut().take(f.params.len()) {
            *s = true;
        }
        let _ = c.block(body, st);
    }
    c.diags
}

/// The strongly connected components of size two or more, in declaration order.
/// Iterative Tarjan traversal visits each edge once, even for a long call chain.
pub(crate) fn cycles(edges: &[BTreeSet<usize>]) -> Vec<Vec<usize>> {
    let mut out = Vec::new();
    makoto_validate::dependencies::visit_components(edges.len(), |i| edges[i].iter().copied(), |members| {
        // Self-recursion is checked separately.
        if members.len() > 1 {
            let mut component = members.to_vec();
            component.sort_unstable();
            out.push(component);
        }
    });
    out.sort_unstable_by_key(|component| component[0]);
    out
}

#[test]
fn cycles_keep_declaration_order_and_exclude_singletons() {
    // The second component finishes before the first. Later references
    // to either completed component must not reopen it.
    let edges = [
        BTreeSet::from([2, 4]),
        BTreeSet::from([3]),
        BTreeSet::from([2, 4]),
        BTreeSet::from([1]),
        BTreeSet::from([0, 1]),
        BTreeSet::from([0, 1, 5, usize::MAX]),
    ];
    assert_eq!(cycles(&edges), [vec![0, 2, 4], vec![1, 3]]);
}

#[test]
fn a_deep_chain_can_end_in_one_small_cycle() {
    let n = 20_000;
    let mut edges: Vec<_> = (1..n).map(|i| BTreeSet::from([i])).collect();
    edges.push(BTreeSet::from([n - 2]));
    assert_eq!(cycles(&edges), [vec![n - 2, n - 1]]);
}

/// Callees of a function body.
pub(crate) fn fn_callees(f: &Func) -> BTreeSet<usize> {
    let mut out = BTreeSet::new();
    visit_calls(f, &mut |g, _, _| { out.insert(g.index()); });
    out
}

pub(crate) fn visit_calls(f: &Func, visit: &mut impl FnMut(FnId, &[Arg], Span)) {
    fn walk(b: &[Stmt], out: &mut impl FnMut(FnId, &[Arg], Span)) {
        for s in b {
            match &s.kind {
                StmtKind::WithLock { callee, mutex, args, .. } => {
                    let all = std::iter::once(Arg::Shared(mutex.clone())).chain(args.iter().cloned()).collect::<Vec<_>>();
                    out(*callee, &all, s.span);
                }
                StmtKind::Spawn { callee, args, .. } => {
                    let all = args.iter().cloned().map(Arg::Value).collect::<Vec<_>>();
                    out(*callee, &all, s.span);
                }
                StmtKind::Call { callee: Callee::Fn(g), args, .. } => out(*g, args, s.span),
                StmtKind::If { then_block, else_block, .. } => {
                    walk(then_block, out);
                    walk(else_block, out);
                }
                StmtKind::Switch { arms, .. } => {
                    for a in arms {
                        walk(&a.body, out);
                    }
                }
                StmtKind::While { head, body, .. } => {
                    walk(head, out);
                    walk(body, out);
                }
                _ => {}
            }
        }
    }
    if let Some(b) = &f.body {
        walk(b, visit);
    }
}

/// Lemma calls anywhere in ghost steps.
pub(crate) fn lemma_callees(steps: &[GhostStmt]) -> BTreeSet<usize> {
    let mut out = BTreeSet::new();
    fn walk(k: &GhostKind, out: &mut BTreeSet<usize>) {
        match k {
            GhostKind::LemmaCall { lemma, .. } => {
                out.insert(lemma.index());
            }
            GhostKind::AssertBy { steps, .. } | GhostKind::AssertForall { steps, .. } => {
                for s in steps {
                    walk(&s.kind, out);
                }
            }
            GhostKind::If { then_steps, else_steps, .. } => {
                for s in then_steps.iter().chain(else_steps) {
                    walk(&s.kind, out);
                }
            }
            GhostKind::Match { arms, .. } => {
                for a in arms {
                    for s in &a.steps {
                        walk(&s.kind, out);
                    }
                }
            }
            _ => {}
        }
    }
    for s in steps {
        walk(&s.kind, &mut out);
    }
    out
}

/// Spec functions called anywhere in a specification.
pub(crate) fn spec_callees(e: &Spec, out: &mut BTreeSet<usize>) {
    makoto_validate::build::visit_spec(e, &mut |n| {
        if let SpecKind::Call(g, _) = &n.kind {
            out.insert(g.index());
        }
    });
}
