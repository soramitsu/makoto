//! [0.2] Loops (ch. 01 §8.7, ch. 03 §6.2): `loop`, `for` over integer ranges and over
//! borrowed arrays and slices, labels, `break` and `continue`, and `while let`.
//!
//! Every loop lowers to one `While`, so the depth of a `Break`/`Continue` is the number of
//! source loops between it and its target. A `for` loop keeps a hidden counter that the body
//! advances first, so that a `continue` reaches the head with the counter already advanced
//! and the measure decreased:
//!
//! ```text
//! for i in a..b inv I { B }   ⇒   let lo = a; let hi = b; let mut c = lo;
//!                                  while c < hi  invariant lo ≤ c ≤ hi, I[i := c]
//!                                                decreases hi − c
//!                                  { let i = c; c = c + 1; B }
//! ```
//!
//! Inside `B`, `lo ≤ i < hi` holds. The inclusive form keeps a flag instead of computing
//! `hi + 1`, which could overflow.

use crate::body::{Acc, Access, Alias, ItemCx, LoopCx, Var, R};
use crate::codes;
use crate::exec::Pos2;
use crate::matching::Scrut;
use crate::patterns::check_match;
use crate::spec::SMode;
use makoto_base::Span;
use makoto_core::*;
use makoto_syntax::ast::{self, BorrowKind, ExprKind};

fn sp(kind: SpecKind, ty: Ty, span: Span) -> Spec {
    Spec::new(kind, ty, span)
}

fn bx(s: Spec) -> Box<Spec> {
    Box::new(s)
}

impl<'e, 'a> ItemCx<'e, 'a> {
    /// The `invariant` and `decreases` clauses of a loop, with `extra` bound in scope while
    /// they are elaborated. `Err` after reporting.
    pub(crate) fn loop_clauses(&mut self, clauses: &[ast::Clause], extra: &[(String, Var)]) -> R<(Vec<Clause>, Vec<Spec>, bool)> {
        let mark = self.scope_mark();
        for (n, v) in extra {
            self.bind(n, v.clone());
        }
        let mut invariants = Vec::new();
        let mut decreases = Vec::new();
        let mut has_decreases = false;
        let mut failed = false;
        for c in clauses {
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
        self.scope_reset(mark);
        if failed {
            Err(())
        } else {
            Ok((invariants, decreases, has_decreases))
        }
    }

    /// The body of a loop: a block of value `()`, lowered with the loop pushed. Returns the
    /// block and whether a `break` names the loop.
    fn loop_body(&mut self, label: Option<&ast::Label>, prelude: &mut dyn FnMut(&mut Self), body: &ast::Block) -> (Vec<Stmt>, bool, R<()>) {
        self.loops.push(LoopCx { label: label.map(|l| l.name.clone()), targetable: true, broken: false });
        let (block, _reach, r) = self.sub_block(|this| -> R<()> {
            let mark = this.scope_mark();
            prelude(this);
            let v = this.exec_block(body, Some(&Ty::Unit), Pos2::Free);
            this.scope_reset(mark);
            if let Some(v) = v? {
                if v.ty != Ty::Unit {
                    let t = this.env.ty_str(&v.ty);
                    this.err(codes::UNIT_EXPECTED, body.span, format!("the body of a loop must have the value `()`, not `{t}`"));
                    return Err(());
                }
                this.discard(v, body.span);
            }
            Ok(())
        });
        let frame = self.loops.pop();
        (block, frame.is_some_and(|f| f.broken), r)
    }

    /// `'l: loop { … }`: `while true`, left only by `break` (or `return`).
    pub(crate) fn exec_loop(&mut self, l: &ast::LoopStmt, span: Span) -> R<()> {
        let clauses = self.loop_clauses(&l.clauses, &[]);
        let mut failed = clauses.is_err();
        let (invariants, decreases, has_decreases) = clauses.unwrap_or_default();
        if !has_decreases && !failed && !self.is_partial() {
            self.err(
                codes::LOOP_KEYWORD_WITHOUT_DECREASES,
                span,
                "a `loop` in a total function needs a `decreases` measure (only a `partial fn` may omit it, ch. 01 §8.7)",
            );
            failed = true;
        }
        self.invalidate_aliases();
        let (body, broken, r) = self.loop_body(l.label.as_ref(), &mut |_| {}, &l.body);
        if r.is_err() || failed {
            return Err(());
        }
        self.emit(StmtKind::While { head: Vec::new(), cond: Operand::Const(ConstVal::Bool(true)), invariants, decreases, body, unroll: false }, span);
        // Core keeps the false edge of every `While`, so a `loop` without `break` still has an
        // exit edge there, which no path takes. Say so in Core, as the front end already
        // treats what follows as unreachable: otherwise that edge reaches the end of the body
        // with neither `Return` nor `Unreachable` (E0907). Its obligation has the false edge's
        // `true = false` among its facts.
        if !broken {
            self.emit(StmtKind::Unreachable, span);
        }
        self.reachable = broken;
        Ok(())
    }

    /// `break 'l;` / `continue 'l;` (`E0739` outside a loop or for an unknown label).
    pub(crate) fn exec_jump(&mut self, label: Option<&ast::Label>, is_break: bool, span: Span) -> R<()> {
        let what = if is_break { "break" } else { "continue" };
        let target = self.loops.iter().rposition(|f| f.targetable && label.is_none_or_eq(&f.label));
        let Some(k) = target else {
            let msg = match label {
                Some(l) => format!("`{what} '{}` names no enclosing loop", l.name),
                None => format!("`{what}` outside a loop"),
            };
            self.err(codes::BAD_BREAK_TARGET, span, msg);
            return Err(());
        };
        let depth = (self.loops.len() - 1 - k) as u32;
        if is_break {
            self.loops[k].broken = true;
        }
        self.emit(if is_break { StmtKind::Break { depth } } else { StmtKind::Continue { depth } }, span);
        self.reachable = false;
        Ok(())
    }

    /// `while let P = e inv … { B }`: the head evaluates `e` and tests `P`; the body binds
    /// the names of `P` in place and runs `B`.
    pub(crate) fn exec_while_let(&mut self, w: &ast::WhileStmt, pat: &ast::Pattern, span: Span) -> R<()> {
        let clauses = self.loop_clauses(&w.clauses, &[]);
        let mut failed = clauses.is_err();
        let (invariants, decreases, has_decreases) = clauses.unwrap_or_default();
        if !has_decreases && !failed && !self.is_partial() {
            self.err(codes::LOOP_WITHOUT_DECREASES, span, "every `while` loop must carry a `decreases` measure (ch. 01 §5.3)");
            failed = true;
        }
        self.invalidate_aliases();
        self.loops.push(LoopCx { label: None, targetable: false, broken: false });
        let (head, head_reach, r) = self.sub_block(|this| -> R<Option<(Scrut, crate::patterns::Pt, LocalId)>> {
            let Some(sc) = this.eval_scrut(&w.cond)? else { return Ok(None) };
            let st = sc.ty().clone();
            let cx = this.cx;
            let wild = ast::Pattern { kind: ast::PatternKind::Wildcard, span: pat.span };
            let pats = check_match(this.env, cx, &st, &[pat, &wild], pat.span, true)?;
            let m = this.temp(Ty::Bool, pat.span);
            this.test_place(m, &sc, &pats[0], pat.span);
            Ok(Some((sc, pats[0].clone(), m)))
        });
        self.loops.pop();
        let Some((sc, p, m)) = r? else {
            self.dead(w.body.span);
            return Err(());
        };
        let label = w.label.as_ref();
        let (body, broken, r) = self.loop_body(
            label,
            &mut |this| {
                let st = sc.ty().clone();
                this.bind_scrut(&sc, &st, &p, span);
            },
            &w.body,
        );
        if r.is_err() || failed {
            return Err(());
        }
        self.emit(StmtKind::While { head, cond: Operand::Copy(m), invariants, decreases, body, unroll: w.unroll }, span);
        self.reachable = head_reach || broken;
        Ok(())
    }

    /// `for P in … { B }`.
    pub(crate) fn exec_for(&mut self, f: &ast::ForStmt, span: Span) -> R<()> {
        match &f.iter {
            ast::ForIter::Range { lo, hi, inclusive } => self.exec_for_range(f, lo, hi, *inclusive, span),
            ast::ForIter::Borrow { kind, place, span: bspan } => self.exec_for_borrow(f, *kind, place, *bspan, span),
            ast::ForIter::Expr(e) => {
                self.err(
                    codes::BAD_ARGUMENTS,
                    e.span,
                    "not yet supported by this 0.2 front end: `for` over a consumed `Vec` or `enumerate()`; iterate over a range or over `&v`",
                );
                Err(())
            }
        }
    }

    fn for_name(&mut self, f: &ast::ForStmt) -> R<Option<ast::Ident>> {
        match &f.pat.kind {
            ast::ForPatKind::Name(n) => Ok(Some(n.clone())),
            ast::ForPatKind::Wildcard => Ok(None),
            ast::ForPatKind::Tuple(_) => {
                self.err(codes::PATTERN_TYPE_MISMATCH, f.pat.span, "a tuple pattern needs `enumerate()`, which this 0.2 front end does not support yet");
                Err(())
            }
        }
    }

    fn exec_for_range(&mut self, f: &ast::ForStmt, lo: &ast::Expr, hi: &ast::Expr, inclusive: bool, span: Span) -> R<()> {
        let name = self.for_name(f)?;
        // The bounds: one integer type, evaluated once, left to right.
        let hint = self.exec_synth(lo).or_else(|| self.exec_synth(hi)).map(|t| self.env.strip(&t));
        let Some((lo_op, lt)) = self.exec_operand(lo, hint.as_ref())? else {
            self.dead(hi.span);
            return Err(());
        };
        let (lo_op, t) = self.weaken_op(lo_op, &lt, lo.span);
        let Ty::Int(_) = t else {
            let ts = self.env.ty_str(&t);
            self.err(codes::BAD_OPERANDS, lo.span, format!("a `for` range needs machine integers, not `{ts}`"));
            return Err(());
        };
        let lo_t = self.temp(t.clone(), lo.span);
        self.emit(StmtKind::Let { dst: lo_t, rv: Rvalue::Use(lo_op) }, lo.span);
        let Some(v) = self.exec(hi, Some(&t), Pos2::Nested)? else {
            self.dead(f.body.span);
            return Err(());
        };
        let hv = self.materialize(v.clone(), hi.span);
        let (hi_op, ht) = self.weaken_op(hv, &v.ty, hi.span);
        if ht != t {
            let (a, b) = (self.env.ty_str(&t), self.env.ty_str(&ht));
            self.err(codes::BAD_OPERANDS, hi.span, format!("the ends of a `for` range have different types: `{a}` and `{b}`"));
            return Err(());
        }
        let hi_t = self.temp(t.clone(), hi.span);
        self.emit(StmtKind::Let { dst: hi_t, rv: Rvalue::Use(hi_op) }, hi.span);
        let cname = name.as_ref().map(|n| n.name.clone()).unwrap_or_else(|| "for_index".into());
        let c = self.add_local(&cname, t.clone(), false, true, f.pat.span);
        self.emit(StmtKind::Let { dst: c, rv: Rvalue::Use(Operand::Copy(lo_t)) }, f.pat.span);
        let more = if inclusive {
            let m = self.add_local("for_more", Ty::Bool, false, true, f.pat.span);
            let tm = self.temp(Ty::Bool, f.pat.span);
            self.emit(StmtKind::Let { dst: tm, rv: Rvalue::Binary { op: BinOp::Le, lhs: Operand::Copy(lo_t), rhs: Operand::Copy(hi_t) } }, f.pat.span);
            self.emit(StmtKind::Let { dst: m, rv: Rvalue::Use(Operand::Copy(tm)) }, f.pat.span);
            Some(m)
        } else {
            None
        };
        // Clauses: the user's (with the loop variable denoting the counter), then the range
        // invariant; the measure is the user's or `hi − c` (plus the flag, inclusive).
        let extra: Vec<(String, Var)> = name.iter().map(|n| (n.name.clone(), Var::Local(c))).collect();
        let clauses = self.loop_clauses(&f.clauses, &extra);
        let failed = clauses.is_err();
        let (mut invariants, mut decreases, has_decreases) = clauses.unwrap_or_default();
        let int = |l: LocalId, ty: &Ty| sp(SpecKind::Lift(bx(sp(SpecKind::Local(l), ty.clone(), span))), Ty::MathInt, span);
        let le = |a: Spec, b: Spec| sp(SpecKind::Binary(SpecBinOp::Le, bx(a), bx(b)), Ty::Bool, span);
        let and = |a: Spec, b: Spec| sp(SpecKind::Binary(SpecBinOp::And, bx(a), bx(b)), Ty::Bool, span);
        let range = match more {
            None => and(le(int(lo_t, &t), int(c, &t)), le(int(c, &t), int(hi_t, &t))),
            Some(m) => {
                let flag = sp(SpecKind::Local(m), Ty::Bool, span);
                let inside = le(int(c, &t), int(hi_t, &t));
                and(le(int(lo_t, &t), int(c, &t)), sp(SpecKind::Binary(SpecBinOp::Implies, bx(flag), bx(inside)), Ty::Bool, span))
            }
        };
        invariants.insert(0, Clause { prop: range, origin: ClauseOrigin::Inline, span: f.pat.span });
        if !has_decreases {
            let diff = sp(SpecKind::Binary(SpecBinOp::Sub, bx(int(hi_t, &t)), bx(int(c, &t))), Ty::MathInt, span);
            let m = match more {
                None => diff,
                Some(m) => {
                    let flag = sp(SpecKind::Local(m), Ty::Bool, span);
                    let one = sp(SpecKind::Binary(SpecBinOp::Add, bx(diff), bx(sp(SpecKind::Int("1".into()), Ty::MathInt, span))), Ty::MathInt, span);
                    sp(SpecKind::If(bx(flag), bx(one), bx(sp(SpecKind::Int("0".into()), Ty::MathInt, span))), Ty::MathInt, span)
                }
            };
            decreases.push(m);
        }
        self.invalidate_aliases();
        // Head: the test.
        let (head, _, cond) = self.sub_block(|this| match more {
            None => {
                let k = this.temp(Ty::Bool, span);
                this.emit(StmtKind::Let { dst: k, rv: Rvalue::Binary { op: BinOp::Lt, lhs: Operand::Copy(c), rhs: Operand::Copy(hi_t) } }, span);
                Operand::Copy(k)
            }
            Some(m) => {
                let k = this.temp(Ty::Bool, span);
                this.emit(StmtKind::Let { dst: k, rv: Rvalue::Use(Operand::Copy(m)) }, span);
                Operand::Copy(k)
            }
        });
        // Body: bind the iteration's value, advance the counter, then the user's body.
        let t2 = t.clone();
        let (body, broken, r) = self.loop_body(
            f.label.as_ref(),
            &mut |this| {
                if let Some(n) = &name {
                    let i = this.add_local(&n.name, t2.clone(), false, false, n.span);
                    this.emit(StmtKind::Let { dst: i, rv: Rvalue::Use(Operand::Copy(c)) }, n.span);
                    this.bind(&n.name, Var::Local(i));
                }
                let one = Operand::Const(ConstVal::int(1, match t2 { Ty::Int(it) => it, _ => IntTy::Usize }));
                match more {
                    None => this.advance(c, &t2, one, span),
                    Some(m) => {
                        let k = this.temp(Ty::Bool, span);
                        this.emit(StmtKind::Let { dst: k, rv: Rvalue::Binary { op: BinOp::Lt, lhs: Operand::Copy(c), rhs: Operand::Copy(hi_t) } }, span);
                        let (then_block, _, ()) = this.sub_block(|x| x.advance(c, &t2, one, span));
                        let (else_block, _, ()) = this.sub_block(|x| x.emit(StmtKind::Assign { place: Place::local(m), src: Operand::Const(ConstVal::Bool(false)) }, span));
                        this.emit(StmtKind::If { cond: Operand::Copy(k), then_block, else_block }, span);
                    }
                }
            },
            &f.body,
        );
        if r.is_err() || failed {
            return Err(());
        }
        self.emit(StmtKind::While { head, cond, invariants, decreases, body, unroll: false }, span);
        // A `for` loop always may exit through its condition.
        let _ = broken;
        self.reachable = true;
        Ok(())
    }

    /// `c = c + one` (checked; the loop test bounds `c`).
    fn advance(&mut self, c: LocalId, t: &Ty, one: Operand, span: Span) {
        let n = self.temp(t.clone(), span);
        self.emit(StmtKind::Let { dst: n, rv: Rvalue::Binary { op: BinOp::Add, lhs: Operand::Copy(c), rhs: one } }, span);
        self.emit(StmtKind::Assign { place: Place::local(c), src: Operand::Copy(n) }, span);
    }

    /// `for x in &v` / `&mut v` over an array or slice: an index loop; `x` is an in-place
    /// binding of `v[i]`, and `v` is lent for the whole loop.
    fn exec_for_borrow(&mut self, f: &ast::ForStmt, kind: BorrowKind, whole: &ast::Expr, bspan: Span, span: Span) -> R<()> {
        let name = self.for_name(f)?;
        // `for x in &v[a..b]`: the elements `v[a]` to `v[b - 1]` of the base place.
        let (place, sub) = match &whole.kind {
            ExprKind::Subslice { base, lo, hi } => (&**base, Some((lo.as_deref(), hi.as_deref()))),
            _ => (whole, None),
        };
        if !self.is_place_expr(place) {
            self.err(codes::NOT_BORROWABLE, place.span, "a `for` loop borrows a place: a local, a reference parameter or an in-place binding, with selections");
            return Err(());
        }
        if kind == BorrowKind::Mut && !self.place_writable(place) {
            self.err(codes::BORROW_NOT_WRITABLE, bspan, "this place is not writable and cannot be lent `&mut`");
            return Err(());
        }
        let alias = self.base_alias(place);
        let Some(px) = self.exec_place(place)? else {
            self.dead(f.body.span);
            return Err(());
        };
        let et = match &px.ty {
            Ty::Array(t, _) | Ty::Slice(t) => (**t).clone(),
            other => {
                let t = self.env.ty_str(other);
                self.err(codes::BAD_PROJECTION, place.span, format!("a `for` loop over `&v` needs an array or a slice, not `{t}`"));
                return Err(());
            }
        };
        let root = px.place.local;
        let usize_t = Ty::Int(IntTy::Usize);
        // The length on entry (`old_len` of ch. 01 §8.7).
        let len = self.temp(usize_t.clone(), place.span);
        self.emit(StmtKind::Let { dst: len, rv: Rvalue::Len(px.place.clone()) }, place.span);
        // The window: `0..len`, or the checked bounds of the subslice.
        let (start, n) = match sub {
            None => (Operand::Const(ConstVal::int(0, IntTy::Usize)), len),
            Some((lo, hi)) => {
                let before = self.log.len();
                let lo_op = match lo {
                    Some(e) => match self.exec_operand_at(e, &usize_t)? {
                        Some(o) => o,
                        None => return Err(()),
                    },
                    None => Operand::Const(ConstVal::int(0, IntTy::Usize)),
                };
                let hi_op = match hi {
                    Some(e) => match self.exec_operand_at(e, &usize_t)? {
                        Some(o) => o,
                        None => return Err(()),
                    },
                    None => Operand::Copy(len),
                };
                self.index_reads.extend(before..self.log.len());
                let lo_dst = self.temp(usize_t.clone(), whole.span);
                let hi_dst = self.temp(usize_t.clone(), whole.span);
                self.emit(StmtKind::RangeCheck { place: px.place.clone(), lo: lo_op, hi: hi_op, lo_dst, hi_dst }, whole.span);
                (Operand::Copy(lo_dst), hi_dst)
            }
        };
        self.log.push(Access { root, kind: if kind == BorrowKind::Mut { Acc::Mut } else { Acc::Shared }, span: bspan });
        let checks = alias.map(|k| self.aliases[k].checks.clone()).unwrap_or_default();
        let c = self.add_local("for_index", usize_t.clone(), false, true, f.pat.span);
        let start_spec = match &start {
            Operand::Copy(l) => sp(SpecKind::Lift(bx(sp(SpecKind::Local(*l), usize_t.clone(), span))), Ty::MathInt, span),
            _ => sp(SpecKind::Int("0".into()), Ty::MathInt, span),
        };
        self.emit(StmtKind::Let { dst: c, rv: Rvalue::Use(start) }, f.pat.span);
        let clauses = self.loop_clauses(&f.clauses, &[]);
        let failed = clauses.is_err();
        let (mut invariants, mut decreases, has_decreases) = clauses.unwrap_or_default();
        let int = |l: LocalId| sp(SpecKind::Lift(bx(sp(SpecKind::Local(l), Ty::Int(IntTy::Usize), span))), Ty::MathInt, span);
        let le = |a: Spec, b: Spec| sp(SpecKind::Binary(SpecBinOp::Le, bx(a), bx(b)), Ty::Bool, span);
        let and = |a: Spec, b: Spec| sp(SpecKind::Binary(SpecBinOp::And, bx(a), bx(b)), Ty::Bool, span);
        let mut window = and(le(start_spec, int(c)), le(int(c), int(n)));
        // `v.len() == old_len`: the loan keeps the length (stated for the provers' frame).
        if let Some(v) = self.place_spec(&px.place, span) {
            let now = sp(SpecKind::SeqLen(bx(sp(SpecKind::View(bx(v)), Ty::Seq(Box::new(et.clone())), span))), Ty::MathInt, span);
            window = and(sp(SpecKind::Binary(SpecBinOp::Eq, bx(now), bx(int(len))), Ty::Bool, span), window);
        }
        invariants.insert(0, Clause { prop: window, origin: ClauseOrigin::Inline, span: f.pat.span });
        if !has_decreases {
            decreases.push(sp(SpecKind::Binary(SpecBinOp::Sub, bx(int(n)), bx(int(c))), Ty::MathInt, span));
        }
        self.invalidate_aliases();
        let (head, _, cond) = self.sub_block(|this| {
            let k = this.temp(Ty::Bool, span);
            this.emit(StmtKind::Let { dst: k, rv: Rvalue::Binary { op: BinOp::Lt, lhs: Operand::Copy(c), rhs: Operand::Copy(n) } }, span);
            Operand::Copy(k)
        });
        self.loop_lent.push((root, bspan));
        let writable = kind == BorrowKind::Mut;
        let elem_place = px.place.clone();
        let (body, _broken, r) = self.loop_body(
            f.label.as_ref(),
            &mut |this| {
                let k = this.temp(usize_t.clone(), span);
                this.emit(StmtKind::Let { dst: k, rv: Rvalue::Use(Operand::Copy(c)) }, span);
                let one = Operand::Const(ConstVal::int(1, IntTy::Usize));
                this.advance(c, &usize_t, one, span);
                let ix = this.temp(usize_t.clone(), span);
                this.emit(StmtKind::BoundsCheck { dst: ix, index: Operand::Copy(k), place: elem_place.clone() }, span);
                let mut q = elem_place.clone();
                q.proj.push(Proj::Index(ix));
                if let Some(nm) = &name {
                    if this.env.is_copy(&et) && !writable {
                        let x = this.add_local(&nm.name, et.clone(), false, false, nm.span);
                        this.emit(StmtKind::Let { dst: x, rv: Rvalue::Load(q) }, nm.span);
                        this.bind(&nm.name, Var::Local(x));
                    } else {
                        let a = this.aliases.len();
                        this.aliases.push(Alias { place: q, ty: et.clone(), writable, checks: checks.clone(), valid_from: Some(this.log.len()) });
                        this.bind(&nm.name, Var::Alias(a));
                    }
                }
            },
            &f.body,
        );
        self.loop_lent.pop();
        if r.is_err() || failed {
            return Err(());
        }
        self.emit(StmtKind::While { head, cond, invariants, decreases, body, unroll: false }, span);
        self.reachable = true;
        Ok(())
    }

    /// The specification value of a place made of field selections and indexings (`None` for
    /// payload, subslice and dereference projections).
    fn place_spec(&mut self, p: &Place, span: Span) -> Option<Spec> {
        let mut s = sp(SpecKind::Local(p.local), self.local_ty(p.local), span);
        for pr in &p.proj {
            s = match pr {
                Proj::Field(k) => {
                    let Ty::Struct(id) = self.env.strip(&s.ty) else { return None };
                    let t = self.env.struct_fields(id).get(*k as usize)?.ty.clone();
                    sp(SpecKind::Field(bx(s), *k), t, span)
                }
                Proj::Index(i) => {
                    let et = match self.env.strip(&s.ty) {
                        Ty::Array(t, _) | Ty::Slice(t) => *t,
                        _ => return None,
                    };
                    let seq = sp(SpecKind::View(bx(s)), Ty::Seq(Box::new(et.clone())), span);
                    let ix = sp(SpecKind::Lift(bx(sp(SpecKind::Local(*i), Ty::Int(IntTy::Usize), span))), Ty::MathInt, span);
                    sp(SpecKind::SeqIndex(bx(seq), bx(ix)), et, span)
                }
                _ => return None,
            };
        }
        Some(s)
    }

    /// `E0660` if `l` is lent for the whole of an enclosing `for` loop.
    pub(crate) fn check_not_loop_lent(&mut self, l: LocalId, span: Span) -> R<()> {
        if let Some((_, at)) = self.loop_lent.iter().find(|(r, _)| *r == l).copied() {
            let n = self.local_name(l);
            self.env.push_diag(
                makoto_base::Diagnostic::error(
                    codes::PATH_LOAN_CONFLICT,
                    span,
                    format!("`{n}` is lent to the enclosing `for` loop for its whole duration; reach it through the loop's binding (ch. 01 §8.7)"),
                )
                .with_label(at, "lent here"),
            );
            return Err(());
        }
        Ok(())
    }

    /// Test a pattern against an evaluated scrutinee into the Boolean `dst`.
    pub(crate) fn test_place(&mut self, dst: LocalId, sc: &Scrut, p: &crate::patterns::Pt, span: Span) {
        let place = match sc {
            Scrut::Place { place, .. } => place.clone(),
            Scrut::Temp { local, .. } => Place::local(*local),
        };
        let ty = sc.ty().clone();
        self.test_pattern(dst, &place, &ty, p, span);
    }

    /// Bind the names of a pattern against an evaluated scrutinee (in place).
    pub(crate) fn bind_scrut(&mut self, sc: &Scrut, ty: &Ty, p: &crate::patterns::Pt, span: Span) {
        self.bind_pattern(sc, ty, p, span);
    }

    /// Whether an expression is a string or byte-string literal (a constant loan in argument
    /// position).
    pub(crate) fn is_literal_arg(e: &ast::Expr) -> bool {
        matches!(e.kind, ExprKind::Str(_) | ExprKind::ByteString(_))
    }
}

trait LabelMatch {
    fn is_none_or_eq(&self, label: &Option<String>) -> bool;
}

impl LabelMatch for Option<&ast::Label> {
    fn is_none_or_eq(&self, label: &Option<String>) -> bool {
        match self {
            None => true,
            Some(l) => label.as_deref() == Some(l.name.as_str()),
        }
    }
}
