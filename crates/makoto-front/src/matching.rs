//! [0.2] Lowering of patterns (ch. 01 §8.4, ch. 03 §6.2): `match`, `if let`, `while let`,
//! `let … else` and destructuring `let`.
//!
//! The scrutinee is one of three things. A value expression is bound to an owned temporary.
//! A place expression (a local, a reference parameter, an in-place binding, followed by
//! field, tuple-field and index selections) is matched where it is; a whole owned local of
//! non-Copy type is *consumed* when a binding moves a non-Copy payload field out of it.
//!
//! Three shapes of lowering, chosen per `match`:
//!
//! - **Operand switch.** Every arm is a single constructor (or `_`) whose fields are matched
//!   by irrefutable sub-patterns, and the scrutinee is Copy or consumed: a `Switch` on the
//!   operand, with `Pattern::Some`/`None`/`Variant`/`Int`/`Bool` in exactly the 0.1 cases and
//!   `Pattern::Bind` otherwise. This is the only way a payload is moved out.
//! - **Tag switch.** The same arms over a place that is not moved: `Tag`, a `Switch` on the
//!   tag, and a `VariantCheck` at the head of each arm that binds a payload field. Bindings
//!   of non-Copy fields are in place (`Var::Alias`); Copy fields are loaded.
//! - **Test chain.** Any other pattern (nested constructors, literals below a constructor,
//!   or-patterns, ranges): each arm's pattern is tested in place into a Boolean, arms are an
//!   `if`/`else` chain in order, and the last arm is taken unconditionally (the match is
//!   exhaustive). Bindings are as for the tag switch.

use crate::body::{Acc, Access, Alias, ItemCx, Var, R};
use crate::codes;
use crate::exec::{op_val, unit_op, Ex, Lo, Pos2, Val};
use crate::patterns::{check_match, shape, Pt, Shape};
use makoto_base::Span;
use makoto_core::*;
use makoto_syntax::ast::{self, ExprKind};
use num_bigint::BigInt;

/// `n` as a constant of an executable integer type, whose range contains it.
pub(crate) fn integer_constant(base: &Ty, n: &BigInt) -> Option<Operand> {
    match base {
        Ty::Int(t) => Some(Operand::Const(ConstVal::int_big(n, *t))),
        _ if base.is_big() => Some(Operand::Const(ConstVal::big_int(n, *base == Ty::BigUint))),
        _ => None,
    }
}

/// A scrutinee after evaluation.
#[derive(Clone, Debug)]
pub(crate) enum Scrut {
    /// A place that is matched where it is.
    Place {
        place: Place,
        ty: Ty,
        writable: bool,
        checks: Vec<(Place, u32)>,
        /// The place is a whole owned local (not a reference parameter, an in-place binding
        /// or a ghost), so it may be consumed.
        owned: bool,
    },
    /// An owned temporary holding the value of a value expression.
    Temp { local: LocalId, ty: Ty },
}

impl Scrut {
    pub fn ty(&self) -> &Ty {
        match self {
            Scrut::Place { ty, .. } | Scrut::Temp { ty, .. } => ty,
        }
    }

    fn place(&self) -> Place {
        match self {
            Scrut::Place { place, .. } => place.clone(),
            Scrut::Temp { local, .. } => Place::local(*local),
        }
    }

    fn checks(&self) -> Vec<(Place, u32)> {
        match self {
            Scrut::Place { checks, .. } => checks.clone(),
            Scrut::Temp { .. } => Vec::new(),
        }
    }

    fn writable(&self) -> bool {
        matches!(self, Scrut::Place { writable: true, .. })
    }
}

/// How the arms are lowered.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Mode {
    Operand,
    Tag,
    Chain,
}

fn proj(p: &Place, x: Proj) -> Place {
    let mut q = p.clone();
    q.proj.push(x);
    q
}

/// Whether a pattern is a single constructor test with irrefutable field patterns.
fn flat(p: &Pt) -> bool {
    match p {
        Pt::Wild | Pt::Bind { .. } | Pt::Bool(_) | Pt::Int(_) => true,
        Pt::Variant { fields, .. } => fields.iter().all(Pt::irrefutable),
        Pt::Fields(fs) => fs.iter().all(Pt::irrefutable),
        Pt::Range(..) | Pt::Or(_) => false,
    }
}

impl<'e, 'a> ItemCx<'e, 'a> {
    // -----------------------------------------------------------------------------------------
    // Scrutinees

    /// Whether `e` is a place expression rooted at a local or an in-place binding.
    pub(crate) fn is_place_expr(&self, e: &ast::Expr) -> bool {
        if let Some(r) = self.receiver_path(e) {
            return self.is_place_expr(&r);
        }
        match &e.kind {
            ExprKind::Path(p) if p.prefix.is_none() => matches!(self.lookup(&p.name.name), Some(Var::Local(_) | Var::Alias(_))),
            ExprKind::Field { base, .. } | ExprKind::TupleField { base, .. } | ExprKind::Index { base, .. } => self.is_place_expr(base),
            ExprKind::Paren(x) | ExprKind::Deref(x) => self.is_place_expr(x),
            _ => false,
        }
    }

    /// Evaluate a scrutinee. `Ok(None)`: it never completes.
    pub(crate) fn eval_scrut(&mut self, e: &ast::Expr) -> R<Option<Scrut>> {
        self.eval_scrut_with_hint(e, None)
    }

    fn eval_scrut_with_hint(&mut self, e: &ast::Expr, hint: Option<&Ty>) -> R<Option<Scrut>> {
        if let ExprKind::Paren(x) = &e.kind {
            return self.eval_scrut_with_hint(x, hint);
        }
        if self.is_place_expr(e) {
            let alias = self.base_alias(e);
            let Some(px) = self.exec_place(e)? else { return Ok(None) };
            let root = px.place.local;
            self.log.push(Access { root, kind: Acc::Read, span: e.span });
            let writable = self.place_writable(e) && !self.through_shared(e);
            let checks = alias.map(|k| self.aliases[k].checks.clone()).unwrap_or_default();
            let owned = alias.is_none() && px.place.proj.is_empty() && self.mode_of(root).map_or(true, |m| m == ParamMode::Value) && !self.locals[root.index()].ghost;
            return Ok(Some(Scrut::Place { place: px.place, ty: px.ty, writable, checks, owned }));
        }
        let Some(v) = self.exec(e, hint, Pos2::Nested)? else { return Ok(None) };
        let ty = v.ty.clone();
        let local = match v.lo {
            Lo::Op(Operand::Copy(l) | Operand::Move(l)) if self.is_temp(l) => l,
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
        Ok(Some(Scrut::Temp { local, ty }))
    }

    /// The in-place binding a place expression is rooted at, if any.
    pub(crate) fn base_alias(&self, e: &ast::Expr) -> Option<usize> {
        if let Some(r) = self.receiver_path(e) {
            return self.base_alias(&r);
        }
        match &e.kind {
            ExprKind::Path(p) if p.prefix.is_none() => match self.lookup(&p.name.name) {
                Some(Var::Alias(k)) => Some(*k),
                _ => None,
            },
            ExprKind::Field { base, .. } | ExprKind::TupleField { base, .. } | ExprKind::Index { base, .. } => self.base_alias(base),
            ExprKind::Paren(x) | ExprKind::Deref(x) => self.base_alias(x),
            _ => None,
        }
    }

    /// Whether the place expression `e` may be written (without reporting).
    pub(crate) fn place_writable(&self, e: &ast::Expr) -> bool {
        if let Some(k) = self.base_alias(e) {
            return self.aliases[k].writable;
        }
        let Some((root, _)) = self.place_root(e) else { return false };
        if self.locals[root.index()].ghost {
            return false;
        }
        match self.mode_of(root) {
            Some(ParamMode::RefMut) => true,
            Some(_) => false,
            None => self.locals[root.index()].mutable,
        }
    }

    /// The place of an in-place binding, re-emitting its variant checks when a write to its
    /// root (or a branch or loop head) may have intervened since they were last emitted.
    pub(crate) fn alias_place(&mut self, k: usize, span: Span) -> Place {
        let a = &self.aliases[k];
        let root = a.place.local;
        let stale = match a.valid_from {
            None => true,
            Some(from) => self.log[from.min(self.log.len())..].iter().any(|x| x.root == root && matches!(x.kind, Acc::Write | Acc::Mut | Acc::Move)),
        };
        if stale {
            for (p, v) in a.checks.clone() {
                self.emit(StmtKind::VariantCheck { place: p, variant: v }, span);
            }
            self.aliases[k].valid_from = Some(self.log.len());
        }
        self.aliases[k].place.clone()
    }

    /// Make every in-place binding re-emit its checks at its next use (a loop head).
    pub(crate) fn invalidate_aliases(&mut self) {
        for a in &mut self.aliases {
            a.valid_from = None;
        }
    }

    /// Resolve the patterns of `pats` against a scrutinee and choose a lowering.
    fn choose(&mut self, sc: &Scrut, pats: &[Pt]) -> Mode {
        let ty = sc.ty().clone();
        let copy = self.env.is_copy(&ty);
        if !pats.iter().all(flat) {
            return Mode::Chain;
        }
        let sh = shape(self.env, &ty);
        match sh {
            Shape::Variants(_) | Shape::Bool | Shape::Int(..) => {}
            // A struct or tuple: one constructor; the first arm is irrefutable.
            Shape::Fields(_) | Shape::Opaque => return Mode::Chain,
        }
        let top_bind = pats.iter().any(|p| matches!(p, Pt::Bind { .. }));
        if copy {
            return Mode::Operand;
        }
        if top_bind {
            return Mode::Tag;
        }
        match sc {
            Scrut::Temp { .. } => Mode::Operand,
            Scrut::Place { owned: true, .. } if pats.iter().any(|p| self.moves_payload(&ty, p)) => Mode::Operand,
            Scrut::Place { .. } => Mode::Tag,
        }
    }

    /// Whether a flat pattern binds a non-Copy payload field (so that it moves it).
    fn moves_payload(&mut self, ty: &Ty, p: &Pt) -> bool {
        let Pt::Variant { index, fields } = p else { return false };
        let Shape::Variants(vs) = shape(self.env, ty) else { return false };
        let Some(tys) = vs.get(*index as usize) else { return false };
        fields.iter().zip(tys).any(|(f, t)| f.binds() && !self.env.is_copy(t))
    }

    /// The bindings a pattern introduces, with their types (for result-type synthesis).
    pub(crate) fn pt_bindings(&mut self, ty: &Ty, p: &Pt, out: &mut Vec<(String, Ty)>) {
        match p {
            Pt::Bind { name, .. } => out.push((name.name.clone(), ty.clone())),
            Pt::Variant { index, fields } => {
                if let Shape::Variants(vs) = shape(self.env, ty) {
                    if let Some(tys) = vs.get(*index as usize) {
                        for (f, t) in fields.iter().zip(tys.clone()) {
                            self.pt_bindings(&t, f, out);
                        }
                    }
                }
            }
            Pt::Fields(fs) => {
                if let Shape::Fields(tys) = shape(self.env, ty) {
                    for (f, t) in fs.iter().zip(tys) {
                        self.pt_bindings(&t, f, out);
                    }
                }
            }
            Pt::Wild | Pt::Bool(_) | Pt::Int(_) | Pt::Range(..) | Pt::Or(_) => {}
        }
    }

    // -----------------------------------------------------------------------------------------
    // Bindings

    /// Bind the names of `p`, matched at `place` of type `ty`, in place: Copy components are
    /// loaded into fresh locals, non-Copy components become in-place bindings, and a whole
    /// owned temporary is moved. `checks` are the variant checks `place` depends on; each is
    /// emitted once, before the first binding that needs it.
    #[allow(clippy::too_many_arguments)]
    fn bind_in_place(
        &mut self,
        place: &Place,
        ty: &Ty,
        p: &Pt,
        checks: &[(Place, u32)],
        writable: bool,
        temp: Option<LocalId>,
        emitted: &mut Vec<(Place, u32)>,
        span: Span,
    ) {
        match p {
            Pt::Bind { name, mutable } => {
                let whole_temp = temp == Some(place.local) && place.proj.is_empty();
                if self.env.is_copy(ty) || whole_temp {
                    self.emit_checks(checks, emitted, span);
                    let x = self.add_local(&name.name, ty.clone(), false, *mutable, name.span);
                    let rv = if whole_temp && !self.env.is_copy(ty) { Rvalue::Use(Operand::Move(place.local)) } else { Rvalue::Load(place.clone()) };
                    self.emit(StmtKind::Let { dst: x, rv }, name.span);
                    self.bind(&name.name, Var::Local(x));
                } else {
                    self.emit_checks(checks, emitted, span);
                    let k = self.aliases.len();
                    self.aliases.push(Alias {
                        place: place.clone(),
                        ty: ty.clone(),
                        writable,
                        checks: checks.to_vec(),
                        valid_from: Some(self.log.len()),
                    });
                    self.bind(&name.name, Var::Alias(k));
                }
            }
            Pt::Variant { index, fields } if p.binds() => {
                let Shape::Variants(vs) = shape(self.env, ty) else { return };
                let tys = vs.get(*index as usize).cloned().unwrap_or_default();
                let mut inner = checks.to_vec();
                inner.push((place.clone(), *index));
                let base = proj(place, Proj::Variant(*index));
                for (j, (f, t)) in fields.iter().zip(&tys).enumerate() {
                    let q = proj(&base, Proj::Field(j as u32));
                    self.bind_in_place(&q, t, f, &inner, writable, temp, emitted, span);
                }
            }
            Pt::Fields(fs) => {
                let Shape::Fields(tys) = shape(self.env, ty) else { return };
                for (j, (f, t)) in fs.iter().zip(&tys).enumerate() {
                    let q = proj(place, Proj::Field(j as u32));
                    self.bind_in_place(&q, t, f, checks, writable, temp, emitted, span);
                }
            }
            Pt::Variant { .. } | Pt::Wild | Pt::Bool(_) | Pt::Int(_) | Pt::Range(..) | Pt::Or(_) => {}
        }
    }

    fn emit_checks(&mut self, checks: &[(Place, u32)], emitted: &mut Vec<(Place, u32)>, span: Span) {
        for c in checks {
            if !emitted.contains(c) {
                self.emit(StmtKind::VariantCheck { place: c.0.clone(), variant: c.1 }, span);
                emitted.push(c.clone());
            }
        }
    }

    /// The `Pattern` of an operand-switch arm, with the locals it binds and the field
    /// temporaries still to destructure in the arm.
    fn operand_pattern(&mut self, ty: &Ty, p: &Pt, scrut_local: Option<LocalId>) -> (Pattern, Vec<(LocalId, Ty, Pt)>) {
        let base = self.env.strip(ty);
        match p {
            Pt::Wild => (Pattern::Wildcard, Vec::new()),
            Pt::Bind { .. } => (Pattern::Wildcard, scrut_local.map(|l| vec![(l, ty.clone(), p.clone())]).unwrap_or_default()),
            Pt::Bool(b) => (Pattern::Bool(*b), Vec::new()),
            Pt::Int(v) => (Pattern::Int(v.to_string()), Vec::new()),
            Pt::Variant { index, fields } => {
                let tys: Vec<Ty> = match shape(self.env, ty) {
                    Shape::Variants(vs) => vs.get(*index as usize).cloned().unwrap_or_default(),
                    _ => Vec::new(),
                };
                if let Ty::Option(payload) = &base {
                    let copy = self.env.is_copy(payload);
                    match (index, fields.first()) {
                        (0, _) => return (Pattern::None, Vec::new()),
                        (_, Some(Pt::Wild)) if copy => return (Pattern::Some(None), Vec::new()),
                        (_, Some(Pt::Bind { name, mutable })) if copy => {
                            let x = self.add_local(&name.name, (**payload).clone(), false, *mutable, name.span);
                            self.bind(&name.name, Var::Local(x));
                            return (Pattern::Some(Some(x)), Vec::new());
                        }
                        _ => {}
                    }
                }
                if let Ty::Enum(id) = &base {
                    if !self.env.enum_has_payloads(*id) {
                        return (Pattern::Variant(*index), Vec::new());
                    }
                }
                let mut binds = Vec::new();
                let mut rest = Vec::new();
                for (f, t) in fields.iter().zip(&tys) {
                    match f {
                        Pt::Bind { name, mutable } => {
                            let x = self.add_local(&name.name, t.clone(), false, *mutable, name.span);
                            self.bind(&name.name, Var::Local(x));
                            binds.push(Some(x));
                        }
                        f if f.binds() => {
                            let x = self.temp(t.clone(), Span::DUMMY);
                            rest.push((x, t.clone(), f.clone()));
                            binds.push(Some(x));
                        }
                        _ => binds.push(None),
                    }
                }
                (Pattern::Bind { variant: *index, binds }, rest)
            }
            Pt::Fields(_) | Pt::Range(..) | Pt::Or(_) => (Pattern::Wildcard, Vec::new()),
        }
    }

    // -----------------------------------------------------------------------------------------
    // Tests

    /// Emit code that initialises the Boolean `dst` with whether `p` matches the value at
    /// `place` (of type `ty`). Reads only; payload places are reached under a `VariantCheck`
    /// that the tag test dominates.
    fn test_into(&mut self, dst: LocalId, place: &Place, ty: &Ty, p: &Pt, span: Span) {
        let set = |this: &mut Self, b: bool| this.emit(StmtKind::Let { dst, rv: Rvalue::Use(Operand::Const(ConstVal::Bool(b))) }, span);
        match p {
            Pt::Wild | Pt::Bind { .. } => set(self, true),
            Pt::Bool(b) => {
                let v = self.load_scalar(place, ty, span);
                self.emit(StmtKind::Let { dst, rv: Rvalue::Binary { op: BinOp::Eq, lhs: v, rhs: Operand::Const(ConstVal::Bool(*b)) } }, span);
            }
            Pt::Int(n) => {
                let v = self.load_scalar(place, ty, span);
                let Some(n) = integer_constant(&self.env.strip(ty), n) else { return set(self, false) };
                self.emit(StmtKind::Let { dst, rv: Rvalue::Binary { op: BinOp::Eq, lhs: v, rhs: n } }, span);
            }
            Pt::Range(lo, hi) => {
                let v = self.load_scalar(place, ty, span);
                let base = self.env.strip(ty);
                let (Some(lo), Some(hi)) = (integer_constant(&base, lo), integer_constant(&base, hi)) else { return set(self, false) };
                let c = self.temp(Ty::Bool, span);
                self.emit(StmtKind::Let { dst: c, rv: Rvalue::Binary { op: BinOp::Ge, lhs: v.clone(), rhs: lo } }, span);
                let (then_block, _, ()) = self.sub_block(|this| {
                    this.emit(StmtKind::Let { dst, rv: Rvalue::Binary { op: BinOp::Le, lhs: v, rhs: hi } }, span);
                });
                let (else_block, _, ()) = self.sub_block(|this| set(this, false));
                self.emit(StmtKind::If { cond: Operand::Copy(c), then_block, else_block }, span);
            }
            Pt::Variant { index, fields } => {
                let tag = self.temp(Ty::Int(IntTy::U32), span);
                self.emit(StmtKind::Let { dst: tag, rv: Rvalue::Tag(place.clone()) }, span);
                let c = self.temp(Ty::Bool, span);
                self.emit(
                    StmtKind::Let { dst: c, rv: Rvalue::Binary { op: BinOp::Eq, lhs: Operand::Copy(tag), rhs: Operand::Const(ConstVal::int(i128::from(*index), IntTy::U32)) } },
                    span,
                );
                let tys: Vec<Ty> = match shape(self.env, ty) {
                    Shape::Variants(vs) => vs.get(*index as usize).cloned().unwrap_or_default(),
                    _ => Vec::new(),
                };
                let refutable: Vec<(Place, Ty, Pt)> = fields
                    .iter()
                    .zip(&tys)
                    .enumerate()
                    .filter(|(_, (f, _))| !f.irrefutable())
                    .map(|(j, (f, t))| (proj(&proj(place, Proj::Variant(*index)), Proj::Field(j as u32)), t.clone(), f.clone()))
                    .collect();
                let (then_block, _, ()) = self.sub_block(|this| {
                    if refutable.is_empty() {
                        set(this, true);
                    } else {
                        this.emit(StmtKind::VariantCheck { place: place.clone(), variant: *index }, span);
                        this.test_all(dst, &refutable, span);
                    }
                });
                let (else_block, _, ()) = self.sub_block(|this| set(this, false));
                self.emit(StmtKind::If { cond: Operand::Copy(c), then_block, else_block }, span);
            }
            Pt::Fields(fs) => {
                let tys: Vec<Ty> = match shape(self.env, ty) {
                    Shape::Fields(tys) => tys,
                    _ => Vec::new(),
                };
                let items: Vec<(Place, Ty, Pt)> = fs
                    .iter()
                    .zip(&tys)
                    .enumerate()
                    .filter(|(_, (f, _))| !f.irrefutable())
                    .map(|(j, (f, t))| (proj(place, Proj::Field(j as u32)), t.clone(), f.clone()))
                    .collect();
                self.test_all(dst, &items, span);
            }
            Pt::Or(alts) => self.test_any(dst, place, ty, alts, span),
        }
    }

    /// `dst` = all of `items` match (in order, stopping at the first that does not).
    fn test_all(&mut self, dst: LocalId, items: &[(Place, Ty, Pt)], span: Span) {
        match items {
            [] => self.emit(StmtKind::Let { dst, rv: Rvalue::Use(Operand::Const(ConstVal::Bool(true))) }, span),
            [(p, t, x)] => self.test_into(dst, p, t, x, span),
            [(p, t, x), rest @ ..] => {
                let c = self.temp(Ty::Bool, span);
                self.test_into(c, p, t, x, span);
                let (then_block, _, ()) = self.sub_block(|this| this.test_all(dst, rest, span));
                let (else_block, _, ()) = self.sub_block(|this| this.emit(StmtKind::Let { dst, rv: Rvalue::Use(Operand::Const(ConstVal::Bool(false))) }, span));
                self.emit(StmtKind::If { cond: Operand::Copy(c), then_block, else_block }, span);
            }
        }
    }

    /// `dst` = some alternative matches (in order, stopping at the first that does).
    fn test_any(&mut self, dst: LocalId, place: &Place, ty: &Ty, alts: &[Pt], span: Span) {
        match alts {
            [] => self.emit(StmtKind::Let { dst, rv: Rvalue::Use(Operand::Const(ConstVal::Bool(false))) }, span),
            [x] => self.test_into(dst, place, ty, x, span),
            [x, rest @ ..] => {
                let c = self.temp(Ty::Bool, span);
                self.test_into(c, place, ty, x, span);
                let (then_block, _, ()) = self.sub_block(|this| this.emit(StmtKind::Let { dst, rv: Rvalue::Use(Operand::Const(ConstVal::Bool(true))) }, span));
                let (else_block, _, ()) = self.sub_block(|this| this.test_any(dst, place, ty, rest, span));
                self.emit(StmtKind::If { cond: Operand::Copy(c), then_block, else_block }, span);
            }
        }
    }

    /// The scalar at `place`, at its unrefined base type.
    fn load_scalar(&mut self, place: &Place, ty: &Ty, span: Span) -> Operand {
        let t = self.temp(ty.clone(), span);
        self.emit(StmtKind::Let { dst: t, rv: Rvalue::Load(place.clone()) }, span);
        self.weaken_op(Operand::Copy(t), ty, span).0
    }

    /// `dst` = whether `p` matches the value at `place` (for `while let`).
    pub(crate) fn test_pattern(&mut self, dst: LocalId, place: &Place, ty: &Ty, p: &Pt, span: Span) {
        self.test_into(dst, place, ty, p, span);
    }

    /// Bind the names of `p` against an evaluated scrutinee, in place (a whole temporary
    /// is moved).
    pub(crate) fn bind_pattern(&mut self, sc: &Scrut, ty: &Ty, p: &Pt, span: Span) {
        let temp = match sc {
            Scrut::Temp { local, .. } => Some(*local),
            Scrut::Place { .. } => None,
        };
        let mut emitted = Vec::new();
        let checks = sc.checks();
        self.bind_in_place(&sc.place(), ty, p, &checks, sc.writable(), temp, &mut emitted, span);
    }

    // -----------------------------------------------------------------------------------------
    // Arms

    /// Lower arms over an evaluated scrutinee. `body(this, k)` lowers arm `k`'s body after its
    /// bindings are in scope; the scope is restored after each arm. The arms are exhaustive.
    pub(crate) fn lower_arms(&mut self, sc: &Scrut, pats: &[Pt], span: Span, body: &mut dyn FnMut(&mut Self, usize) -> R<()>) -> R<()> {
        let ty = sc.ty().clone();
        let mode = self.choose(sc, pats);
        let mut failed = false;
        match mode {
            Mode::Operand => {
                // Copy: a copy of the scrutinee (a local, or a temporary for a component);
                // otherwise the consumed local or temporary, moved.
                let copy = self.env.is_copy(&ty);
                let place = sc.place();
                let top_bind = pats.iter().any(|p| matches!(p, Pt::Bind { .. }));
                let local = if place.proj.is_empty() {
                    place.local
                } else {
                    let t = self.temp(ty.clone(), span);
                    self.emit(StmtKind::Let { dst: t, rv: Rvalue::Load(place.clone()) }, span);
                    t
                };
                if !copy {
                    if let Scrut::Place { .. } = sc {
                        self.log.push(Access { root: local, kind: Acc::Move, span });
                    }
                }
                let scrutinee = if copy { Operand::Copy(local) } else { Operand::Move(local) };
                let mut arms = Vec::new();
                for (k, p) in pats.iter().enumerate() {
                    let (block, _reach, (pattern, r)) = self.sub_block(|this| -> (Pattern, R<()>) {
                        let mark = this.scope_mark();
                        let first = this.locals.len();
                        let (pattern, rest) = this.operand_pattern(&ty, p, top_bind.then_some(local));
                        let mut emitted = Vec::new();
                        for (l, t, sub) in rest {
                            if l == local {
                                // A top-level binding of a Copy scrutinee: a copy of it.
                                if let Pt::Bind { name, mutable } = &sub {
                                    let x = this.add_local(&name.name, t, false, *mutable, name.span);
                                    this.emit(StmtKind::Let { dst: x, rv: Rvalue::Use(Operand::Copy(local)) }, name.span);
                                    this.bind(&name.name, Var::Local(x));
                                }
                            } else {
                                this.bind_in_place(&Place::local(l), &t, &sub, &[], false, Some(l), &mut emitted, span);
                            }
                        }
                        let r = body(this, k);
                        this.end_scope(first, None, span);
                        this.scope_reset(mark);
                        (pattern, r)
                    });
                    failed |= r.is_err();
                    arms.push((pattern, block, _reach));
                }
                let reach = arms.iter().any(|a| a.2);
                let arms = arms.into_iter().map(|(pattern, body, _)| SwitchArm { pattern, body }).collect();
                self.emit(StmtKind::Switch { scrutinee, arms }, span);
                self.reachable = reach;
            }
            Mode::Tag => {
                let place = sc.place();
                let tag = self.temp(Ty::Int(IntTy::U32), span);
                self.emit(StmtKind::Let { dst: tag, rv: Rvalue::Tag(place.clone()) }, span);
                let temp = match sc {
                    Scrut::Temp { local, .. } => Some(*local),
                    Scrut::Place { .. } => None,
                };
                let n = pats.len();
                let mut arms = Vec::new();
                let mut reach = false;
                for (k, p) in pats.iter().enumerate() {
                    let pattern = match p {
                        Pt::Variant { index, .. } if k + 1 < n => Pattern::Int(index.to_string()),
                        _ => Pattern::Wildcard,
                    };
                    let (block, arm_reach, r) = self.sub_block(|this| -> R<()> {
                        let mark = this.scope_mark();
                        let first = this.locals.len();
                        let mut emitted = Vec::new();
                        let checks = sc.checks();
                        this.bind_in_place(&place, &ty, p, &checks, sc.writable(), temp, &mut emitted, span);
                        let r = body(this, k);
                        this.end_scope(first, None, span);
                        this.scope_reset(mark);
                        r
                    });
                    failed |= r.is_err();
                    reach |= arm_reach;
                    arms.push(SwitchArm { pattern, body: block });
                }
                self.emit(StmtKind::Switch { scrutinee: Operand::Copy(tag), arms }, span);
                self.reachable = reach;
            }
            Mode::Chain => {
                let place = sc.place();
                let temp = match sc {
                    Scrut::Temp { local, .. } => Some(*local),
                    Scrut::Place { .. } => None,
                };
                let r = self.chain(sc, &place, &ty, pats, 0, temp, span, body);
                failed |= r.is_err();
            }
        }
        if failed {
            Err(())
        } else {
            Ok(())
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn chain(&mut self, sc: &Scrut, place: &Place, ty: &Ty, pats: &[Pt], k: usize, temp: Option<LocalId>, span: Span, body: &mut dyn FnMut(&mut Self, usize) -> R<()>) -> R<()> {
        if k + 1 == pats.len() || pats[k].irrefutable() {
            return self.chain_arm(sc, place, ty, &pats[k], k, temp, span, body);
        }
        let m = self.temp(Ty::Bool, span);
        self.test_into(m, place, ty, &pats[k], span);
        let (then_block, a_reach, a) = self.sub_block(|this| this.chain_arm(sc, place, ty, &pats[k], k, temp, span, body));
        let (else_block, b_reach, b) = self.sub_block(|this| this.chain(sc, place, ty, pats, k + 1, temp, span, body));
        self.emit(StmtKind::If { cond: Operand::Copy(m), then_block, else_block }, span);
        self.reachable = a_reach || b_reach;
        a.and(b)
    }

    /// One arm of a test chain: its bindings, then its body, in a scope of its own.
    #[allow(clippy::too_many_arguments)]
    fn chain_arm(&mut self, sc: &Scrut, place: &Place, ty: &Ty, p: &Pt, k: usize, temp: Option<LocalId>, span: Span, body: &mut dyn FnMut(&mut Self, usize) -> R<()>) -> R<()> {
        let mark = self.scope_mark();
        let first = self.locals.len();
        let mut emitted = Vec::new();
        let checks = sc.checks();
        self.bind_in_place(place, ty, p, &checks, sc.writable(), temp, &mut emitted, span);
        let r = body(self, k);
        self.end_scope(first, None, span);
        self.scope_reset(mark);
        r
    }

    // -----------------------------------------------------------------------------------------
    // Constructs

    /// `match` (0.2 profile).
    pub(crate) fn exec_match_02(&mut self, m: &ast::MatchExpr, hint: Option<&Ty>, span: Span, pos: Pos2) -> Ex {
        // A direct Some(x) => x arm carries the expected type of the match
        // back to an otherwise ambiguous constructor (including shared_try_new).
        // This is an inference hint only. The pattern and all arms are checked.
        let input = hint.filter(|_| m.arms.iter().any(|a| matches!(
            (&a.pattern.kind, &a.body.kind),
            (ast::PatternKind::OptionSome(ast::SomeBinding::Name(x)), ExprKind::Path(p))
                if p.prefix.is_none() && p.name.name == x.name
        ))).map(|t| Ty::Option(Box::new(t.clone())));
        let Some(sc) = self.eval_scrut_with_hint(&m.scrutinee, input.as_ref())? else {
            if let Some(a) = m.arms.first() {
                self.dead(a.span);
                return Err(());
            }
            return Ok(None);
        };
        let st = sc.ty().clone();
        let ast_pats: Vec<&ast::Pattern> = m.arms.iter().map(|a| &a.pattern).collect();
        if ast_pats.is_empty() {
            self.err(codes::NON_EXHAUSTIVE_PATTERNS, span, "a `match` needs at least one arm");
            return Err(());
        }
        let cx = self.cx;
        let pats = check_match(self.env, cx, &st, &ast_pats, span, false)?;
        let t = match hint {
            Some(h) => h.clone(),
            None => {
                let mut found = None;
                for (a, p) in m.arms.iter().zip(&pats) {
                    let mark = self.scope_mark();
                    let mut bs = Vec::new();
                    self.pt_bindings(&st, p, &mut bs);
                    for (n, t) in bs {
                        self.bind(&n, Var::Synth(Some(t)));
                    }
                    let r = self.exec_synth(&a.body);
                    self.scope_reset(mark);
                    if r.is_some() {
                        found = r;
                        break;
                    }
                }
                found.unwrap_or(Ty::Int(IntTy::I32))
            }
        };
        let r = if t == Ty::Unit { None } else { Some(self.temp(t.clone(), span)) };
        let arms = &m.arms;
        self.lower_arms(&sc, &pats, span, &mut |this, k| {
            if let Some(v) = this.exec(&arms[k].body, Some(&t), pos)? {
                this.finish_branch(v, &t, r, arms[k].body.span)?;
            }
            Ok(())
        })?;
        if !self.reachable {
            return Ok(None);
        }
        Ok(Some(match r {
            Some(r) => Val { lo: Lo::Op(self.copy_or_move(r)), ty: t },
            None => op_val(unit_op(), Ty::Unit).expect("a value"),
        }))
    }

    /// `if let P = e { … } else { … }`.
    pub(crate) fn exec_if_let(&mut self, i: &ast::IfExpr, pat: &ast::Pattern, hint: Option<&Ty>, pos: Pos2) -> Ex {
        let Some(sc) = self.eval_scrut(&i.cond)? else {
            self.dead(i.then_block.span);
            return Err(());
        };
        let st = sc.ty().clone();
        let cx = self.cx;
        let wild = ast::Pattern { kind: ast::PatternKind::Wildcard, span: pat.span };
        let resolved = check_match(self.env, cx, &st, &[pat, &wild], pat.span, true);
        // `_` after an irrefutable pattern is unreachable: only the first arm remains.
        let pats = match resolved {
            Ok(p) => p,
            Err(()) => return Err(()),
        };
        let t = match &i.else_branch {
            None => Ty::Unit,
            Some(els) => match hint {
                Some(h) => h.clone(),
                None => {
                    let mark = self.scope_mark();
                    let mut bs = Vec::new();
                    self.pt_bindings(&st, &pats[0], &mut bs);
                    for (n, t) in bs {
                        self.bind(&n, Var::Synth(Some(t)));
                    }
                    let a = self.block_synth(&i.then_block);
                    self.scope_reset(mark);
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
        self.lower_arms(&sc, &pats, i.span, &mut |this, k| {
            if k == 0 {
                return this.exec_branch_block(&i.then_block, &t, r, pos);
            }
            match &i.else_branch {
                None => Ok(()),
                Some(ast::Else::Block(b)) => this.exec_branch_block(b, &t, r, pos),
                Some(ast::Else::If(x)) => {
                    if let Some(v) = this.exec_if(x, Some(&t), pos)? {
                        this.finish_branch(v, &t, r, x.span)?;
                    }
                    Ok(())
                }
            }
        })?;
        if !self.reachable {
            return Ok(None);
        }
        Ok(Some(match r {
            Some(r) => Val { lo: Lo::Op(self.copy_or_move(r)), ty: t },
            None => op_val(unit_op(), Ty::Unit).expect("a value"),
        }))
    }

    /// `let P = e;` and `let P = e else { … };` (ch. 01 §8.4). The bindings stay in scope.
    pub(crate) fn exec_let_pattern(&mut self, l: &ast::LetPatternStmt, span: Span) -> R<()> {
        let mut names = Vec::new();
        collect_names(&l.pattern, &mut names);
        let poison = |this: &mut Self| {
            for n in &names {
                this.bind(n, Var::Poisoned);
            }
        };
        // `let _ = e;`: evaluate and drop.
        if matches!(l.pattern.kind, ast::PatternKind::Wildcard) && l.else_block.is_none() && l.ty.is_none() {
            let v = self.exec(&l.init, None, Pos2::Free)?;
            if let Some(v) = v {
                self.discard(v, l.init.span);
            }
            return Ok(());
        }
        let ann = match &l.ty {
            Some(t) => {
                let ty = self.env.resolve_type(self.cx, t)?;
                if !self.env.check_formation(&ty, crate::types::Pos::Exec, t.span) {
                    poison(self);
                    return Err(());
                }
                Some(ty)
            }
            None => None,
        };
        // `let x = e else { … }` and `let mut x: T = e;` written as patterns: an ordinary `let`.
        if let ast::PatternKind::Binding { mutable, name } = &l.pattern.kind {
            if let Some(els) = &l.else_block {
                self.err(codes::UNREACHABLE_PATTERN, els.span, "the `else` block of this `let` is unreachable: the pattern matches every value");
                poison(self);
                return Err(());
            }
            let let_stmt = ast::LetStmt { mutable: *mutable, name: name.clone(), ty: l.ty.clone(), init: l.init.clone() };
            return self.exec_let(&let_stmt, span);
        }
        let sc = match &ann {
            Some(t) => {
                let Some(v) = self.exec_at(&l.init, t, Pos2::Free)? else {
                    poison(self);
                    return Ok(());
                };
                let local = self.temp(t.clone(), l.init.span);
                let rv = Self::rv_of(v);
                self.emit(StmtKind::Let { dst: local, rv }, l.init.span);
                Some(Scrut::Temp { local, ty: t.clone() })
            }
            None => self.eval_scrut(&l.init)?,
        };
        let Some(sc) = sc else {
            poison(self);
            return Ok(());
        };
        let st = sc.ty().clone();
        let cx = self.cx;
        let refutable = l.else_block.is_some();
        let pats = match check_match(self.env, cx, &st, &[&l.pattern], l.pattern.span, refutable) {
            Ok(p) => p,
            Err(()) => {
                poison(self);
                return Err(());
            }
        };
        let p = pats[0].clone();
        if let Some(els) = &l.else_block {
            if p.irrefutable() {
                self.err(codes::UNREACHABLE_PATTERN, els.span, "the `else` block of this `let` is unreachable: the pattern matches every value");
                poison(self);
                return Err(());
            }
            let m = self.temp(Ty::Bool, l.pattern.span);
            self.test_into(m, &sc.place(), &st, &p, l.pattern.span);
            let (then_block, _, ()) = self.sub_block(|_| ());
            let (else_block, else_reach, r) = self.sub_block(|this| -> R<()> {
                let mark = this.scope_mark();
                let v = this.exec_block(els, Some(&Ty::Unit), Pos2::Free);
                this.scope_reset(mark);
                if let Some(v) = v? {
                    this.discard(v, els.span);
                }
                Ok(())
            });
            if r.is_err() {
                poison(self);
                return Err(());
            }
            if else_reach {
                self.err(codes::LET_ELSE_COMPLETES, els.span, "the `else` block of a `let … else` must not complete normally: end it with `return`, `break`, `continue` or `unreachable()`");
                poison(self);
                return Err(());
            }
            self.emit(StmtKind::If { cond: Operand::Copy(m), then_block, else_block }, span);
        }
        // Within its defining module a one-field linear wrapper can be
        // consumed by destructuring the whole owned value into a binding.
        // Borrowed places, omitted fields and larger records stay in place.
        if let (Ty::Struct(id), Pt::Fields(fields)) = (&st, &p) {
            if let [Pt::Bind { name, mutable }] = fields.as_slice() {
                let owned = matches!(sc, Scrut::Temp { .. } | Scrut::Place { owned: true, .. });
                let linear = self.env.user_type(*id).is_some_and(|i| {
                    self.env.types[i].src.item.attrs.iter().any(|a| a.name.name == "linear")
                });
                if owned && linear && self.env.struct_module(*id) == cx.module {
                    let root = sc.place().local;
                    let field = self.env.struct_fields(*id).remove(0);
                    let dst = self.add_local(&name.name, field.ty, false, *mutable, name.span);
                    self.log.push(Access { root, kind: Acc::Move, span });
                    self.emit(StmtKind::Let { dst, rv: Rvalue::Unpack(Operand::Move(root)) }, span);
                    self.bind(&name.name, Var::Local(dst));
                    return Ok(());
                }
            }
        }
        let temp = match &sc {
            Scrut::Temp { local, .. } => Some(*local),
            Scrut::Place { .. } => None,
        };
        let mut emitted = Vec::new();
        let checks = sc.checks();
        self.bind_in_place(&sc.place(), &st, &p, &checks, sc.writable(), temp, &mut emitted, span);
        Ok(())
    }
}

/// The names a pattern binds (for poisoning them when its `let` fails).
fn collect_names(p: &ast::Pattern, out: &mut Vec<String>) {
    use ast::PatternKind as K;
    match &p.kind {
        K::Binding { name, .. } => out.push(name.name.clone()),
        K::OptionSome(ast::SomeBinding::Name(n)) => out.push(n.name.clone()),
        K::OptionSome(ast::SomeBinding::Pattern(x)) => collect_names(x, out),
        K::TupleStruct { elems, .. } | K::Tuple(elems) => elems.iter().for_each(|e| collect_names(e, out)),
        K::Struct { fields, .. } => {
            for f in fields {
                match &f.pattern {
                    Some(x) => collect_names(x, out),
                    None => out.push(f.name.name.clone()),
                }
            }
        }
        K::Or(_) | K::Wildcard | K::OptionSome(_) | K::OptionNone | K::Variant { .. } | K::Int { .. } | K::Bool(_) | K::Range { .. } => {}
    }
}
