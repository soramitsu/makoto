//! [0.2] Which Core constructs a program uses (`kotowari/03-core.md` §6.1), for the two
//! decisions that depend on it:
//!
//! - Under rules version 1, a program that uses any 0.2 construct is refused before any goal
//!   is generated (`U0002`, "not supported by rules version 1"): rules version 1 is exactly
//!   the 0.1 rule set (ch. 04 §9.12 rule 1, D-200).
//! - Under rules version 2, a program that uses no 0.2 construct gets exactly its rules
//!   version 1 goals (ch. 04 §9, first paragraph; A1 §11). In particular its slices keep the
//!   0.1 length bounds of ch. 04 §2.2, which are sound for it because such a program has no
//!   `Vec`, the only source of longer slices. A program that uses a 0.2 construct gets the
//!   slice bound `2^64 − 1` of ch. 04 §9.2.
//!
//! The scan is structural and exhaustive over the Core tables: every type expression (also
//! through struct fields, enum payloads and refinement bases), function flag, effect,
//! intrinsic record, clause origin, statement, rvalue, place projection, argument, pattern,
//! operand constant and specification node.

use makoto_base::Span;
use makoto_core::*;

/// The first 0.2 construct of a program, in table order, with a description; `None` for a
/// program that uses only 0.1 constructs.
pub(crate) fn first_02_construct(p: &Program) -> Option<(Span, String)> {
    let mut s = Scan { found: None };
    s.program(p);
    s.found
}

/// Whether the program uses any 0.2 construct.
pub(crate) fn uses_02(p: &Program) -> bool {
    first_02_construct(p).is_some()
}

struct Scan {
    found: Option<(Span, String)>,
}

impl Scan {
    fn hit(&mut self, span: Span, what: impl Into<String>) {
        if self.found.is_none() {
            self.found = Some((span, what.into()));
        }
    }

    fn done(&self) -> bool {
        self.found.is_some()
    }

    fn ty(&mut self, t: &Ty, span: Span) {
        if t.mentions_02() {
            self.hit(span, "a 0.2 type");
        }
    }

    fn program(&mut self, p: &Program) {
        for t in &p.types {
            match t {
                TypeDef::Struct(s) => {
                    if s.linear || s.origin.is_some() || s.name.name.starts_with("{fields#") {
                        self.hit(s.span, format!("struct `{}`: a linear or synthetic struct", s.name));
                    }
                    if s.fields.first().is_some_and(|f| f.name == "0") {
                        self.hit(s.span, format!("struct `{}`: positional fields", s.name));
                    }
                    for f in &s.fields {
                        self.ty(&f.ty, s.span);
                    }
                }
                TypeDef::Enum(e) => {
                    if e.has_payloads() || e.origin.is_some() {
                        self.hit(e.span, format!("enum `{}`: payloads or a synthetic enum", e.name));
                    }
                }
                TypeDef::Refine(r) => {
                    // ch. 03 §6.1: "base may now be an aggregate".
                    if !matches!(r.base.base(p), Ty::Bool | Ty::Int(_) | Ty::Enum(_)) {
                        self.hit(r.span, format!("refinement `{}`: a base that is not a scalar", r.name));
                    }
                    self.ty(&r.base, r.span);
                    if let Some((span, what)) = makoto_validate::validate::first_02_refinement_term(r) {
                        self.hit(span, what);
                    }
                    self.spec(&r.pred);
                }
            }
            if self.done() {
                return;
            }
        }
        for c in &p.consts {
            self.ty(&c.ty, c.span);
            self.spec(&c.value);
        }
        for sf in &p.spec_fns {
            self.locals(&sf.locals);
            self.ty(&sf.ret, sf.span);
            self.clauses(&sf.requires);
            for d in &sf.decreases {
                self.spec(d);
            }
            self.spec(&sf.body);
        }
        for l in &p.lemmas {
            self.locals(&l.locals);
            self.clauses(&l.requires);
            self.clauses(&l.ensures);
            for d in &l.decreases {
                self.spec(d);
            }
            if let Some(b) = &l.body {
                self.ghosts(b);
            }
        }
        for f in &p.fns {
            if f.trait_contract.is_some() {
                self.hit(f.span, format!("trait method contract on `{}`", f.name));
            }
            if f.partial {
                self.hit(f.span, format!("partial function `{}`", f.name));
            }
            if let Some(i) = f.intrinsic {
                if i.is_02() {
                    self.hit(f.span, format!("0.2 intrinsic record `{}`", f.name));
                }
            }
            if f.effects.iter().any(|e| e.is_02()) {
                self.hit(f.span, format!("function `{}`: a 0.2 effect", f.name));
            }
            self.locals(&f.locals);
            self.ty(&f.ret, f.span);
            self.clauses(&f.requires);
            self.clauses(&f.ensures);
            for d in &f.decreases {
                self.spec(d);
            }
            if let Some(b) = &f.body {
                self.block(b);
            }
            if self.done() {
                return;
            }
        }
        for x in &p.examples {
            for a in &x.args {
                self.spec(&a.before);
                if let Some(e) = &a.after {
                    self.spec(e);
                }
            }
            if let Some(o) = &x.outcome {
                self.spec(o);
            }
        }
    }

    fn locals(&mut self, ls: &[LocalDecl]) {
        for l in ls {
            self.ty(&l.ty, l.span);
        }
    }

    fn clauses(&mut self, cs: &[Clause]) {
        for c in cs {
            if c.origin == ClauseOrigin::Intrinsic {
                self.hit(c.span, "an intrinsic contract clause");
            }
            self.spec(&c.prop);
        }
    }

    fn operand(&mut self, o: &Operand, span: Span) {
        match o {
            Operand::Const(ConstVal::Int { ty, .. }) if ty.is_wide() => self.hit(span, "a 128-bit constant"),
            Operand::Const(ConstVal::BigInt { .. }) => self.hit(span, "an arbitrary-precision constant"),
            _ => {}
        }
    }

    fn place(&mut self, pl: &Place, span: Span) {
        if pl.proj.iter().any(|p| p.is_02()) {
            self.hit(span, "a 0.2 projection");
        }
    }

    fn args(&mut self, args: &[Arg], span: Span) {
        for a in args {
            match a {
                Arg::Value(o) => self.operand(o, span),
                Arg::Shared(pl) | Arg::Mut(pl) => self.place(pl, span),
                Arg::Scratch(_) => {}
                Arg::Const(_) => self.hit(span, "a constant loan"),
            }
        }
    }

    fn block(&mut self, b: &[Stmt]) {
        for s in b {
            self.stmt(s);
            if self.done() {
                return;
            }
        }
    }

    fn stmt(&mut self, s: &Stmt) {
        let span = s.span;
        if s.kind.is_02() {
            self.hit(span, format!("statement `{}`", s.kind.kind_name()));
            return;
        }
        match &s.kind {
            StmtKind::Let { rv, .. } => {
                if rv.is_02() {
                    self.hit(span, "a 0.2 rvalue");
                }
                match rv {
                    Rvalue::Use(o) | Rvalue::Coerce(o) | Rvalue::Some(o) | Rvalue::Unbox(o) | Rvalue::Unpack(o) => self.operand(o, span),
                    Rvalue::Unary { arg, .. } | Rvalue::Cast { arg, .. } => self.operand(arg, span),
                    Rvalue::Binary { lhs, rhs, .. } => {
                        self.operand(lhs, span);
                        self.operand(rhs, span);
                    }
                    Rvalue::Struct { fields: xs, .. } | Rvalue::Array(xs) | Rvalue::Variant { fields: xs, .. } => {
                        xs.iter().for_each(|o| self.operand(o, span))
                    }
                    Rvalue::Repeat { elem, .. } => self.operand(elem, span),
                    Rvalue::Load(pl) | Rvalue::Len(pl) | Rvalue::Tag(pl) => self.place(pl, span),
                    Rvalue::None => {}
                }
                if let Rvalue::Cast { to, .. } = rv {
                    if to.is_wide() {
                        self.hit(span, "a cast to a 128-bit type");
                    }
                }
            }
            StmtKind::BoundsCheck { index, place, .. } => {
                self.operand(index, span);
                self.place(place, span);
            }
            StmtKind::Assign { place, src } => {
                self.place(place, span);
                self.operand(src, span);
            }
            StmtKind::Call { args, ghost_args, .. } => {
                self.args(args, span);
                ghost_args.iter().for_each(|g| self.spec(g));
            }
            StmtKind::If { cond, then_block, else_block } => {
                self.operand(cond, span);
                self.block(then_block);
                self.block(else_block);
            }
            StmtKind::Switch { scrutinee, arms } => {
                self.operand(scrutinee, span);
                for a in arms {
                    if matches!(a.pattern, Pattern::Bind { .. }) {
                        self.hit(span, "a binding pattern");
                    }
                    self.block(&a.body);
                }
            }
            StmtKind::While { head, cond, invariants, decreases, body, .. } => {
                self.block(head);
                self.operand(cond, span);
                self.clauses(invariants);
                decreases.iter().for_each(|d| self.spec(d));
                self.block(body);
            }
            StmtKind::Return { value } => {
                if let Some(o) = value {
                    self.operand(o, span);
                }
            }
            StmtKind::Unreachable => {}
            StmtKind::Ghost(k) => self.ghost(k),
            StmtKind::Break { .. }
            | StmtKind::Continue { .. }
            | StmtKind::VariantCheck { .. }
            | StmtKind::RangeCheck { .. }
            | StmtKind::Drop { .. }
            | StmtKind::Spawn { .. }
            | StmtKind::WithLock { .. } => self.hit(span, format!("statement `{}`", s.kind.kind_name())),
        }
    }

    fn ghosts(&mut self, gs: &[GhostStmt]) {
        for g in gs {
            self.ghost(&g.kind);
        }
    }

    fn ghost(&mut self, k: &GhostKind) {
        match k {
            GhostKind::Assert { prop, .. } | GhostKind::Assume { prop } => self.spec(prop),
            GhostKind::AssertBy { prop, steps } => {
                self.spec(prop);
                self.ghosts(steps);
            }
            GhostKind::AssertForall { binders, guard, prop, steps } => {
                self.binders(binders);
                if let Some(g) = guard {
                    self.spec(g);
                }
                self.spec(prop);
                self.ghosts(steps);
            }
            GhostKind::Let { value, .. } => self.spec(value),
            GhostKind::LemmaCall { args, .. } => args.iter().for_each(|a| self.spec(a)),
            GhostKind::If { cond, then_steps, else_steps } => {
                self.spec(cond);
                self.ghosts(then_steps);
                self.ghosts(else_steps);
            }
            GhostKind::Match { scrutinee, arms } => {
                self.spec(scrutinee);
                for a in arms {
                    if matches!(a.pattern, SpecPattern::Bind { .. }) {
                        self.hit(scrutinee.span, "a binding pattern");
                    }
                    self.ghosts(&a.steps);
                }
            }
        }
    }

    fn binders(&mut self, bs: &[Binder]) {
        for b in bs {
            self.ty(&b.ty, Span::DUMMY);
            if let Some(r) = &b.range {
                self.spec(&r.0);
                self.spec(&r.1);
            }
        }
    }

    fn spec(&mut self, e: &Spec) {
        if self.done() {
            return;
        }
        let mut hit: Option<(Span, &'static str)> = None;
        makoto_validate::build::visit_spec(e, &mut |n| {
            if hit.is_some() {
                return;
            }
            if n.kind.is_02() {
                hit = Some((n.span, "a 0.2 specification term"));
            } else if n.ty.mentions_02() {
                hit = Some((n.span, "a specification term of a 0.2 type"));
            } else {
                match &n.kind {
                    SpecKind::IntMin(t) | SpecKind::IntMax(t) if t.is_wide() => hit = Some((n.span, "a 128-bit bound")),
                    SpecKind::Machine(_, t, _) if t.is_wide() => hit = Some((n.span, "a 128-bit machine operation")),
                    SpecKind::Forall(bs, _) | SpecKind::Exists(bs, _) if bs.iter().any(|b| b.ty.mentions_02()) => {
                        hit = Some((n.span, "a binder of a 0.2 type"))
                    }
                    SpecKind::Let(b, _, _) if b.ty.mentions_02() => hit = Some((n.span, "a binder of a 0.2 type")),
                    SpecKind::Match(_, arms) if arms.iter().any(|a| matches!(a.pattern, SpecPattern::Bind { .. })) => {
                        hit = Some((n.span, "a binding pattern"))
                    }
                    _ => {}
                }
            }
        });
        if let Some((span, what)) = hit {
            self.hit(span, what);
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::{enumerate_with, Rules};
    use makoto_core::{IntTy, Ty, TypeDef};
    use makoto_validate::build::*;
    use makoto_validate::validate::{require_profile_01, E_PROFILE_01};

    #[test]
    fn scalar_refinement_calls_and_quantifiers_require_rules_two_only_in_predicates() {
        let mut b = ProgramBuilder::new("profiles");
        let helper = b.add_spec_fn(SpecFnBuilder::new("main", "valid", Ty::Bool).finish(None, s_bool(true)));
        let call = s_call(helper, vec![], Ty::Bool);
        let mut f = SpecFnBuilder::new("main", "check", Ty::Bool);
        let range = f.range_binder("i", s_int(0), s_int(1));
        let body = s_forall(vec![range.clone()], call.clone());
        b.add_spec_fn(f.finish(None, body));
        let byte = Ty::Int(IntTy::U8);
        let id = b.add_refine("main", "Positive", byte.clone(), s_gt(s_lift(s_self(byte)), s_int(0)));
        let mut p = b.finish();
        require_profile_01(&p).unwrap();
        enumerate_with(&p, Rules::V1).unwrap();

        for predicate in [call, s_forall(vec![range.clone()], s_bool(true)), s_exists(vec![range], s_bool(true))] {
            let TypeDef::Refine(r) = &mut p.types[id.index()] else { unreachable!() };
            r.pred = s_and(s_bool(true), predicate);
            enumerate_with(&p, Rules::V2).unwrap();
            assert_eq!(require_profile_01(&p).unwrap_err()[0].code, E_PROFILE_01);
            assert_eq!(enumerate_with(&p, Rules::V1).unwrap_err()[0].code, "U0002");
        }
    }
}
