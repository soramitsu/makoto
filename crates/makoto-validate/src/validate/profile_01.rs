//! [0.2] The 0.1 profile gate: [`require_profile_01`].
//!
//! The validator implements the 0.2 rules (ch. 03 §6), so [`super::validate`] accepts 0.2
//! Core. The consumers of validated Core (Ukehi, the interpreter, the C back end and kamotsu's
//! pipeline) were written for 0.1 Core and still have wildcard arms that do not refuse the 0.2
//! nodes (`_handoff/takeover/L0-core-wildcards.txt`). Until the lane that owns a consumer
//! replaces those arms, the consumer's entry calls this gate after the front end, so that no
//! 0.2 node, type or shape reaches it.
//!
//! The gate refuses, with the one code [`E_PROFILE_01`] and the message form
//! `… not supported in 0.1` of L0's 0.1 validator:
//!
//! - every 0.2 node: the types of §6.1 (128-bit integers, `Box`, `Vec`, `Shared`, `Mutex`,
//!   `Atomic`, `Task`, `Map`, `Set`), linear, synthetic and payload type definitions, `partial`,
//!   the 0.2 effects, 0.2 intrinsic records (and the 0.2 form of a 0.1 host record),
//!   `Intrinsic`-origin clauses, the 0.2 statements, rvalues, projections, `Pattern::Bind`,
//!   `Arg::Const`, 128-bit constants and casts, and the 0.2 specification terms and patterns;
//! - the 0.1 shapes that 0.2 relaxes: array and slice elements that are not scalars, `Option`
//!   payloads that are not Copy, struct fields other than scalars, arrays and structs,
//!   refinements of non-scalar types, calls and quantifiers in refinement predicates,
//!   byte-string operands outside the argument of
//!   `print_str`, and loans of array elements.
//!
//! It checks the profile only; run [`super::validate`] for well-formedness. It indexes
//! defensively, so it does not panic on ill-formed Core.
use super::*;

/// Calls and quantifiers are ordinary 0.1 terms except in refinement predicates
/// (ch. 02 §7, §11.4). Both the Core gate and rules version 1 check this context.
pub fn first_02_refinement_term(r: &RefineDef) -> Option<(Span, &'static str)> {
    let mut found = None;
    crate::build::visit_spec(&r.pred, &mut |node| {
        if found.is_none() {
            found = match node.kind {
                SpecKind::Call(..) => Some((node.span, "a spec function call in a refinement predicate")),
                SpecKind::Forall(..) | SpecKind::Exists(..) => Some((node.span, "a quantifier in a refinement predicate")),
                _ => None,
            };
        }
    });
    found
}

/// Refuse every construct outside the 0.1 profile of Core (module documentation), with
/// code [`E_PROFILE_01`]. `Ok` for every program the 0.1 front end produces.
pub fn require_profile_01(p: &Program) -> Result<(), Vec<Diagnostic>> {
    let mut g = Gate { v: V::new(p), item: String::new() };
    g.program();
    if g.v.diags.is_empty() {
        Ok(())
    } else {
        Err(g.v.diags)
    }
}

struct Gate<'p> {
    v: V<'p>,
    item: String,
}

impl<'p> Gate<'p> {
    fn refuse(&mut self, span: Span, what: impl std::fmt::Display) {
        let item = self.item.clone();
        self.v.err(E_PROFILE_01, span, format!("{item}: {what}: not supported in 0.1"));
    }

    fn program(&mut self) {
        let p = self.v.p;
        for (i, d) in p.types.iter().enumerate() {
            self.item = format!("type #{i} {}", d.name());
            match d {
                TypeDef::Struct(s) => {
                    if s.linear || s.origin.is_some() {
                        self.refuse(s.span, "linear and synthetic structs");
                    }
                    for f in &s.fields {
                        self.ty(&f.ty, s.span);
                        let shape_ok = self.v.is_scalar(&f.ty) || matches!(f.ty, Ty::Array(..) | Ty::Struct(_));
                        if !shape_ok {
                            let ts = self.v.ty_s(&f.ty);
                            self.refuse(s.span, format_args!("field `{}` of type `{ts}` (fields are scalars, arrays and structs)", f.name));
                        }
                    }
                }
                TypeDef::Enum(e) => {
                    if !e.payloads.is_empty() || e.origin.is_some() {
                        self.refuse(e.span, "payload and synthetic enums");
                    }
                }
                TypeDef::Refine(r) => {
                    self.ty(&r.base, r.span);
                    if !self.v.is_scalar(&r.base) {
                        let bs = self.v.ty_s(&r.base);
                        self.refuse(r.span, format_args!("a refinement of the non-scalar type `{bs}`"));
                    }
                    if let Some((span, what)) = first_02_refinement_term(r) {
                        self.refuse(span, what);
                    }
                    self.spec(&r.pred);
                }
            }
        }
        for c in &p.consts {
            self.item = format!("const {}", c.name);
            self.ty(&c.ty, c.span);
            self.spec(&c.value);
        }
        for f in &p.spec_fns {
            self.item = format!("spec fn {}", f.name);
            self.locals(&f.locals);
            self.ty(&f.ret, f.span);
            self.clauses(&f.requires);
            f.decreases.iter().for_each(|e| self.spec(e));
            self.spec(&f.body);
        }
        for l in &p.lemmas {
            self.item = format!("lemma {}", l.name);
            self.locals(&l.locals);
            self.clauses(&l.requires);
            self.clauses(&l.ensures);
            l.decreases.iter().for_each(|e| self.spec(e));
            if let Some(steps) = &l.body {
                self.steps(steps);
            }
        }
        for f in &p.fns {
            self.item = format!("{}", f.name);
            self.func(f);
        }
        for ex in &p.examples {
            self.item = format!("example {}", ex.name);
            for a in &ex.args {
                self.spec(&a.before);
                if let Some(after) = &a.after {
                    self.spec(after);
                }
            }
            if let Some(o) = &ex.outcome {
                self.spec(o);
            }
        }
    }

    fn func(&mut self, f: &Func) {
        if f.trait_contract.is_some() {
            self.refuse(f.span, "trait method contract");
        }
        if f.partial {
            self.refuse(f.span, "`partial`");
        }
        for e in &f.effects {
            if e.is_02() {
                self.refuse(f.span, format_args!("effect `{}`", e.name()));
            }
        }
        if let Some(i) = f.intrinsic {
            if i.is_02() {
                self.refuse(f.span, format_args!("intrinsic {i:?}"));
            } else if *f != intrinsic_func(i) {
                self.refuse(f.span, format_args!("a record of intrinsic {i:?} other than its 0.1 record"));
            }
        }
        self.locals(&f.locals);
        self.ty(&f.ret, f.span);
        self.clauses(&f.requires);
        self.clauses(&f.ensures);
        f.decreases.iter().for_each(|e| self.spec(e));
        if let Some(body) = &f.body {
            self.block(body);
        }
    }

    fn locals(&mut self, locals: &[LocalDecl]) {
        for d in locals {
            self.ty(&d.ty, d.span);
        }
    }

    fn clauses(&mut self, clauses: &[Clause]) {
        for c in clauses {
            if c.origin == ClauseOrigin::Intrinsic {
                self.refuse(c.span, "an `Intrinsic`-origin clause");
            }
            self.spec(&c.prop);
        }
    }

    /// A type expression: no 0.2 constructor, scalar array and slice elements, Copy `Option`
    /// payloads. Named types are checked at their definitions.
    fn ty(&mut self, t: &Ty, span: Span) {
        match t {
            Ty::BigInt | Ty::BigUint => self.refuse(span, "arbitrary-precision integers"),
            Ty::Int(it) if it.is_wide() => self.refuse(span, "128-bit integers"),
            Ty::Box(_) | Ty::Vec(_) | Ty::Shared(_) | Ty::Mutex(_) | Ty::Atomic(_) | Ty::Task(_) => {
                self.refuse(span, "heap, lock, atomic and task types")
            }
            Ty::MathMap(..) | Ty::MathSet(_) => self.refuse(span, "`Map` and `Set`"),
            Ty::Array(e, _) | Ty::Slice(e) => {
                self.ty(e, span);
                if !self.v.is_scalar(e) {
                    let es = self.v.ty_s(e);
                    self.refuse(span, format_args!("array and slice elements of the non-scalar type `{es}`"));
                }
            }
            Ty::Option(e) => {
                self.ty(e, span);
                if !self.v.is_copy(e) {
                    let es = self.v.ty_s(e);
                    self.refuse(span, format_args!("an `Option` payload of the non-Copy type `{es}`"));
                }
            }
            Ty::Seq(e) => self.ty(e, span),
            Ty::Unit | Ty::Bool | Ty::Int(_) | Ty::Struct(_) | Ty::Enum(_) | Ty::Refined(_) | Ty::MathInt | Ty::MathNat => {}
        }
    }

    fn block(&mut self, b: &[Stmt]) {
        for s in b {
            self.stmt(s);
        }
    }

    fn stmt(&mut self, s: &Stmt) {
        let p = self.v.p;
        let span = s.span;
        if s.kind.is_02() {
            self.refuse(span, format_args!("`{}`", s.kind.kind_name()));
            return;
        }
        match &s.kind {
            StmtKind::Let { rv, .. } => self.rvalue(rv, span),
            StmtKind::BoundsCheck { index, place, .. } => {
                self.operand(index, span, false);
                self.place(place, span);
            }
            StmtKind::Assign { place, src } => {
                self.place(place, span);
                self.operand(src, span, false);
            }
            StmtKind::Call { callee: Callee::Fn(g), args, ghost_args, .. } => {
                let print_str = p.fns.get(g.index()).is_some_and(|f| f.intrinsic == Some(Intrinsic::PrintStr));
                for (k, a) in args.iter().enumerate() {
                    match a {
                        Arg::Value(o) => self.operand(o, span, print_str && k == 0),
                        Arg::Shared(pl) | Arg::Mut(pl) => {
                            self.place(pl, span);
                            if pl.proj.iter().any(|x| matches!(x, Proj::Index(_))) {
                                self.refuse(span, format_args!("argument {k}: a loan of an array element"));
                            }
                        }
                        Arg::Scratch(_) => {}
                        Arg::Const(_) => self.refuse(span, format_args!("argument {k}: a loan of a constant")),
                    }
                }
                ghost_args.iter().for_each(|e| self.spec(e));
            }
            StmtKind::If { cond, then_block, else_block } => {
                self.operand(cond, span, false);
                self.block(then_block);
                self.block(else_block);
            }
            StmtKind::Switch { scrutinee, arms } => {
                self.operand(scrutinee, span, false);
                for a in arms {
                    if let Pattern::Bind { variant, .. } = &a.pattern {
                        self.refuse(span, format_args!("a binding pattern on variant {variant}"));
                    }
                    self.block(&a.body);
                }
            }
            StmtKind::While { head, cond, invariants, decreases, body, .. } => {
                self.block(head);
                self.operand(cond, span, false);
                self.clauses(invariants);
                decreases.iter().for_each(|e| self.spec(e));
                self.block(body);
            }
            StmtKind::Return { value } => {
                if let Some(o) = value {
                    self.operand(o, span, false);
                }
            }
            StmtKind::Unreachable => {}
            StmtKind::Ghost(k) => self.ghost(k),
            // Refused above.
            StmtKind::Break { .. }
            | StmtKind::Continue { .. }
            | StmtKind::VariantCheck { .. }
            | StmtKind::RangeCheck { .. }
            | StmtKind::Drop { .. }
            | StmtKind::Spawn { .. }
            | StmtKind::WithLock { .. } => {}
        }
    }

    fn rvalue(&mut self, rv: &Rvalue, span: Span) {
        if rv.is_02() {
            let what = match rv {
                Rvalue::Tag(_) => "`Tag`",
                Rvalue::Unbox(_) => "`Unbox`",
                Rvalue::Unpack(_) => "`Unpack`",
                _ => "a variant with payload fields",
            };
            self.refuse(span, what);
            return;
        }
        match rv {
            Rvalue::Use(o) | Rvalue::Coerce(o) | Rvalue::Unary { arg: o, .. } | Rvalue::Some(o) | Rvalue::Unbox(o) | Rvalue::Unpack(o) => {
                self.operand(o, span, false)
            }
            Rvalue::Binary { lhs, rhs, .. } => {
                self.operand(lhs, span, false);
                self.operand(rhs, span, false);
            }
            Rvalue::Cast { arg, to, .. } => {
                self.operand(arg, span, false);
                if to.is_wide() {
                    self.refuse(span, format_args!("cast to {to}: 128-bit integers"));
                }
            }
            Rvalue::Load(pl) | Rvalue::Len(pl) | Rvalue::Tag(pl) => self.place(pl, span),
            Rvalue::Struct { fields, .. } | Rvalue::Array(fields) | Rvalue::Variant { fields, .. } => {
                fields.iter().for_each(|o| self.operand(o, span, false))
            }
            Rvalue::Repeat { elem, .. } => self.operand(elem, span, false),
            Rvalue::None => {}
        }
    }

    /// `bytes_ok`: the operand is the argument of `print_str`.
    fn operand(&mut self, o: &Operand, span: Span, bytes_ok: bool) {
        match o {
            Operand::Const(ConstVal::BigInt { .. }) => self.refuse(span, "arbitrary-precision integer constant"),
            Operand::Const(ConstVal::Int { ty, .. }) if ty.is_wide() => self.refuse(span, format_args!("{ty} constant: 128-bit integers")),
            Operand::Const(ConstVal::Bytes(_)) if !bytes_ok => self.refuse(span, "a byte-string constant outside the argument of print_str"),
            Operand::Copy(_) | Operand::Move(_) | Operand::Const(_) => {}
        }
    }

    fn place(&mut self, pl: &Place, span: Span) {
        for x in &pl.proj {
            let what = match x {
                Proj::Deref => "a `Deref` projection",
                Proj::Variant(_) => "a `Variant` projection",
                Proj::Range(..) => "a `Range` projection",
                Proj::Field(_) | Proj::Index(_) => continue,
            };
            self.refuse(span, what);
        }
    }

    fn steps(&mut self, steps: &[GhostStmt]) {
        for g in steps {
            self.ghost(&g.kind);
        }
    }

    fn ghost(&mut self, k: &GhostKind) {
        match k {
            GhostKind::Assert { prop, .. } | GhostKind::Assume { prop } => self.spec(prop),
            GhostKind::AssertBy { prop, steps } => {
                self.spec(prop);
                self.steps(steps);
            }
            GhostKind::AssertForall { binders, guard, prop, steps } => {
                binders.iter().for_each(|b| self.binder(b));
                if let Some(g) = guard {
                    self.spec(g);
                }
                self.spec(prop);
                self.steps(steps);
            }
            GhostKind::Let { value, .. } => self.spec(value),
            GhostKind::LemmaCall { args, .. } => args.iter().for_each(|e| self.spec(e)),
            GhostKind::If { cond, then_steps, else_steps } => {
                self.spec(cond);
                self.steps(then_steps);
                self.steps(else_steps);
            }
            GhostKind::Match { scrutinee, arms } => {
                self.spec(scrutinee);
                for a in arms {
                    self.spec_pattern(&a.pattern, scrutinee.span);
                    self.steps(&a.steps);
                }
            }
        }
    }

    fn binder(&mut self, b: &Binder) {
        self.ty(&b.ty, Span::DUMMY);
        if let Some(r) = &b.range {
            self.spec(&r.0);
            self.spec(&r.1);
        }
    }

    fn spec_pattern(&mut self, pat: &SpecPattern, span: Span) {
        match pat {
            SpecPattern::Bind { variant, .. } => self.refuse(span, format_args!("a binding pattern on variant {variant}")),
            SpecPattern::Some(Some(b)) => self.binder(b),
            SpecPattern::Some(None)
            | SpecPattern::None
            | SpecPattern::Variant(_)
            | SpecPattern::Int(_)
            | SpecPattern::Bool(_)
            | SpecPattern::Wildcard => {}
        }
    }

    /// Every node of `e` (`visit_spec` reaches the nodes of binder ranges too).
    fn spec(&mut self, e: &Spec) {
        crate::build::visit_spec(e, &mut |n| self.spec_node(n));
    }

    /// One node: its type, a 0.2 term, a wide machine type, the types of its binders, its
    /// patterns.
    fn spec_node(&mut self, n: &Spec) {
        self.ty(&n.ty, n.span);
        if n.kind.is_02() {
            let what = match &n.kind {
                SpecKind::Variant(..) => "a variant with a payload",
                SpecKind::BigBits(..) => "arbitrary-precision bitwise terms",
                _ => "`Map`, `Set`, tag and capacity terms",
            };
            self.refuse(n.span, what);
            return;
        }
        match &n.kind {
            SpecKind::IntMin(t) | SpecKind::IntMax(t) | SpecKind::Machine(_, t, _) if t.is_wide() => {
                self.refuse(n.span, format_args!("{t}: 128-bit integers"))
            }
            SpecKind::Let(b, _, _) => self.ty(&b.ty, n.span),
            SpecKind::Forall(bs, _) | SpecKind::Exists(bs, _) => bs.iter().for_each(|b| self.ty(&b.ty, n.span)),
            SpecKind::Match(_, arms) => arms.iter().for_each(|a| self.spec_pattern(&a.pattern, n.span)),
            _ => {}
        }
    }
}
