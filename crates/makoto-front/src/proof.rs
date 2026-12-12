//! Proof code (ch. 02 §8): `assert` with hints, `assert … by { }`, `assert forall … by { }`,
//! `assume`, proof `let`, lemma and axiom calls, proof `if` and `match`, lowered to Core ghost
//! statements.

use crate::body::{ItemCx, ValueDef, Var, R};
use crate::codes;
use crate::patterns::check_patterns;
use crate::spec::SMode;
use crate::types::Pos;
use makoto_core::*;
use makoto_syntax::ast::{self, BinaryOp, ExprKind, HintKind, ProofStepKind};

impl<'e, 'a> ItemCx<'e, 'a> {
    /// `assert φ;`, `assert φ by <hint>;`, `assert φ by { … };` and
    /// `assert forall |x̄| G ==> P by { … };` (the last only for an unparenthesised `forall`).
    pub fn ghost_assert(&mut self, a: &ast::AssertStmt, m: SMode) -> R<GhostKind> {
        let hint = match &a.hint {
            None => Hint::Auto,
            Some(h) => match &h.kind {
                HintKind::Auto => Hint::Auto,
                HintKind::Arith => Hint::Arith,
                HintKind::Bits => Hint::Bits,
                HintKind::Compute => Hint::Compute,
                HintKind::Unfold(paths) => {
                    let mut ids = Vec::new();
                    for p in paths {
                        match self.resolve_value(p)? {
                            ValueDef::SpecFn(i) if self.env.spec_template(i) => {
                                self.err(codes::CANNOT_INFER_TYPE_ARGUMENTS, p.span, "an unfold hint must identify a concrete spec function");
                                return Err(());
                            }
                            ValueDef::SpecFn(i) => ids.push(self.env.spec_id(i)),
                            _ => {
                                self.err(codes::WRONG_KIND, p.span, format!("`unfold` names spec functions, and `{}` is not one", p.name.name));
                                return Err(());
                            }
                        }
                    }
                    Hint::Unfold(ids)
                }
                HintKind::Block(pb) => {
                    if let ExprKind::Quant(q) = &a.expr.expr.kind {
                        if q.kind == ast::QuantKind::Forall {
                            return self.assert_forall(q, pb, m);
                        }
                    }
                    let prop = self.spec_bool(&a.expr.expr, m);
                    let steps = self.proof_steps(pb, m);
                    return Ok(GhostKind::AssertBy { prop: prop?, steps: steps? });
                }
            },
        };
        let prop = self.spec_bool(&a.expr.expr, m)?;
        Ok(GhostKind::Assert { prop, hint })
    }

    fn assert_forall(&mut self, q: &ast::Quant, pb: &ast::ProofBlock, m: SMode) -> R<GhostKind> {
        let mark = self.scope_mark();
        let r = (|| -> R<GhostKind> {
            let binders = self.spec_binders(&q.binders, m)?;
            let (guard, prop) = match &q.body.kind {
                ExprKind::Binary { op: BinaryOp::Implies, lhs, rhs, .. } => {
                    let g = self.spec_bool(lhs, m);
                    let p = self.spec_bool(rhs, m);
                    (Some(g?), p?)
                }
                _ => (None, self.spec_bool(&q.body, m)?),
            };
            let steps = self.proof_steps(pb, m)?;
            Ok(GhostKind::AssertForall { binders, guard, prop, steps })
        })();
        self.scope_reset(mark);
        r
    }

    /// The steps of a proof block, in a scope of their own.
    pub fn proof_steps(&mut self, pb: &ast::ProofBlock, m: SMode) -> R<Vec<GhostStmt>> {
        let mark = self.scope_mark();
        let r = self.proof_steps_inline(pb, m);
        self.scope_reset(mark);
        r
    }

    /// The steps of a proof block in the current scope (the caller resets it).
    pub fn proof_steps_inline(&mut self, pb: &ast::ProofBlock, m: SMode) -> R<Vec<GhostStmt>> {
        let mut out = Vec::new();
        let mut failed = false;
        for st in &pb.steps {
            match self.proof_step(st, m) {
                Ok(kind) => out.push(GhostStmt { kind, site: Site(0), span: st.span }),
                Err(()) => failed = true,
            }
        }
        if failed {
            Err(())
        } else {
            Ok(out)
        }
    }

    fn proof_step(&mut self, st: &ast::ProofStep, m: SMode) -> R<GhostKind> {
        match &st.kind {
            ProofStepKind::Assert(a) => self.ghost_assert(a, m),
            ProofStepKind::Assume(e) => Ok(GhostKind::Assume { prop: self.spec_bool(&e.expr, m)? }),
            ProofStepKind::Let(l) => {
                let r = match &l.ty {
                    Some(t) => match self.env.resolve_type(self.cx, t) {
                        Ok(ty) if self.env.check_formation(&ty, Pos::Spec, t.span) => self.spec_at(&l.init.expr, &ty, m),
                        _ => Err(()),
                    },
                    None => self.spec(&l.init.expr, None, m).and_then(|v| match v.ty.clone() {
                        Ty::Slice(et) => self.spec_coerce(v, &Ty::Seq(et), l.init.span()),
                        _ => Ok(v),
                    }),
                };
                match r {
                    Ok(value) => {
                        let dst = self.add_local(&l.name.name, value.ty.clone(), true, false, l.name.span);
                        self.bind(&l.name.name, Var::Local(dst));
                        Ok(GhostKind::Let { dst, value })
                    }
                    Err(()) => {
                        self.bind(&l.name.name, Var::Poisoned);
                        Err(())
                    }
                }
            }
            ProofStepKind::Call(lc) => self.lemma_call(lc, st.span, m),
            ProofStepKind::If(pi) => self.proof_if(pi, m),
            ProofStepKind::Match(pm) => {
                let s = self.spec(&pm.scrutinee.expr, None, m)?;
                let pats: Vec<&ast::Pattern> = pm.arms.iter().map(|a| &a.pattern).collect();
                let cx = self.cx;
                let resolved = check_patterns(self.env, cx, &s.ty, &pats, st.span)?;
                let spats = self.spec_patterns(&s.ty, resolved);
                let mut arms = Vec::new();
                let mut failed = false;
                for (a, pattern) in pm.arms.iter().zip(spats) {
                    let mark = self.scope_mark();
                    if let SpecPattern::Some(Some(b)) = &pattern {
                        self.bind(&b.name, Var::Bound(b.id, b.ty.clone()));
                    }
                    let steps = self.proof_steps(&a.body, m);
                    self.scope_reset(mark);
                    match steps {
                        Ok(steps) => arms.push(GhostArm { pattern, steps }),
                        Err(()) => failed = true,
                    }
                }
                if failed {
                    return Err(());
                }
                Ok(GhostKind::Match { scrutinee: s, arms })
            }
        }
    }

    fn proof_if(&mut self, pi: &ast::ProofIf, m: SMode) -> R<GhostKind> {
        let cond = self.spec_bool(&pi.cond.expr, m);
        let then_steps = self.proof_steps(&pi.then_block, m);
        let else_steps = match &pi.else_branch {
            None => Ok(Vec::new()),
            Some(ast::ProofElse::Block(b)) => self.proof_steps(b, m),
            Some(ast::ProofElse::If(x)) => self.proof_if(x, m).map(|k| vec![GhostStmt { kind: k, site: Site(0), span: x.span }]),
        };
        Ok(GhostKind::If { cond: cond?, then_steps: then_steps?, else_steps: else_steps? })
    }

    fn lemma_call(&mut self, lc: &ast::LemmaCall, span: makoto_base::Span, m: SMode) -> R<GhostKind> {
        let idx = match self.resolve_value(&lc.callee)? {
            ValueDef::Lemma(i) => i,
            ValueDef::Fn(_) | ValueDef::Intrinsic(_) => {
                self.err(codes::EXEC_IN_SPEC, lc.callee.span, format!("`{}` is an executable function and cannot be called from proof code", lc.callee.name.name));
                return Err(());
            }
            _ => {
                self.err(codes::WRONG_KIND, lc.callee.span, format!("only lemmas and axioms are called as proof steps, and `{}` is not one", lc.callee.name.name));
                return Err(());
            }
        };
        let idx = if self.env.lemma_template(idx) { self.instance_for_lemma(idx, lc)? } else { idx };
        let params = self.env.force_lemma_sig(idx)?;
        if params.len() != lc.args.len() {
            self.err(codes::BAD_ARGUMENTS, span, format!("`{}` takes {} arguments, {} given", lc.callee.name.name, params.len(), lc.args.len()));
            return Err(());
        }
        let mut args = Vec::new();
        let mut failed = false;
        for (a, (_, _, t)) in lc.args.iter().zip(&params) {
            match self.spec_at(&a.expr, t, m) {
                Ok(s) => args.push(s),
                Err(()) => failed = true,
            }
        }
        if failed {
            return Err(());
        }
        Ok(GhostKind::LemmaCall { lemma: self.env.lemma_id(idx), args })
    }
}
