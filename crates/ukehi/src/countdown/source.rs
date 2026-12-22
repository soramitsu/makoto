//! Project the original Core into the small language used for termination.
//! Every child is retained even when its operation has no arithmetic meaning
//! here. In particular no let is inlined or erased before inspecting its RHS.
use super::{Budget, LIMIT};
use crate::term::{app, infix, seq_get, seq_len, Bv, Carrier, Op, Term};
use makoto_core::{BoundId, LocalId, Program, Spec, SpecBinOp as B, SpecKind};
use std::collections::BTreeMap;

pub(super) struct Source<'a> {
    pub program: &'a Program,
    pub params: BTreeMap<LocalId, Bv>,
    pub bound: BTreeMap<BoundId, Bv>,
    pub budget: Budget,
}

fn opaque(args: Vec<Term>) -> Term {
    app(Term::Const("core-opaque"), args)
}

impl Source<'_> {
    pub fn term(&mut self, t: &Spec, depth: usize) -> Result<Term, &'static str> {
        self.budget.visit(depth)?;
        let d = depth + 1;
        let mut child = |t: &Spec| self.term(t, d);
        use SpecKind::*;
        Ok(match &t.kind {
            Local(id) => self
                .params
                .get(id)
                .map(Bv::var)
                .ok_or("unexpected nonparameter local in countdown")?,
            Bound(id) => self
                .bound
                .get(id)
                .map(Bv::var)
                .ok_or("unbound countdown value")?,
            Int(s) => {
                if let Ok(n) = s.parse::<i128>() {
                    crate::term::int(n)
                } else {
                    opaque(vec![])
                }
            }
            Bool(true) => Term::True,
            Bool(false) => Term::False,
            Lift(a) | Coerce(a) | View(a) => child(a)?,
            Not(a) => Term::Not(Box::new(child(a)?)),
            Neg(a) => Term::Neg(Box::new(child(a)?)),
            Binary(op, a, b) => infix(
                match op {
                    B::Add => Op::Add,
                    B::Sub => Op::Sub,
                    B::Mul => Op::Mul,
                    B::Div => Op::Div,
                    B::Mod => Op::Mod,
                    B::Eq => Op::Eq,
                    B::Ne => Op::Ne,
                    B::Lt => Op::Lt,
                    B::Le => Op::Le,
                    B::Gt => Op::Gt,
                    B::Ge => Op::Ge,
                    B::And => Op::And,
                    B::Or => Op::Or,
                    B::Implies => Op::Imp,
                    B::Iff => Op::Iff,
                },
                child(a)?,
                child(b)?,
            ),
            If(c, a, b) => Term::Ite(
                Box::new(child(c)?),
                Box::new(child(a)?),
                Box::new(child(b)?),
            ),
            Let(b, v, body) => {
                if b.range.is_some() {
                    return Err("unsupported ranged let in countdown");
                }
                let rhs = child(v)?;
                let var = Bv::new("let");
                if self.bound.insert(b.id, var.clone()).is_some() {
                    return Err("colliding countdown binder");
                }
                let body = self.term(body, d)?;
                self.bound.remove(&b.id);
                // The termination traversal uses the binder's identity and its
                // expression only. Core validation checked the carrier.
                Term::Let(var, Carrier::Int, Box::new(rhs), Box::new(body))
            }
            Call(id, args) => {
                let callee = self
                    .program
                    .spec_fns
                    .get(id.index())
                    .ok_or("unknown countdown callee")?;
                let head = Term::SpecFn {
                    module: callee.name.module.clone(),
                    name: callee.name.name.clone(),
                };
                app(head, self.args(args, d)?)
            }
            SeqLen(s) => seq_len(child(s)?),
            SeqIndex(s, i) => seq_get(child(s)?, child(i)?),
            SeqSubrange(s, a, b) => app(
                Term::Const("Makoto.Seq.subrange"),
                vec![child(s)?, child(a)?, child(b)?],
            ),
            Forall(bs, body) | Exists(bs, body) => {
                let mut children = vec![];
                if bs.len() > 128 {
                    return Err(LIMIT);
                }
                for b in bs {
                    if let std::option::Option::Some(r) = &b.range {
                        children.push(self.term(&r.0, d)?);
                        children.push(self.term(&r.1, d)?);
                    }
                    if self.bound.insert(b.id, Bv::new("quantified")).is_some() {
                        return Err("colliding countdown binder");
                    }
                }
                children.push(self.term(body, d)?);
                for b in bs {
                    self.bound.remove(&b.id);
                }
                // Do not extract positive facts from under a quantifier.
                opaque(children)
            }
            Match(..) => return Err("unsupported pattern in countdown source"),
            SeqUpdate(a, b, c) => opaque(vec![child(a)?, child(b)?, child(c)?]),
            SeqPush(a, b) | SeqConcat(a, b) => opaque(vec![child(a)?, child(b)?]),
            Old(a) | Field(a, _) | Repeat(a, _) | Some(a) => opaque(vec![child(a)?]),
            SeqLit(xs) | Array(xs) | Struct(_, xs) | Machine(_, _, xs) | BigBits(_, xs) => opaque(self.args(xs, d)?),
            SelfValue | Result | Unit | IntMin(_) | IntMax(_) | SeqEmpty | None => opaque(vec![]),
            Variant(_, _, payload) if payload.is_empty() => opaque(vec![]),
            // Collections supply no arithmetic facts, including cardinality.
            // Keep every operand so a recursive call in any position must
            // decrease under its actual guard in both structural walks.
            MapEmpty | SetEmpty => opaque(vec![]),
            MapDom(s) | SetLen(s) => opaque(vec![child(s)?]),
            MapRemove(m, k) | MapGet(m, k) | SetInsert(m, k) | SetRemove(m, k) | SetContains(m, k) => {
                opaque(vec![child(m)?, child(k)?])
            }
            MapInsert(m, k, v) => opaque(vec![child(m)?, child(k)?, child(v)?]),
            Variant(..) | Tag(_) | Capacity(_) => return Err("unsupported operation in countdown source"),
        })
    }
    fn args(&mut self, args: &[Spec], d: usize) -> Result<Vec<Term>, &'static str> {
        let mut out = vec![];
        for a in args {
            out.push(self.term(a, d)?);
        }
        Ok(out)
    }
}
