//! Well-formedness for data built only from well-formed inputs.
//!
//! Check a restricted grammar of validated Core, then independently rebuild
//! the exact logical conclusion and every required parameter hypothesis.
//! This is a range proof. No statement about the locations of keys, the
//! contents of a map, or the truth of a user-defined predicate follows.
use super::DefinitionBodies;
use crate::render::{struct_def, wf, Env, Rn};
use crate::term::{Bid, Carrier, Pat, Term};
use crate::Goal;
use makoto_core::{BoundId, Program, Spec, SpecFn, SpecKind as K, SpecPattern, Ty};

const DEPTH: usize = 64;
const NODES: usize = 32768;
const MAX_RULES: usize = 64;

#[derive(Clone, Debug)]
pub(super) struct Rule {
    params: Vec<(Bid, Carrier)>,
    required: Vec<Term>,
    claim: Term,
}

impl DefinitionBodies {
    pub(super) fn add_structural(&mut self, p: &Program, f: &SpecFn) {
        if self.structural.len() == MAX_RULES
            || f.params.len() > 32
            || !matches!(f.ret, Ty::MathMap(..) | Ty::Struct(_))
        {
            return;
        }
        let Some(def) = self.declaration_body(&f.name.module, &f.name.name) else {
            return;
        };
        let mut proof = Range {
            p,
            defs: self,
            remaining: NODES,
            calls: Vec::new(),
        };
        if !proof.function(f, 0) {
            return;
        }

        let mut env = Env {
            cur: vec![None; f.locals.len()],
            ..Default::default()
        };
        let mut params = Vec::new();
        let mut required = Vec::new();
        for (id, (v, c)) in f.params.iter().zip(&def.params) {
            let t = &f.locals[id.index()].ty;
            env.cur[id.index()] = Some(Term::Var(*v));
            params.push((*v, c.clone()));
            let Ok(h) = wf(p, t, &Term::Var(*v), 0, f.span) else {
                return;
            };
            if !h.is_true() {
                required.push(h);
            }
        }
        env.old = env.cur.clone();
        let Ok(raw) = Rn::new(p, &env, false).data(&f.body) else {
            return;
        };
        let Ok(claim) = wf(p, &f.ret, &raw, 0, f.span) else {
            return;
        };
        if !claim.is_true() {
            self.structural.push(Rule {
                params,
                required,
                claim,
            });
        }
    }

    /// Match a regenerated theorem, including all its input guards. Extra
    /// hypotheses may be ignored, but no part of the claim may be omitted.
    pub fn structural_result(&self, goal: &Goal) -> bool {
        self.structural.iter().any(|r| r.matches(goal))
    }
}

struct Range<'a> {
    p: &'a Program,
    defs: &'a DefinitionBodies,
    remaining: usize,
    calls: Vec<&'a SpecFn>,
}

impl<'a> Range<'a> {
    fn visit(&mut self, depth: usize) -> bool {
        if depth > DEPTH || self.remaining == 0 {
            return false;
        }
        self.remaining -= 1;
        true
    }

    fn function(&mut self, f: &'a SpecFn, depth: usize) -> bool {
        if !self.visit(depth) || f.body.ty != f.ret || f.params.len() > 32 {
            return false;
        }
        if self.calls.iter().any(|g| g.name == f.name) {
            // The only permitted cycle is the self-call of an admitted
            // guarded fold. Its off-domain result is the empty map.
            return f.recursive && self.calls.last().is_some_and(|g| g.name == f.name);
        }
        if f.recursive {
            if !matches!(f.ret, Ty::MathMap(..))
                || !self.defs.countdowns.contains(&f.name.module, &f.name.name)
            {
                return false;
            }
            // The canonical definition supplies the parameter guards. Check
            // the off-domain value in that same admitted equation as well.
            let Some(def) = self.defs.recursive_body(&f.name.module, &f.name.name) else {
                return false;
            };
            let fallback = match &def.term {
                Term::Dite(_, _, _, no) | Term::CDite(_, _, _, _, no) => no,
                _ => return false,
            };
            if !matches!(fallback.as_ref(), Term::App(h, xs)
                if **h == Term::Const("@Makoto.V2.Map.empty") && xs.len() == 2)
            {
                return false;
            }
        }
        self.calls.push(f);
        let ok = self.data(&f.body, &mut Vec::new(), depth + 1);
        self.calls.pop();
        ok
    }

    // Seq.get returns the *carrier* default out of range. Fixed arrays of
    // positive length and refinements in particular need not admit it.
    fn default_ok(&mut self, ty: &Ty, depth: usize) -> bool {
        if !self.visit(depth) {
            return false;
        }
        match ty {
            Ty::Unit
            | Ty::Bool
            | Ty::MathInt
            | Ty::BigInt
            | Ty::BigUint
            | Ty::Int(_)
            | Ty::Seq(_)
            | Ty::Vec(_)
            | Ty::Option(_)
            | Ty::MathMap(..)
            | Ty::Array(_, 0) => true,
            Ty::Struct(id) => struct_def(self.p, *id, makoto_base::Span::DUMMY)
                .is_ok_and(|s| s.fields.iter().all(|f| self.default_ok(&f.ty, depth + 1))),
            _ => false,
        }
    }

    fn data(&mut self, s: &Spec, scope: &mut Vec<(BoundId, Ty)>, depth: usize) -> bool {
        if !self.visit(depth) {
            return false;
        }
        let d = depth + 1;
        let Some(&f) = self.calls.last() else {
            return false;
        };
        match &s.kind {
            K::Local(id) => {
                f.params.contains(id) && f.locals.get(id.index()).is_some_and(|l| l.ty == s.ty)
            }
            K::Bound(id) => scope
                .iter()
                .rev()
                .find(|(b, _)| b == id)
                .is_some_and(|(_, t)| *t == s.ty),
            K::If(_, yes, no) => {
                yes.ty == s.ty
                    && no.ty == s.ty
                    && self.data(yes, scope, d)
                    && self.data(no, scope, d)
            }
            K::Let(b, value, body) => {
                // An unbounded integer has no range predicate. For example,
                // a hash used only to select a bucket can be arbitrary.
                if b.ty != value.ty
                    || body.ty != s.ty
                    || (b.ty != Ty::MathInt && !self.data(value, scope, d))
                {
                    return false;
                }
                scope.push((b.id, b.ty.clone()));
                let ok = self.data(body, scope, d);
                scope.pop();
                ok
            }
            K::Match(value, arms) => {
                let Ty::Option(inner) = &value.ty else {
                    return false;
                };
                if !self.data(value, scope, d) || arms.len() != 2 {
                    return false;
                }
                let (mut some, mut none) = (false, false);
                for arm in arms {
                    let before = scope.len();
                    match &arm.pattern {
                        SpecPattern::Some(b) => {
                            some = true;
                            if let Some(v) = b {
                                if v.ty != **inner {
                                    return false;
                                }
                                scope.push((v.id, v.ty.clone()));
                            }
                        }
                        SpecPattern::None => none = true,
                        _ => return false,
                    }
                    let ok = arm.body.ty == s.ty && self.data(&arm.body, scope, d);
                    scope.truncate(before);
                    if !ok {
                        return false;
                    }
                }
                some && none
            }
            K::Call(id, args) => {
                let Some(g) = self.p.spec_fns.get(id.index()) else {
                    return false;
                };
                if g.ret != s.ty || g.params.len() != args.len() || !self.function(g, d) {
                    return false;
                }
                // Every recursive map declaration is totalized by testing
                // *all* its parameter guards and returning empty on failure.
                // Nonrecursive definitions have no such domain check.
                g.params.iter().zip(args).all(|(v, a)| {
                    g.locals.get(v.index()).is_some_and(|l| l.ty == a.ty)
                        && (g.recursive || self.data(a, scope, d))
                })
            }
            K::Field(base, i) => {
                let Ty::Struct(id) = base.ty.spec_field_base().base(self.p) else {
                    return false;
                };
                struct_def(self.p, *id, s.span)
                    .ok()
                    .and_then(|r| r.fields.get(*i as usize))
                    .is_some_and(|field| field.ty == s.ty)
                    && self.data(base, scope, d)
            }
            K::View(value) => {
                matches!((&value.ty, &s.ty), (Ty::Vec(e), Ty::Seq(t)) if e == t)
                    && self.data(value, scope, d)
            }
            K::SeqIndex(xs, _) => {
                matches!(&xs.ty, Ty::Seq(e) | Ty::Array(e, _) | Ty::Vec(e) if **e == s.ty)
                    && self.default_ok(&s.ty, d)
                    && self.data(xs, scope, d)
            }
            K::MapEmpty => matches!(s.ty, Ty::MathMap(..)),
            K::MapInsert(m, k, v) => {
                matches!(&s.ty, Ty::MathMap(a,b) if **a == k.ty && **b == v.ty)
                    && m.ty == s.ty
                    && self.data(m, scope, d)
                    && self.data(k, scope, d)
                    && self.data(v, scope, d)
            }
            K::MapRemove(m, _) => {
                m.ty == s.ty && matches!(s.ty, Ty::MathMap(..)) && self.data(m, scope, d)
            }
            K::Array(xs) => matches!(&s.ty, Ty::Array(t,n) if *n as usize == xs.len()
                && xs.iter().all(|x| x.ty == **t && self.data(x, scope, d))),
            K::SeqLit(xs) => matches!(&s.ty, Ty::Vec(t) | Ty::Seq(t) if xs.len() <= NODES
                && xs.iter().all(|x| x.ty == **t && self.data(x, scope, d))),
            K::Struct(id, xs) => {
                if s.ty != Ty::Struct(*id) {
                    return false;
                }
                let Ok(r) = struct_def(self.p, *id, s.span) else {
                    return false;
                };
                r.fields.len() == xs.len()
                    && r.fields
                        .iter()
                        .zip(xs)
                        .all(|(field, x)| field.ty == x.ty && self.data(x, scope, d))
            }
            _ => false,
        }
    }
}

// Freshly regenerated formulas use different binder identities. Compare
// trees under an injective scope map. Printed names are never used.
struct Scope {
    ids: Vec<(Bid, Bid)>,
    remaining: usize,
}

impl Rule {
    fn matches(&self, g: &Goal) -> bool {
        if self.params.len() != g.binders.len() || self.required.len() > g.hyps.len() {
            return false;
        }
        let mut sc = Scope {
            ids: vec![],
            remaining: 4 * NODES,
        };
        for ((a, t), b) in self.params.iter().zip(&g.binders) {
            if *t != b.carrier || !sc.bind(*a, b.bv.id) {
                return false;
            }
        }
        self.required
            .iter()
            .zip(&g.hyps)
            .all(|(a, b)| sc.same(a, &b.term, 0))
            && sc.same(&self.claim, &g.claim, 0)
    }
}

impl Scope {
    fn bind(&mut self, a: Bid, b: Bid) -> bool {
        if self.ids.iter().any(|(x, y)| a == *x || b == *y) {
            return false;
        }
        self.ids.push((a, b));
        true
    }

    fn same(&mut self, a: &Term, b: &Term, depth: usize) -> bool {
        use Term::*;
        if self.remaining == 0 || depth > 2 * DEPTH {
            return false;
        }
        self.remaining -= 1;
        let d = depth + 1;
        match (a, b) {
            (Var(x), Var(y)) => self.ids.contains(&(*x, *y)),
            (App(f, xs), App(g, ys)) => {
                xs.len() == ys.len()
                    && self.same(f, g, d)
                    && xs.iter().zip(ys).all(|(x, y)| self.same(x, y, d))
            }
            (Infix(o, x, y), Infix(p, u, v)) => o == p && self.same(x, u, d) && self.same(y, v, d),
            (Proj(x, n), Proj(y, m)) => n == m && self.same(x, y, d),
            (Not(x), Not(y)) | (Neg(x), Neg(y)) | (BNot(x), BNot(y)) => self.same(x, y, d),
            (Forall(x, t, p), Forall(y, u, q)) => {
                if t != u || !self.bind(x.id, y.id) {
                    return false;
                }
                let ok = self.same(p, q, d);
                self.ids.pop();
                ok
            }
            (Ite(x, y, z), Ite(u, v, w)) => {
                self.same(x, u, d) && self.same(y, v, d) && self.same(z, w, d)
            }
            (CIte(t, x, y, z), CIte(s, u, v, w)) => {
                t == s && self.same(x, u, d) && self.same(y, v, d) && self.same(z, w, d)
            }
            (StructLit(t, xs), StructLit(u, ys)) => {
                t == u
                    && xs.len() == ys.len()
                    && xs
                        .iter()
                        .zip(ys)
                        .all(|((i, x), (j, y))| i == j && self.same(x, y, d))
            }
            (ListLit(t, xs), ListLit(u, ys)) => {
                t == u && xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| self.same(x, y, d))
            }
            (Match(v, xs), Match(w, ys)) => {
                self.same(v, w, d)
                    && xs.len() == ys.len()
                    && xs.iter().zip(ys).all(|((p, x), (q, y))| {
                        let n = self.ids.len();
                        match (p, q) {
                            (Pat::Some(Some(i)), Pat::Some(Some(j))) if self.bind(i.id, j.id) => {}
                            (Pat::None, Pat::None)
                            | (Pat::Some(None), Pat::Some(None))
                            | (Pat::Wild, Pat::Wild) => {}
                            _ => return false,
                        }
                        let ok = self.same(x, y, d);
                        self.ids.truncate(n);
                        ok
                    })
            }
            (
                SpecFn { .. }
                | Const(_)
                | Type(_)
                | Int(_)
                | Nat(_)
                | BTrue
                | BFalse
                | Unit
                | True
                | False
                | NoneLit(_)
                | Ctor { .. },
                _,
            ) => a == b,
            _ => false,
        }
    }
}

/// Bounded alpha-equivalence with only the supplied outer variables in scope.
pub(super) fn same_under(a: &Term, b: &Term, outer: &[(Bid, Bid)]) -> bool {
    let mut scope = Scope {
        ids: vec![],
        remaining: NODES,
    };
    outer.iter().all(|&(x, y)| scope.bind(x, y)) && scope.same(a, b, 0)
}
