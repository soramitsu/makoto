//! The symbolic execution of one item (`kotowari/04-verification.md` §2): versions, facts,
//! joins, calls, loops, ghost statements and the well-definedness judgment, raising each
//! obligation with its canonical goal.

use crate::model::*;
use crate::names::{self, shape, R};
use crate::render::*;
use crate::term::*;
use makoto_base::Span;
use makoto_core::*;
use makoto_validate::pretty;
use std::collections::{BTreeMap, BTreeSet};

mod snapshot;

/// Where an obligation is attributed (and how it is ordered, ch. 04 §1.3).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Key {
    /// A declaration obligation raised before the body.
    Decl,
    /// An obligation of the statement at this site.
    Site(u32),
    /// A declaration obligation raised after the body (a lemma's conclusions).
    End,
}

/// An obligation before its identity is assigned.
pub(crate) struct Draft {
    pub key: Key,
    pub class: Class,
    pub span: Span,
    pub description: String,
    pub hint: Option<Hint>,
    pub goal: Goal,
}

/// The symbolic state at a program point.
#[derive(Clone)]
pub(crate) struct State {
    pub binders: Vec<GoalBinder>,
    pub facts: Vec<Hyp>,
    /// The current version of each local (`None`: uninitialized or moved).
    pub cur: Vec<Option<Term>>,
    /// Logical variables in scope for bound occurrences (`assert forall`, pattern payloads).
    pub bound: BTreeMap<u32, Term>,
}

impl State {
    pub fn new(nlocals: usize) -> State {
        State { binders: Vec::new(), facts: Vec::new(), cur: vec![None; nlocals], bound: BTreeMap::new() }
    }

    pub fn fact(&mut self, term: Term, origin: impl Into<String>) {
        self.facts.push(Hyp { term, origin: origin.into() });
    }

    fn mark(&self) -> (usize, usize) {
        (self.binders.len(), self.facts.len())
    }

    fn truncate(&mut self, m: (usize, usize)) {
        self.binders.truncate(m.0);
        self.facts.truncate(m.1);
    }
}

/// Which item the executor works on, for self-recursion.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum This {
    Fn(FnId),
    Lemma(LemmaId),
    Other,
}

pub(crate) struct Exec<'p> {
    pub p: &'p Program,
    pub locals: &'p [LocalDecl],
    /// The entry snapshot: what `old(·)` and entry-valued formals denote.
    pub entry: Vec<Option<Term>>,
    pub this: This,
    next_version: Vec<u32>,
    pub drafts: Vec<Draft>,
    pub case_bindings: BTreeMap<u32, BTreeMap<usize, Term>>,
    /// [0.2] The loops being executed, innermost last (ch. 04 §9.7).
    loops: Vec<LoopFrame>,
    /// [0.2] In a dispatch function `{fn#d}::call` (ch. 04 §9.5): the span of the statement
    /// being executed, which the front end sets to the first coercion of the arm's function.
    /// Goals raised by a statement of a dispatch function carry it, not a clause's span.
    dispatch_span: Option<Option<Span>>,
}

/// [0.2] A loop being executed: what a `Continue` re-establishes, and the `Break` edges of
/// its exit join (ch. 04 §9.7).
struct LoopFrame {
    site: u32,
    invs: Vec<Clause>,
    measure: Vec<Spec>,
    /// The measure at the pre-head state (`m₀`); empty in a partial function (§9.10).
    m0: Vec<Term>,
    /// Whether the loop's `head` is being executed: no `Break` or `Continue` names a loop
    /// from its own head (ch. 03 §6.2).
    in_head: bool,
    /// The states at the `Break` statements that exit this loop, in pre-order of their sites.
    breaks: Vec<State>,
}

fn site_key(site: Site) -> Key {
    Key::Site(site.0)
}

/// `a ≠ b`
fn ne(a: Term, b: Term) -> Term {
    infix(Op::Ne, a, b)
}

/// The lexicographic descent claim of ch. 02 §3.2: the disjunction over `j` of the
/// conjunction of `new[k] = old[k]` (`k < j`), `0 ≤ old[j]` and `new[j] < old[j]`.
pub(crate) fn descent_claim(new: &[Term], old: &[Term]) -> Term {
    let mut disjuncts = Vec::new();
    for j in 0..new.len().min(old.len()) {
        let mut parts = Vec::new();
        for k in 0..j {
            parts.push(eq(new[k].clone(), old[k].clone()));
        }
        parts.push(le(int(0), old[j].clone()));
        parts.push(lt(new[j].clone(), old[j].clone()));
        disjuncts.push(conj_keep(parts));
    }
    disj(disjuncts)
}

impl<'p> Exec<'p> {
    pub fn new(p: &'p Program, locals: &'p [LocalDecl], this: This) -> Exec<'p> {
        let dispatch = matches!(this, This::Fn(f) if p.fns.get(f.index()).is_some_and(|f| names::is_dispatch_name(&f.name.name)));
        Exec {
            p,
            locals,
            entry: vec![None; locals.len()],
            this,
            next_version: vec![0; locals.len()],
            drafts: Vec::new(),
            case_bindings: BTreeMap::new(),
            loops: Vec::new(),
            dispatch_span: dispatch.then_some(None),
        }
    }

    /// [0.2] Whether the item is a partial function (ch. 04 §9.10): no `termination` goals,
    /// no `m₀`, no descent for self-calls.
    fn partial(&self) -> bool {
        matches!(self.this, This::Fn(f) if self.p.fns.get(f.index()).is_some_and(|f| f.partial))
    }

    fn desc(&self, e: &Spec) -> String {
        pretty::spec(self.p, self.locals, e)
    }

    fn local_name(&self, l: LocalId) -> String {
        match self.locals.get(l.index()) {
            Some(d) => names::local_source(&d.origin),
            None => format!("local #{}", l.0),
        }
    }

    fn decl(&self, l: LocalId, span: Span) -> R<&'p LocalDecl> {
        self.locals.get(l.index()).ok_or_else(|| shape(span, format!("local #{} does not exist", l.0)))
    }

    // ---------------------------------------------------------------------------------------
    // Binders, facts, obligations

    /// Allocate version `k` of a local explicitly (entry versions, declaration goals).
    pub fn alloc_at(&mut self, st: &mut State, l: LocalId, k: u32, why: &str, span: Span) -> R<Term> {
        let d = self.decl(l, span)?;
        let bv = Bv::new(names::version(&d.origin, k, span)?);
        let c = carrier(self.p, &d.ty, span)?;
        st.binders.push(GoalBinder { bv: bv.clone(), carrier: c, source: format!("`{}`, version {k}: {why}", self.local_name(l)) });
        st.cur[l.index()] = Some(bv.var());
        if self.next_version[l.index()] <= k {
            self.next_version[l.index()] = k + 1;
        }
        Ok(bv.var())
    }

    /// Allocate the next version of a local from the item-wide allocator.
    pub fn alloc(&mut self, st: &mut State, l: LocalId, why: &str, span: Span) -> R<Term> {
        let k = *self.next_version.get(l.index()).ok_or_else(|| shape(span, format!("local #{} does not exist", l.0)))?;
        self.alloc_at(st, l, k, why, span)
    }

    /// Open a logical variable (a call symbol, a quantifier or pattern variable, `r0`,
    /// `self0`) and append it to the goal's binder context.
    pub fn open(&mut self, st: &mut State, spelling: String, c: Carrier, source: String) -> Bv {
        let bv = Bv::new(spelling);
        st.binders.push(GoalBinder { bv: bv.clone(), carrier: c, source });
        bv
    }

    /// Add the nontrivial `wf` of a value as a fact.
    pub fn wf_fact(&self, st: &mut State, t: &Ty, v: &Term, origin: &str, span: Span) -> R<()> {
        let w = wf(self.p, t, v, 0, span)?;
        if !w.is_true() {
            st.fact(w, origin.to_string());
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    pub fn raise(&mut self, st: &State, key: Key, class: Class, span: Span, description: String, hint: Option<Hint>, claim: Term) {
        let span = match self.dispatch_span {
            Some(Some(at)) => at,
            _ => span,
        };
        self.drafts.push(Draft {
            key,
            class,
            span,
            description,
            hint,
            goal: Goal { binders: st.binders.clone(), hyps: st.facts.clone(), claim },
        });
    }

    pub fn env(&self, st: &State) -> Env {
        Env { cur: st.cur.clone(), old: self.entry.clone(), result: None, self_val: None, bound: st.bound.clone() }
    }

    fn prop_in(&self, env: &Env, old: bool, e: &Spec) -> R<Term> {
        Rn::new(self.p, env, old).prop(e)
    }

    fn data_in(&self, env: &Env, old: bool, e: &Spec) -> R<Term> {
        Rn::new(self.p, env, old).data(e)
    }

    // ---------------------------------------------------------------------------------------
    // Well-definedness (ch. 02 §5, ch. 04 §1.3)

    /// Raise the `spec_wf` and `refinement` obligations of `e` under the facts of `st`. Facts
    /// and logical variables opened while visiting `e` are discarded afterwards.
    pub fn wd_top(&mut self, st: &mut State, env: &mut Env, e: &Spec, key: Key) -> R<()> {
        let m = st.mark();
        let bound = env.bound.clone();
        let r = self.wd(st, env, false, e, key);
        st.truncate(m);
        env.bound = bound;
        r
    }

    fn wd(&mut self, st: &mut State, env: &mut Env, old: bool, e: &Spec, key: Key) -> R<()> {
        let p = self.p;
        let span = e.span;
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
            | SpecKind::None => Ok(()),
            SpecKind::Variant(_, _, payload) => {
                for x in payload {
                    self.wd(st, env, old, x, key)?;
                }
                Ok(())
            }
            SpecKind::Tag(a) | SpecKind::Capacity(a) => self.wd(st, env, old, a, key),
            SpecKind::MapEmpty | SpecKind::SetEmpty => Ok(()),
            SpecKind::MapDom(a) | SpecKind::SetLen(a) => self.wd(st, env, old, a, key),
            SpecKind::MapInsert(a, b, c) => {
                self.wd(st, env, old, a, key)?;
                self.wd(st, env, old, b, key)?;
                self.wd(st, env, old, c, key)
            }
            SpecKind::MapRemove(a, b) | SpecKind::MapGet(a, b) | SpecKind::SetInsert(a, b)
            | SpecKind::SetRemove(a, b) | SpecKind::SetContains(a, b) => {
                self.wd(st, env, old, a, key)?;
                self.wd(st, env, old, b, key)
            }
            SpecKind::Old(a) => self.wd(st, env, true, a, key),
            SpecKind::Lift(a)
            | SpecKind::View(a)
            | SpecKind::Not(a)
            | SpecKind::Neg(a)
            | SpecKind::Field(a, _)
            | SpecKind::SeqLen(a)
            | SpecKind::Some(a)
            | SpecKind::Repeat(a, _) => self.wd(st, env, old, a, key),
            SpecKind::Coerce(a) => {
                self.wd(st, env, old, a, key)?;
                let v = self.data_in(env, old, a)?;
                let what = format!("`{}` has type `{}`", self.desc(a), pretty::ty(p, &e.ty));
                self.coerce_obligations(st, &a.ty, &e.ty, &v, key, span, &what)?;
                self.wf_fact(st, &e.ty, &v, &format!("established by the coercion of `{}`", self.desc(a)), span)
            }
            SpecKind::Binary(op, a, b) => {
                self.wd(st, env, old, a, key)?;
                match op {
                    SpecBinOp::And | SpecBinOp::Implies | SpecBinOp::Or => {
                        let m = st.mark();
                        let pa = self.prop_in(env, old, a)?;
                        let (g, why) = if *op == SpecBinOp::Or {
                            (not(pa), format!("the left operand of `||` is false: `{}`", self.desc(a)))
                        } else {
                            (pa, format!("the left operand holds: `{}`", self.desc(a)))
                        };
                        st.fact(g, why);
                        let r = self.wd(st, env, old, b, key);
                        st.truncate(m);
                        r
                    }
                    SpecBinOp::Div | SpecBinOp::Mod => {
                        self.wd(st, env, old, b, key)?;
                        let bt = self.data_in(env, old, b)?;
                        self.raise(st, key, Class::SpecWf, span, format!("divisor of `{}` is not zero", self.desc(e)), None, ne(bt, int(0)));
                        Ok(())
                    }
                    _ => self.wd(st, env, old, b, key),
                }
            }
            SpecKind::Machine(op, t, args) => {
                for x in args {
                    self.wd(st, env, old, x, key)?;
                }
                if *op == MachineOp::Cast {
                    let arg = args.first().ok_or_else(|| shape(span, "cast without operand"))?;
                    let value = self.data_in(env, old, arg)?;
                    self.raise(st, key, Class::SpecWf, span, format!("cast is representable in `{t}`"), None, range_claim(value, *t));
                }
                if matches!(op, MachineOp::Shl | MachineOp::ShlWrap | MachineOp::Shr) {
                    let (a, k) = match (args.first(), args.get(1)) {
                        (Some(a), Some(k)) => (a, k),
                        _ => return Err(shape(span, "shift with fewer than two operands")),
                    };
                    let kt = self.data_in(env, old, k)?;
                    self.raise(st, key, Class::SpecWf, span, format!("shift count of `{}` is below {}", self.desc(e), t.bits()), None, lt(kt.clone(), int(t.bits())));
                    if *op == MachineOp::Shl {
                        let at = self.data_in(env, old, a)?;
                        let kc = const_count(spec_literal(k).as_ref(), *t);
                        let v = shl_value(at, kt, kc);
                        self.raise(st, key, Class::SpecWf, span, format!("`{}` is representable in `{}`", self.desc(e), t), None, range_claim(v, *t));
                    }
                }
                Ok(())
            }
            SpecKind::SeqIndex(s, i) | SpecKind::SeqUpdate(s, i, _) => {
                self.wd(st, env, old, s, key)?;
                self.wd(st, env, old, i, key)?;
                if let SpecKind::SeqUpdate(_, _, v) = &e.kind {
                    self.wd(st, env, old, v, key)?;
                }
                let st_ = self.data_in(env, old, s)?;
                let it = self.data_in(env, old, i)?;
                let claim = conj_keep(vec![le(int(0), it.clone()), lt(it, seq_len(elements(p, &s.ty, st_)))]);
                self.raise(st, key, Class::SpecWf, span, format!("index of `{}` is in range", self.desc(e)), None, claim);
                Ok(())
            }
            SpecKind::SeqSubrange(s, a, b) => {
                self.wd(st, env, old, s, key)?;
                self.wd(st, env, old, a, key)?;
                self.wd(st, env, old, b, key)?;
                let (sv, av, bv) = (self.data_in(env, old, s)?, self.data_in(env, old, a)?, self.data_in(env, old, b)?);
                let claim = conj_keep(vec![le(int(0), av.clone()), le(av, bv.clone()), le(bv, seq_len(elements(p, &s.ty, sv)))]);
                self.raise(st, key, Class::SpecWf, span, format!("bounds of `{}` are in range", self.desc(e)), None, claim);
                Ok(())
            }
            SpecKind::SeqPush(a, b) | SpecKind::SeqConcat(a, b) => {
                self.wd(st, env, old, a, key)?;
                self.wd(st, env, old, b, key)
            }
            SpecKind::SeqLit(xs) | SpecKind::Array(xs) | SpecKind::Struct(_, xs) => {
                for x in xs {
                    self.wd(st, env, old, x, key)?;
                }
                Ok(())
            }
            SpecKind::Call(f, args) => {
                for a in args {
                    self.wd(st, env, old, a, key)?;
                }
                let sf = p.spec_fns.get(f.index()).ok_or_else(|| shape(span, "call of a missing spec function"))?;
                let mut cur = vec![None; sf.locals.len()];
                if sf.params.len() != args.len() {
                    return Err(shape(span, "spec function call with the wrong number of arguments"));
                }
                let mut ts = Vec::new();
                for (pl, a) in sf.params.iter().zip(args) {
                    let t = self.data_in(env, old, a)?;
                    *cur.get_mut(pl.index()).ok_or_else(|| shape(span, "spec function parameter out of range"))? = Some(t.clone());
                    ts.push(t);
                }
                let cenv = Env { cur: cur.clone(), old: cur, ..Env::default() };
                // One `spec_wf` claim per clause, in clause order (ch. 04 §1.3).
                for (j, req) in sf.requires.iter().enumerate() {
                    let claim = Rn::new(p, &cenv, false).prop(&req.prop)?;
                    self.raise(st, key, Class::SpecWf, span, format!("`{}` satisfies requires clause {} of `{}`", self.desc(e), j + 1, sf.name), None, claim);
                }
                // The result's `wf`, licensed by the callee's result obligation under its domain.
                let call = app(spec_fn_term(sf, span)?, ts);
                let v = if is_bool(p, &sf.ret) { app1("Makoto.toBool", call) } else { call };
                self.wf_fact(st, &sf.ret, &v, &format!("result of `{}`, under its domain", sf.name), span)
            }
            SpecKind::If(c, a, b) => {
                self.wd(st, env, old, c, key)?;
                let ct = self.prop_in(env, old, c)?;
                let m = st.mark();
                st.fact(ct.clone(), format!("the condition holds: `{}`", self.desc(c)));
                let r = self.wd(st, env, old, a, key);
                st.truncate(m);
                r?;
                st.fact(not(ct), format!("the condition fails: `{}`", self.desc(c)));
                let r = self.wd(st, env, old, b, key);
                st.truncate(m);
                r
            }
            SpecKind::Match(s, arms) => {
                self.wd(st, env, old, s, key)?;
                let sv = self.data_in(env, old, s)?;
                let mut tests = Vec::new();
                for arm in arms {
                    let m = st.mark();
                    let saved = env.bound.clone();
                    let r = self.open_arm(st, env, s, &sv, &arm.pattern, &mut tests, span).and_then(|_| self.wd(st, env, old, &arm.body, key));
                    st.truncate(m);
                    env.bound = saved;
                    r?;
                }
                Ok(())
            }
            SpecKind::Let(b, v, body) => {
                self.wd(st, env, old, v, key)?;
                let vt = self.data_in(env, old, v)?;
                let saved = env.bound.insert(b.id.0, vt);
                let r = self.wd(st, env, old, body, key);
                restore(&mut env.bound, b.id.0, saved);
                r
            }
            SpecKind::Forall(bs, body) | SpecKind::Exists(bs, body) => {
                let m = st.mark();
                let saved = env.bound.clone();
                let r = (|| -> R<()> {
                    self.open_spec_binders(st, env, old, bs, key, span)?;
                    self.wd(st, env, old, body, key)
                })();
                st.truncate(m);
                env.bound = saved;
                r
            }
        }
    }

    /// Open quantifier (or `assert forall`) binders into the goal context, left to right: a
    /// bounded binder first owes the definedness of its endpoints in the preceding scope,
    /// then is opened with the fact `lo ≤ x ∧ x < hi`; a typed binder is opened under its
    /// nontrivial `wf`.
    fn open_spec_binders(&mut self, st: &mut State, env: &mut Env, old: bool, bs: &[Binder], key: Key, span: Span) -> R<()> {
        for b in bs {
            match &b.range {
                Some(r) => {
                    self.wd(st, env, old, &r.0, key)?;
                    self.wd(st, env, old, &r.1, key)?;
                    let lo = self.data_in(env, old, &r.0)?;
                    let hi = self.data_in(env, old, &r.1)?;
                    let bv = self.open(st, names::bound(b.id.0, &b.name, span)?, Carrier::Int, format!("bound variable `{}`", b.name));
                    env.bound.insert(b.id.0, bv.var());
                    st.fact(and(le(lo, bv.var()), lt(bv.var(), hi)), format!("range of `{}`", b.name));
                }
                None => {
                    let c = carrier(self.p, &b.ty, span)?;
                    let bv = self.open(st, names::bound(b.id.0, &b.name, span)?, c, format!("bound variable `{}`", b.name));
                    env.bound.insert(b.id.0, bv.var());
                    self.wf_fact(st, &b.ty, &bv.var(), &format!("well-formedness of `{}`", b.name), span)?;
                }
            }
        }
        Ok(())
    }

    /// The `termination` goals of a recursive spec function (round-5 rule): at every
    /// syntactic self-call of the body, in pre-order, the raw descent of the measure at the
    /// call's arguments below the measure at the parameters, under the domain facts in `st`
    /// and the evaluation-context facts of ch. 02 §5 at that call — branch conditions, left
    /// operands of short-circuit operators, binder ranges and `wf`, match-arm facts. A `let`
    /// contributes no guard to its initializer.
    pub fn self_calls(&mut self, st: &mut State, env: &mut Env, e: &Spec, me: SpecFnId, sf: &SpecFn) -> R<()> {
        let p = self.p;
        let span = e.span;
        let key = Key::Decl;
        match &e.kind {
            SpecKind::Call(f, args) => {
                if *f == me {
                    if sf.params.len() != args.len() {
                        return Err(shape(span, "self-call with the wrong number of arguments"));
                    }
                    let mut cur = vec![None; sf.locals.len()];
                    for (pl, a) in sf.params.iter().zip(args) {
                        *cur.get_mut(pl.index()).ok_or_else(|| shape(span, "parameter out of range"))? = Some(self.data_in(env, false, a)?);
                    }
                    let cenv = Env { cur: cur.clone(), old: cur, ..Env::default() };
                    let oenv = Env { cur: self.entry.clone(), old: self.entry.clone(), ..Env::default() };
                    let mut new = Vec::new();
                    let mut old = Vec::new();
                    for m in &sf.decreases {
                        new.push(Rn::new(p, &cenv, false).data(m)?);
                        old.push(Rn::new(p, &oenv, false).data(m)?);
                    }
                    self.raise(st, key, Class::Termination, span, format!("the measure of `{}` decreases at the self-call `{}`", sf.name, self.desc(e)), None, descent_claim(&new, &old));
                }
                for a in args {
                    self.self_calls(st, env, a, me, sf)?;
                }
                Ok(())
            }
            SpecKind::Binary(op @ (SpecBinOp::And | SpecBinOp::Implies | SpecBinOp::Or), a, b) => {
                self.self_calls(st, env, a, me, sf)?;
                let pa = self.prop_in(env, false, a)?;
                let m = st.mark();
                st.fact(if *op == SpecBinOp::Or { not(pa) } else { pa }, format!("evaluation context of `{}`", self.desc(b)));
                let r = self.self_calls(st, env, b, me, sf);
                st.truncate(m);
                r
            }
            SpecKind::If(c, a, b) => {
                self.self_calls(st, env, c, me, sf)?;
                let ct = self.prop_in(env, false, c)?;
                let m = st.mark();
                st.fact(ct.clone(), format!("the condition holds: `{}`", self.desc(c)));
                let r = self.self_calls(st, env, a, me, sf);
                st.truncate(m);
                r?;
                st.fact(not(ct), format!("the condition fails: `{}`", self.desc(c)));
                let r = self.self_calls(st, env, b, me, sf);
                st.truncate(m);
                r
            }
            SpecKind::Match(s, arms) => {
                self.self_calls(st, env, s, me, sf)?;
                let sv = self.data_in(env, false, s)?;
                let mut tests = Vec::new();
                for arm in arms {
                    let m = st.mark();
                    let saved = env.bound.clone();
                    let r = self.open_arm(st, env, s, &sv, &arm.pattern, &mut tests, span).and_then(|_| self.self_calls(st, env, &arm.body, me, sf));
                    st.truncate(m);
                    env.bound = saved;
                    r?;
                }
                Ok(())
            }
            SpecKind::Let(b, v, body) => {
                self.self_calls(st, env, v, me, sf)?;
                let vt = self.data_in(env, false, v)?;
                let saved = env.bound.insert(b.id.0, vt);
                let r = self.self_calls(st, env, body, me, sf);
                restore(&mut env.bound, b.id.0, saved);
                r
            }
            SpecKind::Forall(bs, body) | SpecKind::Exists(bs, body) => {
                let m = st.mark();
                let saved = env.bound.clone();
                let r = (|| -> R<()> {
                    for b in bs {
                        match &b.range {
                            Some(rg) => {
                                self.self_calls(st, env, &rg.0, me, sf)?;
                                self.self_calls(st, env, &rg.1, me, sf)?;
                                let lo = self.data_in(env, false, &rg.0)?;
                                let hi = self.data_in(env, false, &rg.1)?;
                                let bv = self.open(st, names::bound(b.id.0, &b.name, span)?, Carrier::Int, format!("bound variable `{}`", b.name));
                                env.bound.insert(b.id.0, bv.var());
                                st.fact(and(le(lo, bv.var()), lt(bv.var(), hi)), format!("range of `{}`", b.name));
                            }
                            None => {
                                let c = carrier(p, &b.ty, span)?;
                                let bv = self.open(st, names::bound(b.id.0, &b.name, span)?, c, format!("bound variable `{}`", b.name));
                                env.bound.insert(b.id.0, bv.var());
                                self.wf_fact(st, &b.ty, &bv.var(), &format!("well-formedness of `{}`", b.name), span)?;
                            }
                        }
                    }
                    self.self_calls(st, env, body, me, sf)
                })();
                st.truncate(m);
                env.bound = saved;
                r
            }
            _ => {
                for c in spec_children(e) {
                    self.self_calls(st, env, c, me, sf)?;
                }
                Ok(())
            }
        }
    }

    /// Open the facts of a specification match arm: its tag test, then for `Some(x)` the
    /// payload variable, the payload equation and the payload's nontrivial `wf` (A1 §8.3).
    #[allow(clippy::too_many_arguments)]
    fn open_arm(&mut self, st: &mut State, env: &mut Env, s: &Spec, sv: &Term, pat: &SpecPattern, tests: &mut Vec<Term>, span: Span) -> R<()> {
        let p = self.p;
        let tag = self.spec_tag(sv, &s.ty, pat, tests, span)?;
        tests.push(tag.clone());
        st.fact(tag, format!("`{}` matches the arm's pattern", self.desc(s)));
        if let SpecPattern::Some(Some(b)) = pat {
            let pty = match s.ty.base(p) {
                Ty::Option(t) => (**t).clone(),
                _ => return Err(shape(span, "`Some` pattern on a non-Option")),
            };
            let bv = self.open(st, names::bound(b.id.0, &b.name, span)?, carrier(p, &pty, span)?, format!("pattern variable `{}`", b.name));
            env.bound.insert(b.id.0, bv.var());
            st.fact(eq(sv.clone(), app1("some", bv.var())), format!("payload of `{}`", self.desc(s)));
            self.wf_fact(st, &pty, &bv.var(), &format!("well-formedness of the payload `{}`", b.name), span)?;
        }
        for (id, v) in self.spec_binds(st, sv, &s.ty, pat, &format!("payload of `{}`", self.desc(s)), span)? {
            env.bound.insert(id, v);
        }
        Ok(())
    }

    /// [0.2] The payload variables of a specification `Bind` pattern (ch. 04 §9.3): for each
    /// present binder `i` of variant `k`, a fresh variable, the equation with the payload
    /// (`b = field_k_i(sv)` for an enum, `sv = some b` for an `Option`, as A1 §8.3), and the
    /// payload's nontrivial `wf`. Returns the bound ids and their variables.
    fn spec_binds(&mut self, st: &mut State, sv: &Term, sty: &Ty, pat: &SpecPattern, origin: &str, span: Span) -> R<Vec<(u32, Term)>> {
        let p = self.p;
        let SpecPattern::Bind { variant, binders } = pat else { return Ok(Vec::new()) };
        let mut out = Vec::new();
        for (i, b) in binders.iter().enumerate() {
            let Some(b) = b else { continue };
            let (proj, pty) = payload_of(p, sty, sv.clone(), *variant, i as u32, span)?;
            let bv = self.open(st, names::bound(b.id.0, &b.name, span)?, carrier(p, &pty, span)?, format!("pattern variable `{}`", b.name));
            let equation = match sty.base(p) {
                Ty::Option(_) => eq(sv.clone(), app1("some", bv.var())),
                _ => eq(bv.var(), proj),
            };
            st.fact(equation, origin.to_string());
            self.wf_fact(st, &pty, &bv.var(), &format!("well-formedness of the payload `{}`", b.name), span)?;
            out.push((b.id.0, bv.var()));
        }
        Ok(out)
    }

    /// The tag test of a specification pattern (as for `Switch`, A1 §8.3).
    fn spec_tag(&self, sv: &Term, sty: &Ty, pat: &SpecPattern, earlier: &[Term], span: Span) -> R<Term> {
        Ok(match pat {
            SpecPattern::Some(_) => eq(app1("Option.isSome", sv.clone()), Term::BTrue),
            SpecPattern::None => eq(app1("Option.isSome", sv.clone()), Term::BFalse),
            SpecPattern::Variant(k) => match sty.base(self.p) {
                Ty::Enum(_) => has_variant(self.p, sty, sv.clone(), *k, span)?,
                _ => return Err(shape(span, "variant pattern on a non-enum")),
            },
            SpecPattern::Int(n) => eq(sv.clone(), Term::Int(parse_int(n).ok_or_else(|| shape(span, "integer pattern"))?)),
            SpecPattern::Bool(b) => eq(sv.clone(), if *b { Term::BTrue } else { Term::BFalse }),
            SpecPattern::Wildcard => conj_keep(earlier.iter().map(|t| not(t.clone())).collect()),
            SpecPattern::Bind { variant, .. } => has_variant(self.p, sty, sv.clone(), *variant, span)?,
        })
    }

    /// The `refinement` obligations of a coercion from `src` to `dst` at the value `v`, base
    /// to outermost, each available to the next (ch. 02 §7).
    #[allow(clippy::too_many_arguments)]
    pub fn coerce_obligations(&mut self, st: &mut State, src: &Ty, dst: &Ty, v: &Term, key: Key, span: Span, what: &str) -> R<()> {
        let preds = missing_preds(self.p, src, dst, span)?;
        let m = st.mark();
        for q in preds {
            let claim = pred_claim(self.p, q, v, span)?;
            let name = match q {
                Pred::Nat => "nat".to_string(),
                Pred::Named(id) => self.p.ty(id).name().to_string(),
            };
            self.raise(st, key, Class::Refinement, span, format!("{what}: predicate of `{name}`"), None, claim.clone());
            st.fact(claim, format!("predicate of `{name}`, just established"));
        }
        st.truncate(m);
        Ok(())
    }

    // ---------------------------------------------------------------------------------------
    // Executable statements

    pub fn block(&mut self, st: State, b: &[Stmt]) -> R<Option<State>> {
        let mut cur = Some(st);
        for s in b {
            match cur {
                None => return Err(shape(s.span, "a statement follows one that never completes normally")),
                Some(state) => cur = self.stmt(state, s)?,
            }
        }
        Ok(cur)
    }

    fn operand(&self, st: &State, o: &Operand, span: Span) -> R<Term> {
        match o {
            Operand::Copy(l) | Operand::Move(l) => st
                .cur
                .get(l.index())
                .and_then(|t| t.clone())
                .ok_or_else(|| shape(span, format!("operand `{}` is not initialized", self.local_name(*l)))),
            Operand::Const(c) => const_term(c, span),
        }
    }

    fn operand_ty(&self, o: &Operand, span: Span) -> R<Ty> {
        match o {
            Operand::Copy(l) | Operand::Move(l) => Ok(self.decl(*l, span)?.ty.clone()),
            Operand::Const(ConstVal::Unit) => Ok(Ty::Unit),
            Operand::Const(ConstVal::Bool(_)) => Ok(Ty::Bool),
            Operand::Const(ConstVal::Int { ty, .. }) => Ok(Ty::Int(*ty)),
            Operand::Const(ConstVal::Bytes(_)) => Err(shape(span, "a byte string outside `print_str`")),
        }
    }

    fn int_ty(&self, o: &Operand, span: Span) -> R<IntTy> {
        self.operand_ty(o, span)?.as_int(self.p).ok_or_else(|| shape(span, "integer operation on a non-integer operand"))
    }

    fn describe_operand(&self, o: &Operand) -> String {
        pretty::operand(self.locals, o)
    }

    fn place(&self, st: &State, pl: &Place, span: Span) -> R<(Term, Ty)> {
        let t = st
            .cur
            .get(pl.local.index())
            .and_then(|t| t.clone())
            .ok_or_else(|| shape(span, format!("place root `{}` is not initialized", self.local_name(pl.local))))?;
        let ty = self.decl(pl.local, span)?.ty.clone();
        self.project(st, t, ty, &pl.proj, span)
    }

    /// The component of the value `t` of type `ty` at `proj`, with its type.
    fn project(&self, st: &State, mut t: Term, mut ty: Ty, proj: &[Proj], span: Span) -> R<(Term, Ty)> {
        let mut it = proj.iter();
        while let Some(pr) = it.next() {
            match pr {
                Proj::Field(i) => {
                    let sid = match ty.base(self.p) {
                        Ty::Struct(id) => *id,
                        _ => return Err(shape(span, "field projection from a non-struct place")),
                    };
                    let (f, fty) = field_name(self.p, sid, *i, span)?;
                    t = Term::Proj(Box::new(t), f);
                    ty = fty;
                }
                // [0.2] `Box` and `Shared` are erased (A1 §11.1): `Deref` is the identity.
                Proj::Deref => {
                    ty = match ty.base(self.p) {
                        Ty::Box(e) | Ty::Shared(e) => (**e).clone(),
                        _ => return Err(shape(span, "`Deref` of a place that is neither a Box nor a Shared")),
                    };
                }
                // [0.2] `Variant(k)` then `Field(i)`: the projector `field_k_i` (ch. 04 §9.3).
                Proj::Variant(k) => {
                    let Some(Proj::Field(i)) = it.next() else {
                        return Err(shape(span, "a variant projection not followed by a payload field"));
                    };
                    let (v, fty) = payload_of(self.p, &ty, t, *k, *i, span)?;
                    t = v;
                    ty = fty;
                }
                Proj::Index(l) => {
                    let idx = self.operand(st, &Operand::Copy(*l), span)?;
                    let el = match ty.base(self.p) {
                        Ty::Array(e, _) | Ty::Slice(e) | Ty::Vec(e) => (**e).clone(),
                        _ => return Err(shape(span, "index projection from a non-array place")),
                    };
                    t = seq_get(elements(self.p, &ty, t), idx);
                    ty = el;
                }
                Proj::Range(..) => return Err(shape(span, "a range projection outside a loan")),
            }
        }
        Ok((t, ty))
    }

    /// The root rebuilt with the component at `proj` replaced by `v` (A1 §6.1).
    fn update(&self, st: &State, root: Term, ty: &Ty, proj: &[Proj], v: Term, span: Span) -> R<Term> {
        self.rebuild(st, root, ty, proj, v, span, false)
    }

    /// [0.2] The write-back of a loan (ch. 04 §9.3 step 4): as [`Self::update`], but through
    /// an index by `Makoto.V2.list_set r i cw` and through a range by
    /// `Makoto.V2.list_splice r lo hi cw`. A 0.1 loan has field projections only, so its
    /// write-back is unchanged.
    fn loan_update(&self, st: &State, root: Term, ty: &Ty, proj: &[Proj], v: Term, span: Span) -> R<Term> {
        self.rebuild(st, root, ty, proj, v, span, true)
    }

    /// The value at a lent place (ch. 04 §9.3, entry snapshot): `place`, with a final range
    /// read as `Makoto.V2.list_slice r lo hi`.
    fn loan_read(&self, st: &State, pl: &Place, span: Span) -> R<(Term, Ty)> {
        match pl.proj.split_last() {
            Some((Proj::Range(lo, hi), prefix)) => {
                let (t, ty) = self.place(st, &Place { local: pl.local, proj: prefix.to_vec() }, span)?;
                let el = match ty.base(self.p) {
                    Ty::Array(e, _) | Ty::Slice(e) | Ty::Vec(e) => (**e).clone(),
                    _ => return Err(shape(span, "range projection from a non-array place")),
                };
                let (a, b) = (self.operand(st, &Operand::Copy(*lo), span)?, self.operand(st, &Operand::Copy(*hi), span)?);
                Ok((app(Term::Const("Makoto.V2.list_slice"), vec![elements(self.p, &ty, t), a, b]), Ty::Slice(Box::new(el))))
            }
            _ => self.place(st, pl, span),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn rebuild(&self, st: &State, root: Term, ty: &Ty, proj: &[Proj], v: Term, span: Span, loan: bool) -> R<Term> {
        let update = |root: Term, ty: &Ty, proj: &[Proj], v: Term| self.rebuild(st, root, ty, proj, v, span, loan);
        // Updating a component of a vector only changes its elements. A whole
        // vector replacement (e.g. reserve) must instead take the new capacity.
        if let Ty::Vec(el) = ty.base(self.p) {
            if matches!(proj.first(), Some(Proj::Index(_) | Proj::Range(..))) {
                let xs = elements(self.p, ty, root.clone());
                let changed = update(xs, &Ty::Slice(el.clone()), proj, v)?;
                return Ok(Term::StructUpdate(Box::new(root), "elems".into(), Box::new(changed)));
            }
        }
        match proj.split_first() {
            None => Ok(v),
            Some((Proj::Field(i), rest)) => {
                let sid = match ty.base(self.p) {
                    Ty::Struct(id) => *id,
                    _ => return Err(shape(span, "field projection from a non-struct place")),
                };
                let (f, fty) = field_name(self.p, sid, *i, span)?;
                let inner = update(Term::Proj(Box::new(root.clone()), f.clone()), &fty, rest, v)?;
                Ok(Term::StructUpdate(Box::new(root), f, Box::new(inner)))
            }
            Some((Proj::Index(l), rest)) => {
                let idx = self.operand(st, &Operand::Copy(*l), span)?;
                let el = match ty.base(self.p) {
                    Ty::Array(e, _) | Ty::Slice(e) | Ty::Vec(e) => (**e).clone(),
                    _ => return Err(shape(span, "index projection from a non-array place")),
                };
                let inner = update(seq_get(root.clone(), idx.clone()), &el, rest, v)?;
                let helper = if loan { "Makoto.V2.list_set" } else { "Makoto.Seq.update" };
                Ok(app(Term::Const(helper), vec![root, idx, inner]))
            }
            Some((Proj::Deref, rest)) => {
                let inner_ty = match ty.base(self.p) {
                    Ty::Box(e) | Ty::Shared(e) => (**e).clone(),
                    _ => return Err(shape(span, "`Deref` of a place that is neither a Box nor a Shared")),
                };
                update(root, &inner_ty, rest, v)
            }
            // Through a payload: the variant's constructor applied to the old fields with one
            // replaced (ch. 04 §9.3).
            Some((Proj::Variant(k), [Proj::Field(i), rest @ ..])) => {
                let (old, fty) = payload_of(self.p, ty, root.clone(), *k, *i, span)?;
                let inner = update(old, &fty, rest, v)?;
                match ty.base(self.p) {
                    Ty::Enum(eid) => {
                        let n = enum_def(self.p, *eid, span)?.payload(*k).len() as u32;
                        let mut args = Vec::new();
                        for j in 0..n {
                            args.push(if j == *i { inner.clone() } else { payload_of(self.p, ty, root.clone(), *k, j, span)?.0 });
                        }
                        variant_value(self.p, *eid, *k, args, span)
                    }
                    Ty::Option(_) => Ok(app1("some", inner)),
                    _ => Err(shape(span, "a variant projection from a value that is neither an enum nor an Option")),
                }
            }
            Some((Proj::Variant(_), _)) => Err(shape(span, "a variant projection not followed by a payload field")),
            Some((Proj::Range(lo, hi), [])) if loan => {
                let (a, b) = (self.operand(st, &Operand::Copy(*lo), span)?, self.operand(st, &Operand::Copy(*hi), span)?);
                Ok(app(Term::Const("Makoto.V2.list_splice"), vec![root, a, b, v]))
            }
            Some((Proj::Range(..), _)) => Err(shape(span, "a range projection outside the last position of a loan")),
        }
    }

    fn moved(st: &mut State, ops: &[&Operand]) {
        for o in ops {
            if let Operand::Move(l) = o {
                if let Some(c) = st.cur.get_mut(l.index()) {
                    *c = None;
                }
            }
        }
    }

    fn stmt(&mut self, st: State, s: &Stmt) -> R<Option<State>> {
        let Some(outer) = self.dispatch_span else { return self.stmt_at(st, s) };
        self.dispatch_span = Some(Some(s.span));
        let out = self.stmt_at(st, s);
        self.dispatch_span = Some(outer);
        out
    }

    fn stmt_at(&mut self, mut st: State, s: &Stmt) -> R<Option<State>> {
        let key = site_key(s.site);
        let span = s.span;
        match &s.kind {
            StmtKind::Let { dst, rv } => {
                self.let_(&mut st, s, *dst, rv)?;
                Ok(Some(st))
            }
            StmtKind::BoundsCheck { dst, index, place } => {
                let idx = self.operand(&st, index, span)?;
                let (pt, ty) = self.place(&st, place, span)?;
                let len = seq_len(elements(self.p, &ty, pt));
                let what = format!("index `{}` is below the length of `{}`", self.describe_operand(index), pretty::place(self.p, self.locals, place));
                self.raise(&st, key, Class::Bounds, span, what, None, lt(idx.clone(), len.clone()));
                Self::moved(&mut st, &[index]);
                let d = self.alloc(&mut st, *dst, &format!("checked index at s{}", s.site.0), span)?;
                let origin = format!("s{}: bounds check", s.site.0);
                st.fact(eq(d.clone(), idx), origin.clone());
                let dty = self.decl(*dst, span)?.ty.clone();
                self.wf_fact(&mut st, &dty, &d, &origin, span)?;
                st.fact(lt(d, len), origin);
                Ok(Some(st))
            }
            StmtKind::Assign { place, src } => {
                let v = self.operand(&st, src, span)?;
                let root_ty = self.decl(place.local, span)?.ty.clone();
                let upd = if place.proj.is_empty() {
                    v
                } else {
                    let root = self.place(&st, &Place::local(place.local), span)?.0;
                    self.update(&st, root, &root_ty, &place.proj, v, span)?
                };
                Self::moved(&mut st, &[src]);
                let d = self.alloc(&mut st, place.local, &format!("assigned at s{}", s.site.0), span)?;
                let origin = format!("s{}: assignment", s.site.0);
                st.fact(eq(d.clone(), upd), origin.clone());
                self.refined_prefixes(&mut st, &d, &root_ty, &[&place.proj[..]], key, span, place.local, "this store")?;
                self.wf_fact(&mut st, &root_ty, &d, &origin, span)?;
                Ok(Some(st))
            }
            StmtKind::Call { dst, callee: Callee::Fn(f), args, ghost_args } => {
                self.call(&mut st, s, *dst, *f, args, ghost_args)?;
                Ok(Some(st))
            }
            StmtKind::If { cond, then_block, else_block } => {
                let ct = self.operand(&st, cond, span)?;
                let mut arms = Vec::new();
                for (c, b) in [(eq(ct.clone(), Term::BTrue), then_block), (eq(ct, Term::BFalse), else_block)] {
                    let mut a = st.clone();
                    a.fact(c.clone(), format!("s{}: branch test", s.site.0));
                    let mark = a.facts.len();
                    arms.push((c, mark, self.block(a, b)?));
                }
                self.join(&st, arms, &format!("s{}", s.site.0), span)
            }
            StmtKind::Switch { scrutinee, arms } => {
                let sv = self.operand(&st, scrutinee, span)?;
                let sty = self.operand_ty(scrutinee, span)?;
                let mut tests: Vec<Term> = Vec::new();
                let mut out = Vec::new();
                for arm in arms {
                    let tag = match &arm.pattern {
                        Pattern::Some(_) => eq(app1("Option.isSome", sv.clone()), Term::BTrue),
                        Pattern::None => eq(app1("Option.isSome", sv.clone()), Term::BFalse),
                        Pattern::Variant(k) => match sty.base(self.p) {
                            Ty::Enum(_) => has_variant(self.p, &sty, sv.clone(), *k, span)?,
                            _ => return Err(shape(span, "variant pattern on a non-enum")),
                        },
                        Pattern::Int(n) => eq(sv.clone(), Term::Int(parse_int(n).ok_or_else(|| shape(span, "integer pattern"))?)),
                        Pattern::Bool(b) => eq(sv.clone(), if *b { Term::BTrue } else { Term::BFalse }),
                        Pattern::Wildcard => conj_keep(tests.iter().map(|t| not(t.clone())).collect()),
                        Pattern::Bind { variant, .. } => has_variant(self.p, &sty, sv.clone(), *variant, span)?,
                    };
                    tests.push(tag.clone());
                    let mut a = st.clone();
                    let origin = format!("s{}: arm test", s.site.0);
                    a.fact(tag.clone(), origin.clone());
                    let mark = a.facts.len();
                    if let Pattern::Some(Some(l)) = &arm.pattern {
                        let d = self.alloc(&mut a, *l, &format!("payload bound at s{}", s.site.0), span)?;
                        a.fact(eq(sv.clone(), app1("some", d.clone())), origin.clone());
                        let lty = self.decl(*l, span)?.ty.clone();
                        self.wf_fact(&mut a, &lty, &d, &origin, span)?;
                    }
                    // [0.2] Each bound local gets the version `field_k_i(scrutinee)` (as
                    // `scrutinee = some d` for an `Option`) and its `wf` (ch. 04 §9.3).
                    if let Pattern::Bind { variant, binds } = &arm.pattern {
                        for (i, l) in binds.iter().enumerate() {
                            let Some(l) = l else { continue };
                            let (proj, _) = payload_of(self.p, &sty, sv.clone(), *variant, i as u32, span)?;
                            let d = self.alloc(&mut a, *l, &format!("payload bound at s{}", s.site.0), span)?;
                            let equation = match sty.base(self.p) {
                                Ty::Option(_) => eq(sv.clone(), app1("some", d.clone())),
                                _ => eq(d.clone(), proj),
                            };
                            a.fact(equation, origin.clone());
                            let lty = self.decl(*l, span)?.ty.clone();
                            self.wf_fact(&mut a, &lty, &d, &origin, span)?;
                        }
                    }
                    out.push((tag, mark, self.block(a, &arm.body)?));
                }
                self.join(&st, out, &format!("s{}", s.site.0), span)
            }
            StmtKind::While { head, cond, invariants, decreases, body, .. } => {
                self.while_(st, s, head, cond, invariants, decreases, body)
            }
            StmtKind::Return { value } => {
                self.ret(&st, s, value.as_ref())?;
                Ok(None)
            }
            StmtKind::Unreachable => {
                self.raise(&st, key, Class::Unreachable, span, "this statement is unreachable".into(), None, Term::False);
                Ok(None)
            }
            StmtKind::Ghost(k) => {
                self.ghost(&mut st, k, s.site, span)?;
                Ok(Some(st))
            }
            StmtKind::Break { depth } => {
                let i = self.target(*depth, "Break", span)?;
                self.loops[i].breaks.push(st);
                Ok(None)
            }
            StmtKind::Continue { depth } => {
                let i = self.target(*depth, "Continue", span)?;
                self.back_edge(st, i, key, span, "this `continue`")?;
                Ok(None)
            }
            StmtKind::VariantCheck { place, variant } => {
                // ch. 04 §9.3: `variant: tag(p) = k` from the facts before it; the success
                // edge knows the checked tag.
                let (pt, pty) = self.place(&st, place, span)?;
                let claim = has_variant(self.p, &pty, pt, *variant, span)?;
                let what = format!("`{}` holds variant #{variant}", pretty::place(self.p, self.locals, place));
                self.raise(&st, key, Class::Variant, span, what, None, claim.clone());
                st.fact(claim, format!("s{}: variant check", s.site.0));
                Ok(Some(st))
            }
            // ch. 04 §9.8: `Drop` raises nothing and adds nothing; a dropped local has no
            // later version.
            StmtKind::Drop { place } => {
                if place.proj.is_empty() {
                    if let Some(c) = st.cur.get_mut(place.local.index()) {
                        *c = None;
                    }
                }
                Ok(Some(st))
            }
            StmtKind::RangeCheck { place, lo, hi, lo_dst, hi_dst } => {
                // ch. 04 §9.3: `bounds` twice, `lo ≤ hi` then `hi ≤ len(p)`; the checked ends
                // then have versions equal to `lo` and `hi`, and the success edge knows both
                // checks.
                let lv = self.operand(&st, lo, span)?;
                let hv = self.operand(&st, hi, span)?;
                let (pt, ty) = self.place(&st, place, span)?;
                let len = seq_len(elements(self.p, &ty, pt));
                let shown = pretty::place(self.p, self.locals, place);
                let (dl, dh) = (self.describe_operand(lo), self.describe_operand(hi));
                self.raise(&st, key, Class::Bounds, span, format!("range start `{dl}` is at most its end `{dh}`"), None, le(lv.clone(), hv.clone()));
                self.raise(&st, key, Class::Bounds, span, format!("range end `{dh}` is at most the length of `{shown}`"), None, le(hv.clone(), len.clone()));
                Self::moved(&mut st, &[lo, hi]);
                let origin = format!("s{}: range check", s.site.0);
                let a = self.alloc(&mut st, *lo_dst, &format!("checked range start at s{}", s.site.0), span)?;
                st.fact(eq(a.clone(), lv), origin.clone());
                let aty = self.decl(*lo_dst, span)?.ty.clone();
                self.wf_fact(&mut st, &aty, &a, &origin, span)?;
                let b = self.alloc(&mut st, *hi_dst, &format!("checked range end at s{}", s.site.0), span)?;
                st.fact(eq(b.clone(), hv), origin.clone());
                let bty = self.decl(*hi_dst, span)?.ty.clone();
                self.wf_fact(&mut st, &bty, &b, &origin, span)?;
                st.fact(le(a, b.clone()), origin.clone());
                st.fact(le(b, len), origin);
                Ok(Some(st))
            }
            StmtKind::Spawn { dst, callee, args } => {
                self.spawn(&mut st, s, *dst, *callee, args)?;
                Ok(Some(st))
            }
            StmtKind::WithLock { dst, mutex, callee, args } => {
                self.with_lock(&mut st, s, *dst, mutex, *callee, args)?;
                Ok(Some(st))
            }
        }
    }

    fn let_(&mut self, st: &mut State, s: &Stmt, dst: LocalId, rv: &Rvalue) -> R<()> {
        let key = site_key(s.site);
        let span = s.span;
        let dty = self.decl(dst, span)?.ty.clone();
        let mut ops: Vec<&Operand> = Vec::new();
        let mut tag_range: Option<usize> = None;
        let value = match rv {
            Rvalue::Use(o) => {
                ops.push(o);
                self.operand(st, o, span)?
            }
            Rvalue::Coerce(o) => {
                ops.push(o);
                let v = self.operand(st, o, span)?;
                let src = self.operand_ty(o, span)?;
                let what = format!("`{}` has type `{}`", self.describe_operand(o), pretty::ty(self.p, &dty));
                self.coerce_obligations(st, &src, &dty, &v, key, span, &what)?;
                v
            }
            Rvalue::Unary { op, arg } => {
                ops.push(arg);
                let a = self.operand(st, arg, span)?;
                match op {
                    UnOp::Neg => {
                        let t = self.int_ty(arg, span)?;
                        let v = Term::Neg(Box::new(a));
                        self.raise(st, key, Class::Overflow, span, format!("`-{}` fits in `{t}`", self.describe_operand(arg)), None, range_claim(v.clone(), t));
                        v
                    }
                    UnOp::Not => Term::BNot(Box::new(a)),
                    UnOp::BitNot => word_value(WordOp::BitNot, self.int_ty(arg, span)?, &[a], None, span)?,
                }
            }
            Rvalue::Binary { op, lhs, rhs } => {
                ops.push(lhs);
                ops.push(rhs);
                self.binary(st, key, span, *op, lhs, rhs)?
            }
            Rvalue::Cast { arg, to, wrapping } => {
                ops.push(arg);
                let a = self.operand(st, arg, span)?;
                if *wrapping {
                    wrap(a, *to)
                } else {
                    self.raise(st, key, Class::Overflow, span, format!("`{}` fits in `{to}`", self.describe_operand(arg)), None, range_claim(a.clone(), *to));
                    a
                }
            }
            Rvalue::Load(pl) => self.place(st, pl, span)?.0,
            Rvalue::Len(pl) => {
                let (value, ty) = self.place(st, pl, span)?;
                seq_len(elements(self.p, &ty, value))
            }
            Rvalue::Struct { ty, fields } => {
                let sd = struct_def(self.p, *ty, span)?;
                if sd.fields.len() != fields.len() {
                    return Err(shape(span, "struct construction with the wrong number of fields"));
                }
                let mut fs = Vec::new();
                for (i, o) in fields.iter().enumerate() {
                    ops.push(o);
                    fs.push((format!("f_{}", names::field_component(sd, i, span)?), self.operand(st, o, span)?));
                }
                Term::StructLit(carrier(self.p, &Ty::Struct(*ty), span)?, fs)
            }
            Rvalue::Array(xs) => {
                let el = match &dty {
                    Ty::Array(e, _) => carrier(self.p, e, span)?,
                    _ => return Err(shape(span, "array construction of a non-array destination")),
                };
                let mut ts = Vec::new();
                for o in xs {
                    ops.push(o);
                    ts.push(self.operand(st, o, span)?);
                }
                Term::ListLit(el, ts)
            }
            Rvalue::Repeat { elem, len } => {
                ops.push(elem);
                app(Term::Const("List.replicate"), vec![nat(*len), self.operand(st, elem, span)?])
            }
            Rvalue::Some(o) => {
                ops.push(o);
                app1("some", self.operand(st, o, span)?)
            }
            Rvalue::None => match &dty {
                Ty::Option(pl) => Term::NoneLit(carrier(self.p, pl, span)?),
                _ => return Err(shape(span, "`None` of a non-Option destination")),
            },
            Rvalue::Variant { ty, index, fields } if fields.is_empty() => variant_term(self.p, *ty, *index, span)?,
            Rvalue::Variant { ty, index, fields } => {
                let mut args = Vec::new();
                for o in fields {
                    ops.push(o);
                    args.push(self.operand(st, o, span)?);
                }
                variant_value(self.p, *ty, *index, args, span)?
            }
            // ch. 04 §9.3: `dst = tag(p)` and `0 ≤ dst < k` (added after the version's `wf`).
            Rvalue::Tag(pl) => {
                let (pt, pty) = self.place(st, pl, span)?;
                let k = match pty.base(self.p) {
                    Ty::Enum(id) => enum_def(self.p, *id, span)?.variants.len(),
                    Ty::Option(_) => 2,
                    _ => return Err(shape(span, "`Tag` of a place that is neither an enum nor an Option")),
                };
                let t = tag_of(self.p, &pty, pt, span)?;
                tag_range = Some(k);
                t
            }
            // The value moves out of the wrapper, retaining exactly the
            // same field projection as a read before the move.
            Rvalue::Unpack(o) => {
                ops.push(o);
                let t = self.operand(st, o, span)?;
                self.project(st, t, self.operand_ty(o, span)?, &[Proj::Field(0)], span)?.0
            }
            // `Box` is erased: `Unbox(Move b)` is the value of `b`.
            Rvalue::Unbox(o) => {
                ops.push(o);
                self.operand(st, o, span)?
            }
        };
        Self::moved(st, &ops);
        let d = self.alloc(st, dst, &format!("let at s{}", s.site.0), span)?;
        let origin = format!("s{}: `{} = {}`", s.site.0, self.local_name(dst), pretty::rvalue(self.p, self.locals, rv));
        st.fact(eq(d.clone(), value), origin.clone());
        self.wf_fact(st, &dty, &d, &origin, span)?;
        if let Some(k) = tag_range {
            st.fact(and(le(int(0), d.clone()), lt(d, int(k))), origin);
        }
        Ok(())
    }

    fn binary(&mut self, st: &mut State, key: Key, span: Span, op: BinOp, lhs: &Operand, rhs: &Operand) -> R<Term> {
        let a = self.operand(st, lhs, span)?;
        let b = self.operand(st, rhs, span)?;
        let shown = format!("{} {:?} {}", self.describe_operand(lhs), op, self.describe_operand(rhs));
        let cmp = |o: Op| app1("decide", infix(o, a.clone(), b.clone()));
        Ok(match op {
            BinOp::Eq => cmp(Op::Eq),
            BinOp::Ne => cmp(Op::Ne),
            BinOp::Lt => cmp(Op::Lt),
            BinOp::Le => cmp(Op::Le),
            BinOp::Gt => cmp(Op::Gt),
            BinOp::Ge => cmp(Op::Ge),
            _ => {
                let t = self.int_ty(lhs, span)?;
                match op {
                    BinOp::Add | BinOp::Sub | BinOp::Mul => {
                        let o = match op {
                            BinOp::Add => Op::Add,
                            BinOp::Sub => Op::Sub,
                            _ => Op::Mul,
                        };
                        let v = infix(o, a, b);
                        self.raise(st, key, Class::Overflow, span, format!("`{shown}` fits in `{t}`"), None, range_claim(v.clone(), t));
                        v
                    }
                    BinOp::AddWrap => word_value(WordOp::AddWrap, t, &[a, b], None, span)?,
                    BinOp::SubWrap => word_value(WordOp::SubWrap, t, &[a, b], None, span)?,
                    BinOp::MulWrap => word_value(WordOp::MulWrap, t, &[a, b], None, span)?,
                    BinOp::BitAnd => word_value(WordOp::BitAnd, t, &[a, b], None, span)?,
                    BinOp::BitOr => word_value(WordOp::BitOr, t, &[a, b], None, span)?,
                    BinOp::BitXor => word_value(WordOp::BitXor, t, &[a, b], None, span)?,
                    BinOp::Div | BinOp::Rem => {
                        let claim = if t.signed() {
                            and(ne(b.clone(), int(0)), not(and(eq(a.clone(), int(t.min())), eq(b.clone(), int(-1)))))
                        } else {
                            ne(b.clone(), int(0))
                        };
                        self.raise(st, key, Class::DivZero, span, format!("`{shown}` has a divisor in its domain"), None, claim);
                        match (op, t.signed()) {
                            (BinOp::Div, true) => app(Term::Const("Int.tdiv"), vec![a, b]),
                            (_, true) => app(Term::Const("Int.tmod"), vec![a, b]),
                            (BinOp::Div, false) => infix(Op::Div, a, b),
                            (_, false) => infix(Op::Mod, a, b),
                        }
                    }
                    BinOp::Shl | BinOp::ShlWrap | BinOp::Shr => {
                        self.raise(st, key, Class::Shift, span, format!("shift count of `{shown}` is below {}", t.bits()), None, lt(b.clone(), int(t.bits())));
                        let kc = match rhs {
                            Operand::Const(c) => const_count(c.as_int().map(|(v, _)| num_bigint::BigInt::from(v)).as_ref(), t),
                            _ => None,
                        };
                        match op {
                            BinOp::Shl => {
                                let v = shl_value(a, b, kc);
                                self.raise(st, key, Class::Overflow, span, format!("`{shown}` fits in `{t}`"), None, range_claim(v.clone(), t));
                                v
                            }
                            BinOp::ShlWrap => word_value(WordOp::ShlWrap, t, &[a, b], kc, span)?,
                            _ => word_value(WordOp::Shr, t, &[a, b], kc, span)?,
                        }
                    }
                    _ => return Err(shape(span, "unexpected binary operator")),
                }
            }
        })
    }

    // ---------------------------------------------------------------------------------------
    // Calls (ch. 04 §2.4, A1 §8.5)

    fn call(&mut self, st: &mut State, s: &Stmt, dst: Option<LocalId>, fid: FnId, args: &[Arg], ghost_args: &[Spec]) -> R<()> {
        let p = self.p;
        let key = site_key(s.site);
        let span = s.span;
        let f = p.fns.get(fid.index()).ok_or_else(|| shape(span, "call of a missing function"))?;
        let site = s.site.0;
        // 1. The callee's entry snapshot.
        let mut snap: Vec<Option<Term>> = vec![None; f.locals.len()];
        let mut mut_args: Vec<(LocalId, Option<&Place>)> = Vec::new();
        let mut moved: Vec<&Operand> = Vec::new();
        let mut loans: Vec<(bool, &Place)> = Vec::new();
        let mut vector_slices = BTreeMap::new();
        if f.intrinsic != Some(Intrinsic::PrintStr) {
            let (mut ai, mut gi) = (0usize, 0usize);
            for prm in &f.params {
                let slot = snap.get_mut(prm.local.index()).ok_or_else(|| shape(span, "callee parameter out of range"))?;
                if prm.mode == ParamMode::Ghost {
                    let g = ghost_args.get(gi).ok_or_else(|| shape(span, "missing ghost argument"))?;
                    gi += 1;
                    let mut env = self.env(st);
                    self.wd_top(st, &mut env, g, key)?;
                    let t = self.data_in(&env, false, g)?;
                    *snap.get_mut(prm.local.index()).ok_or_else(|| shape(span, "callee parameter out of range"))? = Some(t);
                    continue;
                }
                let a = args.get(ai).ok_or_else(|| shape(span, "missing argument"))?;
                ai += 1;
                *slot = Some(match (prm.mode, a) {
                    (ParamMode::Value, Arg::Value(o)) => {
                        moved.push(o);
                        self.operand(st, o, span)?
                    }
                    (ParamMode::Ref, Arg::Shared(pl)) | (ParamMode::RefMut, Arg::Mut(pl)) => {
                        let exclusive = prm.mode == ParamMode::RefMut;
                        if exclusive {
                            mut_args.push((prm.local, Some(pl)));
                        }
                        loans.push((exclusive, pl));
                        let (value, ty) = self.loan_read(st, pl, span)?;
                        if matches!(f.locals[prm.local.index()].ty.base(p), Ty::Slice(_)) && matches!(ty.base(p), Ty::Vec(_)) {
                            if exclusive {
                                vector_slices.insert(prm.local, value.clone());
                            }
                            elements(p, &ty, value)
                        } else {
                            value
                        }
                    }
                    (ParamMode::Ref, Arg::Const(n)) => {
                        // A constant loan denotes its immutable value, including every byte
                        // of a literal. The formal may still impose a stronger refinement.
                        let c = p.consts.get(*n as usize).ok_or_else(|| shape(span, "missing loaned constant"))?;
                        Rn::new(p, &Env::default(), false).data(&c.value)?
                    }
                    (ParamMode::RefMut, Arg::Scratch(n)) => {
                        // Fresh storage has a known entry value and no caller-owned place
                        // to write back. The callee may constrain its final value in ensures.
                        mut_args.push((prm.local, None));
                        app(Term::Const("List.replicate"), vec![nat(*n), int(0)])
                    }
                    _ => return Err(shape(span, "argument mode does not match the parameter")),
                });
            }
        }
        // 1b. [0.2] Disjointness of the loans on one root (ch. 04 §9.3).
        self.disjoint(st, &loans, key, span)?;
        // [0.2] ch. 04 §9.4: a loan at a formal of a refined type raises the predicates the
        // place's type lacks, on the snapshot; only shared loans may do so (D-39).
        if f.intrinsic != Some(Intrinsic::PrintStr) {
            let mut ai = 0usize;
            for prm in f.params.iter().filter(|x| x.mode != ParamMode::Ghost) {
                let a = &args[ai];
                ai += 1;
                let (place_ty, source) = match a {
                    Arg::Shared(pl) | Arg::Mut(pl) => (self.loan_read(st, pl, span)?.1, pretty::place(p, self.locals, pl)),
                    Arg::Const(n) => {
                        let c = p.consts.get(*n as usize).ok_or_else(|| shape(span, "missing loaned constant"))?;
                        (c.ty.clone(), c.name.to_string())
                    }
                    _ => continue,
                };
                let formal_ty = f.locals[prm.local.index()].ty.clone();
                let missing = missing_preds(p, &place_ty, &formal_ty, span)?;
                if missing.is_empty() {
                    continue;
                }
                if matches!(a, Arg::Mut(_)) {
                    return Err(shape(span, "an exclusive loan at a formal with a refinement its place lacks (D-39)"));
                }
                let v = snap[prm.local.index()].clone().ok_or_else(|| shape(span, "unbound formal"))?;
                for q in missing {
                    let claim = pred_claim(p, q, &v, span)?;
                    let what = format!("the loan of `{source}` has type `{}`", pretty::ty(p, &formal_ty));
                    self.raise(st, key, Class::Refinement, span, what, None, claim);
                }
            }
        }
        let cenv = Env { cur: snap.clone(), old: snap.clone(), ..Env::default() };
        // 2. Entry obligations, from the facts before the call only.
        for (j, req) in f.requires.iter().enumerate() {
            let claim = Rn::new(p, &cenv, false).prop(&req.prop)?;
            let class = if req.origin == ClauseOrigin::Refinement { Class::Refinement } else { Class::Precondition };
            // Trusted intrinsic declarations have no package source file. Attribute
            // their obligations to the real operation, including a lowered method.
            let origin = if f.intrinsic.is_some() && req.span.is_dummy() { span } else { req.span };
            self.raise(st, key, class, origin, format!("requires clause {} of `{}`", j + 1, f.name), None, claim);
        }
        // A total function never relies on a partial summary (ch. 04 §9.10); the validator
        // guarantees it (ch. 03 §6.3), and Ukehi refuses rather than trust it.
        if f.partial && !self.partial() {
            return Err(shape(span, format!("a total item calls the partial function `{}`", f.name)));
        }
        // 3. Descent at a self-recursive call (none in a partial function, §9.10).
        if self.this == This::Fn(fid) && !self.partial() {
            self.descent(st, &cenv, &f.decreases, key, span, &f.name.to_string())?;
        }
        // 4. Post-state symbols, then the new versions of the destination and written roots.
        let cr = if f.ret != Ty::Unit {
            Some(self.open(st, format!("cr{site}"), carrier(p, &f.ret, span)?, format!("result of the call of `{}` at s{site}", f.name)))
        } else {
            None
        };
        let mut cws = Vec::new();
        for (j, (formal, _)) in mut_args.iter().enumerate() {
            let fty = &f.locals.get(formal.index()).ok_or_else(|| shape(span, "callee local out of range"))?.ty;
            cws.push(self.open(st, format!("cw{site}_{j}"), carrier(p, fty, span)?, format!("final referent {j} of the call of `{}` at s{site}", f.name)));
        }
        // [0.2] A host record's contract, classified by H1–H6 (ch. 04 §9.12): the fresh
        // window contents `w<s>` of its lent buffers, after the `cw`s.
        let host = match f.intrinsic {
            Some(Intrinsic::Host(op)) if op != HostOp::Wipe => Some((op, crate::contracts::host_contract(p, f, op)?)),
            _ => None,
        };
        let mut windows: Vec<Bv> = Vec::new();
        if let Some((_, hc)) = &host {
            let n = hc.windows.len();
            for (j, w) in hc.windows.iter().enumerate() {
                let spelling = if n == 1 { format!("w{site}") } else { format!("w{site}_{j}") };
                let name = names::local_source(&f.locals[w.buffer.index()].origin);
                windows.push(self.open(st, spelling, Carrier::List(Box::new(Carrier::Int)), format!("the bytes written into the window of `{name}` by the call of `{}` at s{site}", f.name)));
            }
        }
        let mut pre_roots = BTreeMap::new();
        for pl in mut_args.iter().filter_map(|(_, pl)| *pl) {
            let root = self.place(st, &Place::local(pl.local), span)?.0;
            pre_roots.insert(pl.local, root);
        }
        Self::moved(st, &moved);
        let mut targets: BTreeSet<LocalId> = mut_args.iter().filter_map(|(_, pl)| pl.map(|place| place.local)).collect();
        if let Some(d) = dst {
            targets.insert(d);
        }
        let mut new_versions = BTreeMap::new();
        for l in &targets {
            let why = if Some(*l) == dst { format!("result of the call at s{site}") } else { format!("written back by the call at s{site}") };
            new_versions.insert(*l, self.alloc(st, *l, &why, span)?);
        }
        // 5. Summary facts.
        let origin = format!("s{site}: summary of `{}`", f.name);
        if let Some(cr) = &cr {
            self.wf_fact(st, &f.ret, &cr.var(), &origin, span)?;
        }
        let mut post = cenv.clone();
        for ((formal, _), cw) in mut_args.iter().zip(&cws) {
            let fty = f.locals[formal.index()].ty.clone();
            self.wf_fact(st, &fty, &cw.var(), &origin, span)?;
            if matches!(fty.base(p), Ty::Array(..) | Ty::Slice(_)) {
                let entry = snap[formal.index()].clone().ok_or_else(|| shape(span, "unbound formal"))?;
                st.fact(eq(seq_len(cw.var()), seq_len(entry)), origin.clone());
            }
            post.cur[formal.index()] = Some(cw.var());
        }
        // [0.2] Step 5 for a range loan: `len(cw) = hi − lo` (ch. 04 §9.3).
        for ((_, place), cw) in mut_args.iter().zip(&cws) {
            if let Some(Proj::Range(lo, hi)) = place.and_then(|pl| pl.proj.last()) {
                let (a, b) = (self.operand(st, &Operand::Copy(*lo), span)?, self.operand(st, &Operand::Copy(*hi), span)?);
                st.fact(eq(seq_len(cw.var()), infix(Op::Sub, b, a)), origin.clone());
            }
        }
        if f.intrinsic == Some(Intrinsic::Host(HostOp::Wipe)) {
            let ([buffer], Some(status)) = (cws.as_slice(), &cr) else {
                return Err(shape(span, "invalid byte wipe signature"));
            };
            let k = Bv::new("wipe_index");
            let guards = vec![le(int(0), k.var()), lt(k.var(), seq_len(buffer.var()))];
            let cleared = eq(seq_get(buffer.var(), k.var()), int(0));
            st.fact(quant_guarded(k, Carrier::Int, guards, cleared), origin.clone());
            st.fact(eq(status.var(), int(0)), origin.clone());
        }
        post.result = cr.as_ref().map(|c| c.var());
        if let (Some(result), Some(status)) = (&cr, snapshot::lookup_result(p, f, &snap)) {
            st.fact(eq(result.var(), status), origin.clone());
        }
        for (j, ens) in f.ensures.iter().enumerate() {
            let kind = host.as_ref().and_then(|(_, hc)| hc.kinds.get(j).copied());
            let why = format!("{origin}, ensures clause {}", j + 1);
            match (kind, &host) {
                (Some(crate::contracts::ClauseKind::Window(i)), Some((_, hc))) => {
                    self.window_facts(st, &post, &snap, &hc.windows[i], &windows[i], cr.as_ref(), &why, span)?;
                }
                (Some(crate::contracts::ClauseKind::Crypto), Some((op, hc))) => {
                    let (buf, args) = hc.crypto.ok_or_else(|| shape(span, "a determinism clause without its parts"))?;
                    let i = hc.windows.iter().position(|w| w.buffer == buf).ok_or_else(|| shape(span, "a determinism clause without a window"))?;
                    let symbol = crate::contracts::crypto_symbol(*op).ok_or_else(|| shape(span, "a determinism clause outside the crypto records"))?;
                    let mut xs = Vec::new();
                    for a in args {
                        xs.push(Rn::new(p, &post, false).data(a)?);
                    }
                    let status = cr.as_ref().ok_or_else(|| shape(span, "a host record without a result"))?.var();
                    st.fact(imp(le(int(0), status), eq(windows[i].var(), app(Term::Const(symbol), xs))), why);
                }
                _ => {
                    let t = Rn::new(p, &post, false).prop(&ens.prop)?;
                    st.fact(t, why);
                }
            }
        }
        // Loans on one root are disjoint (step 1b), so their updates commute; they are
        // applied in argument order and the root's new version is stated once, after its last
        // loan. Projection operands are checked indices and range ends, which the call cannot
        // change, so the pre-call state gives their values.
        let mut remaining: BTreeMap<LocalId, usize> = BTreeMap::new();
        for pl in mut_args.iter().filter_map(|(_, pl)| *pl) {
            *remaining.entry(pl.local).or_default() += 1;
        }
        let mut rebuilt = pre_roots.clone();
        for ((formal, place), cw) in mut_args.iter().zip(&cws) {
            let Some(pl) = place else { continue };
            let root_ty = self.decl(pl.local, span)?.ty.clone();
            let cur = rebuilt[&pl.local].clone();
            let replacement = match vector_slices.get(formal) {
                Some(old) => Term::StructUpdate(Box::new(old.clone()), "elems".into(), Box::new(cw.var())),
                None => cw.var(),
            };
            let upd = self.loan_update(st, cur, &root_ty, &pl.proj, replacement, span)?;
            rebuilt.insert(pl.local, upd.clone());
            let left = remaining.get_mut(&pl.local).ok_or_else(|| shape(span, "write-back of an unknown root"))?;
            *left -= 1;
            if *left == 0 {
                st.fact(eq(new_versions[&pl.local].clone(), upd), format!("{origin}: write-back"));
            }
        }
        // [0.2] ch. 04 §9.4: a write-back into a component below a refined root raises the
        // root's predicates on the new version, for each written root in formal order.
        let mut seen_roots = BTreeSet::new();
        for (_, place) in &mut_args {
            let Some(pl) = place else { continue };
            if pl.proj.is_empty() || !seen_roots.insert(pl.local) {
                continue;
            }
            let root_ty = self.decl(pl.local, span)?.ty.clone();
            let paths: Vec<&[Proj]> = mut_args.iter().filter_map(|(_, q)| *q).filter(|q| q.local == pl.local).map(|q| &q.proj[..]).collect();
            let v = new_versions[&pl.local].clone();
            self.refined_prefixes(st, &v, &root_ty, &paths, key, span, pl.local, "the write-back of this call")?;
            // As after a store, the root's `wf` is a fact only after its goals. A root of a
            // type without a refinement keeps the 0.1 facts (its components' `wf` follows
            // from the `cw`s), so 0.1 programs keep their goals.
            if matches!(root_ty, Ty::Refined(_)) {
                self.wf_fact(st, &root_ty, &v, &format!("{origin}: write-back"), span)?;
            }
        }
        // 6. Destination.
        if let (Some(d), Some(cr)) = (dst, &cr) {
            st.fact(eq(new_versions[&d].clone(), cr.var()), format!("{origin}: destination"));
        }
        Ok(())
    }

    /// [0.2] ch. 04 §9.4: after stores into the components at `paths` below the root `v` of
    /// type `ty`, the predicate of each refined type on the paths from the root to the stored
    /// components (the components themselves excluded: the stored value has the component's
    /// type), evaluated on the updated value: each prefix once, deepest first and the root
    /// last, ties in path order, each type's chain base to outermost.
    #[allow(clippy::too_many_arguments)]
    fn refined_prefixes(&mut self, st: &mut State, v: &Term, ty: &Ty, paths: &[&[Proj]], key: Key, span: Span, root: LocalId, at: &str) -> R<()> {
        let p = self.p;
        let mut prefixes: Vec<&[Proj]> = Vec::new();
        for path in paths {
            for k in (0..path.len()).rev() {
                if !prefixes.contains(&&path[..k]) {
                    prefixes.push(&path[..k]);
                }
            }
        }
        prefixes.sort_by_key(|x| std::cmp::Reverse(x.len()));
        for pre in prefixes {
            let (t, cty) = self.project(st, v.clone(), ty.clone(), pre, span)?;
            for rid in refinement_chain(p, &cty, span)? {
                let claim = pred_claim(p, Pred::Named(rid), &t, span)?;
                let place = Place { local: root, proj: pre.to_vec() };
                let what = format!("{at} keeps `{}` of type `{}`", pretty::place(p, self.locals, &place), pretty::ty(p, &Ty::Refined(rid)));
                self.raise(st, key, Class::Refinement, span, what, None, claim);
            }
        }
        Ok(())
    }

    /// [0.2] `Spawn` (ch. 04 §9.9): the callee's `precondition` goals at the moved
    /// arguments (step 2 of §2.4), then `dst` with no fact beyond its type; the moved operands
    /// have no later versions and the frame is otherwise unchanged.
    fn spawn(&mut self, st: &mut State, s: &Stmt, dst: LocalId, fid: FnId, args: &[Operand]) -> R<()> {
        let p = self.p;
        let key = site_key(s.site);
        let span = s.span;
        let f = p.fns.get(fid.index()).ok_or_else(|| shape(span, "spawn of a missing function"))?;
        if f.params.len() != args.len() || f.params.iter().any(|x| x.mode != ParamMode::Value) {
            return Err(shape(span, "a spawned function takes its arguments by value only"));
        }
        let mut snap: Vec<Option<Term>> = vec![None; f.locals.len()];
        for (prm, a) in f.params.iter().zip(args) {
            *snap.get_mut(prm.local.index()).ok_or_else(|| shape(span, "callee parameter out of range"))? = Some(self.operand(st, a, span)?);
        }
        let cenv = Env { cur: snap.clone(), old: snap, ..Env::default() };
        for (j, req) in f.requires.iter().enumerate() {
            let claim = Rn::new(p, &cenv, false).prop(&req.prop)?;
            let class = if req.origin == ClauseOrigin::Refinement { Class::Refinement } else { Class::Precondition };
            self.raise(st, key, class, req.span, format!("requires clause {} of `{}`, spawned", j + 1, f.name), None, claim);
        }
        let ops: Vec<&Operand> = args.iter().collect();
        Self::moved(st, &ops);
        let d = self.alloc(st, dst, &format!("task handle of the spawn at s{}", s.site.0), span)?;
        let dty = self.decl(dst, span)?.ty.clone();
        self.wf_fact(st, &dty, &d, &format!("s{}: spawn", s.site.0), span)
    }

    /// [0.2] `WithLock` (ch. 04 §9.9, A1 §11.4): fresh `lk<s>_in` with `wf_T` (the lock
    /// invariant), the callee's `precondition` goals with the content formal bound to it,
    /// fresh `lk<s>_out` with `wf_T`, and the callee's `ensures` with the content's final
    /// value `lk<s>_out`. Neither symbol is bound to a place: the content is a cell, so no
    /// fact about it survives the statement. `cr<s>` is allocated first (A1 §11.4). The
    /// other arguments are values or shared loans; an exclusive loan beside the content is
    /// refused (not yet encoded).
    fn with_lock(&mut self, st: &mut State, s: &Stmt, dst: Option<LocalId>, mutex: &Place, fid: FnId, args: &[Arg]) -> R<()> {
        let p = self.p;
        let key = site_key(s.site);
        let span = s.span;
        let site = s.site.0;
        let f = p.fns.get(fid.index()).ok_or_else(|| shape(span, "`with_lock` of a missing function"))?;
        if f.partial {
            return Err(shape(span, "`with_lock` of a partial function"));
        }
        let (_, mty) = self.place(st, mutex, span)?;
        let content_ty = match mty.base(p) {
            Ty::Mutex(t) => (**t).clone(),
            _ => return Err(shape(span, "`with_lock` of a place that is not a Mutex")),
        };
        let (first, rest) = f.params.split_first().ok_or_else(|| shape(span, "a `with_lock` callee without its content parameter"))?;
        if first.mode != ParamMode::RefMut || rest.len() != args.len() {
            return Err(shape(span, "a `with_lock` callee takes `&mut T` and then the arguments"));
        }
        let cr = if f.ret != Ty::Unit {
            Some(self.open(st, format!("cr{site}"), carrier(p, &f.ret, span)?, format!("result of the locked call of `{}` at s{site}", f.name)))
        } else {
            None
        };
        let lk_in = self.open(st, format!("lk{site}_in"), carrier(p, &content_ty, span)?, format!("the content of `{}` when locked at s{site}", pretty::place(p, self.locals, mutex)));
        let origin = format!("s{site}: lock of `{}`", pretty::place(p, self.locals, mutex));
        self.wf_fact(st, &content_ty, &lk_in.var(), &origin, span)?;
        let mut snap: Vec<Option<Term>> = vec![None; f.locals.len()];
        snap[first.local.index()] = Some(lk_in.var());
        let mut moved: Vec<&Operand> = Vec::new();
        for (prm, a) in rest.iter().zip(args) {
            let v = match (prm.mode, a) {
                (ParamMode::Value, Arg::Value(o)) => {
                    moved.push(o);
                    self.operand(st, o, span)?
                }
                (ParamMode::Ref, Arg::Shared(pl)) => self.loan_read(st, pl, span)?.0,
                _ => return Err(shape(span, "a `with_lock` argument that is not a value or a shared loan")),
            };
            snap[prm.local.index()] = Some(v);
        }
        let cenv = Env { cur: snap.clone(), old: snap.clone(), ..Env::default() };
        for (j, req) in f.requires.iter().enumerate() {
            let claim = Rn::new(p, &cenv, false).prop(&req.prop)?;
            let class = if req.origin == ClauseOrigin::Refinement { Class::Refinement } else { Class::Precondition };
            self.raise(st, key, class, req.span, format!("requires clause {} of `{}` under the lock", j + 1, f.name), None, claim);
        }
        let lk_out = self.open(st, format!("lk{site}_out"), carrier(p, &content_ty, span)?, format!("the content of `{}` when released at s{site}", pretty::place(p, self.locals, mutex)));
        Self::moved(st, &moved);
        let d = match dst {
            Some(l) => Some(self.alloc(st, l, &format!("result of the locked call at s{site}"), span)?),
            None => None,
        };
        let summary = format!("s{site}: summary of `{}` under the lock", f.name);
        if let Some(cr) = &cr {
            self.wf_fact(st, &f.ret, &cr.var(), &summary, span)?;
        }
        self.wf_fact(st, &content_ty, &lk_out.var(), &summary, span)?;
        let mut post = cenv;
        post.cur[first.local.index()] = Some(lk_out.var());
        post.result = cr.as_ref().map(|c| c.var());
        for (j, ens) in f.ensures.iter().enumerate() {
            let t = Rn::new(p, &post, false).prop(&ens.prop)?;
            st.fact(t, format!("{summary}, ensures clause {}", j + 1));
        }
        match (d, &cr) {
            (Some(d), Some(cr)) => st.fact(eq(d, cr.var()), format!("{summary}: destination")),
            (None, _) => {}
            (Some(_), None) => return Err(shape(span, "a `with_lock` destination for a unit callee")),
        }
        Ok(())
    }

    /// [0.2] Step 1b of the in-out rule (ch. 04 §9.3): for every pair of loans `(a, b)` on one
    /// root, `a` before `b` in argument order and at least one exclusive, compare the paths at
    /// the first depth where they differ and raise `disjoint` for two indices, an index and a
    /// range, or two ranges. Different fields, variants or `Deref` raise nothing. Two paths
    /// of which one is a prefix of the other overlap and are refused. Every such pair raises
    /// its goal: Ukehi does not see which pairs Shimenawa decided statically.
    fn disjoint(&mut self, st: &State, loans: &[(bool, &Place)], key: Key, span: Span) -> R<()> {
        for (ai, (ea, pa)) in loans.iter().enumerate() {
            for (eb, pb) in &loans[ai + 1..] {
                if pa.local != pb.local || !(*ea || *eb) {
                    continue;
                }
                let Some(d) = pa.proj.iter().zip(&pb.proj).position(|(x, y)| x != y) else {
                    return Err(shape(span, format!("overlapping loans of `{}` at one call", self.local_name(pa.local))));
                };
                let val = |l: &LocalId| self.operand(st, &Operand::Copy(*l), span);
                let claim = match (&pa.proj[d], &pb.proj[d]) {
                    (Proj::Index(i), Proj::Index(j)) => ne(val(i)?, val(j)?),
                    (Proj::Index(i), Proj::Range(lo, hi)) | (Proj::Range(lo, hi), Proj::Index(i)) => {
                        let iv = val(i)?;
                        infix(Op::Or, lt(iv.clone(), val(lo)?), le(val(hi)?, iv))
                    }
                    (Proj::Range(l1, h1), Proj::Range(l2, h2)) => {
                        let (l1, h1, l2, h2) = (val(l1)?, val(h1)?, val(l2)?, val(h2)?);
                        disj(vec![eq(l1.clone(), h1.clone()), eq(l2.clone(), h2.clone()), le(h1, l2), le(h2, l1)])
                    }
                    _ => continue,
                };
                let what = format!(
                    "the loans of `{}` and `{}` are disjoint",
                    pretty::place(self.p, self.locals, pa),
                    pretty::place(self.p, self.locals, pb)
                );
                self.raise(st, key, Class::Disjoint, span, what, None, claim);
            }
        }
        Ok(())
    }

    /// [0.2] H3 (ch. 04 §9.12): the buffer behaves as a subslice loan of `[a, b)` whose new
    /// content is the fresh `w<s>`. In order: `wf(w<s>)` at `Seq(u8)`; under the window guard
    /// `G = 0 ≤ a ∧ a ≤ b ∧ b ≤ len(old)`, `len(w<s>) = b − a` and
    /// `cw = list_splice(old, a, b, w<s>)`; outside it, `cw = old ∧ cr < 0`.
    #[allow(clippy::too_many_arguments)]
    fn window_facts(&mut self, st: &mut State, post: &Env, snap: &[Option<Term>], w: &crate::contracts::Window<'_>, fresh: &Bv, cr: Option<&Bv>, why: &str, span: Span) -> R<()> {
        let p = self.p;
        let old = snap.get(w.buffer.index()).cloned().flatten().ok_or_else(|| shape(span, "a window over an unbound buffer"))?;
        let cw = post.cur.get(w.buffer.index()).cloned().flatten().ok_or_else(|| shape(span, "a window over an unbound buffer"))?;
        let a = Rn::new(p, post, false).data(w.a)?;
        let b = Rn::new(p, post, false).data(w.b)?;
        let status = cr.ok_or_else(|| shape(span, "a host record without a result"))?.var();
        let guard = conj_keep(vec![le(int(0), a.clone()), le(a.clone(), b.clone()), le(b.clone(), seq_len(old.clone()))]);
        self.wf_fact(st, &Ty::Seq(Box::new(Ty::Int(IntTy::U8))), &fresh.var(), why, span)?;
        st.fact(imp(guard.clone(), eq(seq_len(fresh.var()), infix(Op::Sub, b.clone(), a.clone()))), why.to_string());
        st.fact(imp(guard.clone(), eq(cw.clone(), app(Term::Const("Makoto.V2.list_splice"), vec![old.clone(), a, b, fresh.var()]))), why.to_string());
        st.fact(imp(not(guard), and(eq(cw, old), lt(status, int(0)))), why.to_string());
        Ok(())
    }

    /// The definedness of the measure at the callee's snapshot, then strict descent from the
    /// caller's own entry snapshot (ch. 04 §2.4 step 3, §2.7).
    fn descent(&mut self, st: &mut State, cenv: &Env, measure: &[Spec], key: Key, span: Span, name: &str) -> R<()> {
        let mut new = Vec::new();
        let mut old = Vec::new();
        let entry_env = Env { cur: self.entry.clone(), old: self.entry.clone(), ..Env::default() };
        for m in measure {
            let mut e = cenv.clone();
            self.wd_top(st, &mut e, m, key)?;
            new.push(Rn::new(self.p, cenv, false).data(m)?);
            old.push(Rn::new(self.p, &entry_env, false).data(m)?);
        }
        self.raise(st, key, Class::Termination, span, format!("the measure of `{name}` decreases at this recursive call"), None, descent_claim(&new, &old));
        Ok(())
    }

    // ---------------------------------------------------------------------------------------
    // Joins (ch. 04 §2.1, A1 §8.4)

    fn join(&mut self, incoming: &State, arms: Vec<(Term, usize, Option<State>)>, at: &str, span: Span) -> R<Option<State>> {
        let s: Vec<(Term, usize, State)> = arms.into_iter().filter_map(|(c, m, a)| a.map(|a| (c, m, a))).collect();
        if s.is_empty() {
            return Ok(None);
        }
        // Binders: the incoming prefix, then each surviving arm's own, in allocation order.
        let mut binders = incoming.binders.clone();
        for (_, _, a) in &s {
            binders.extend(a.binders[incoming.binders.len().min(a.binders.len())..].iter().cloned());
        }
        binders.sort_by_key(|b| b.bv.id);
        // The edges of a loop exit join share the binders of the body before they diverge.
        binders.dedup_by_key(|b| b.bv.id);
        let mut out = State { binders, facts: incoming.facts.clone(), cur: vec![None; incoming.cur.len()], bound: incoming.bound.clone() };
        // 1. Initialization is intersected; join versions where incoming versions differ.
        let mut joins = Vec::new();
        for l in 0..incoming.cur.len() {
            let vs: Option<Vec<Term>> = s.iter().map(|(_, _, a)| a.cur[l].clone()).collect();
            let Some(vs) = vs else { continue };
            if vs.iter().all(|v| *v == vs[0]) {
                out.cur[l] = Some(vs[0].clone());
            } else {
                joins.push((LocalId(l as u32), vs));
            }
        }
        let mut joined = Vec::new();
        for (l, vs) in joins {
            let v = self.alloc(&mut out, l, &format!("join after {at}"), span)?;
            joined.push((v, vs));
        }
        // 2. Some arm completed normally.
        out.fact(disj(s.iter().map(|(c, _, _)| c.clone()).collect()), format!("{at}: an arm completed normally"));
        // 3. Facts learned in each arm after its entry test, guarded by it.
        for (c, mark, a) in &s {
            for h in &a.facts[*mark..] {
                out.fact(imp(c.clone(), h.term.clone()), format!("{at}, guarded by its arm: {}", h.origin));
            }
        }
        // 4. Guarded equations of the join versions.
        for (v, vs) in joined {
            for ((c, _, _), vi) in s.iter().zip(vs) {
                out.fact(imp(c.clone(), eq(v.clone(), vi)), format!("{at}: join equation"));
            }
        }
        Ok(Some(out))
    }

    // ---------------------------------------------------------------------------------------
    // Loops (ch. 04 §2.6)

    #[allow(clippy::too_many_arguments)]
    fn while_(&mut self, st: State, s: &Stmt, head: &[Stmt], cond: &Operand, invs: &[Clause], measure: &[Spec], body: &[Stmt]) -> R<Option<State>> {
        let key = site_key(s.site);
        let span = s.span;
        let site = s.site.0;
        // 1. Entry.
        {
            let mut e = st.clone();
            for (j, inv) in invs.iter().enumerate() {
                let mut env = self.env(&e);
                self.wd_top(&mut e, &mut env, &inv.prop, key)?;
                let claim = self.prop_in(&env, false, &inv.prop)?;
                self.raise(&e, key, Class::InvariantEntry, inv.span, format!("invariant {} holds on entry: `{}`", j + 1, self.desc(&inv.prop)), None, claim.clone());
                e.fact(claim, format!("invariant {} on entry", j + 1));
            }
        }
        // 2. The arbitrary pre-head state.
        let mut modified = BTreeSet::new();
        modified_set(head, &mut modified);
        modified_set(body, &mut modified);
        let init_entry: BTreeSet<LocalId> = (0..st.cur.len()).filter(|l| st.cur[*l].is_some()).map(|l| LocalId(l as u32)).collect();
        let back = init_after(head, init_entry.clone()).and_then(|h| init_after(body, h));
        let pre_init: BTreeSet<LocalId> = match back {
            Some(b) => init_entry.intersection(&b).copied().collect(),
            None => init_entry,
        };
        let mut pre = st;
        let mut cut = Vec::new();
        for l in &modified {
            if pre_init.contains(l) && pre.cur.get(l.index()).is_some_and(|v| v.is_some()) {
                cut.push(*l);
            } else if let Some(c) = pre.cur.get_mut(l.index()) {
                *c = None;
            }
        }
        let mut fresh = Vec::new();
        for l in &cut {
            let replaced = pre.cur[l.index()].clone().ok_or_else(|| shape(span, "loop-cut local without a version"))?;
            fresh.push((*l, self.alloc(&mut pre, *l, &format!("arbitrary pre-head state of the loop at s{site}"), span)?, replaced));
        }
        for (l, v, _) in &fresh {
            let ty = self.decl(*l, span)?.ty.clone();
            self.wf_fact(&mut pre, &ty, v, &format!("s{site}: loop-cut version of `{}`", self.local_name(*l)), span)?;
        }
        // A slice changes only element by element or through a loan, never in length: each
        // fresh version of a slice-typed local has the length of the version it replaces
        // (ch. 04 §2.6 step 2). An array's length is already in its `wf`.
        for (l, v, replaced) in &fresh {
            if matches!(self.decl(*l, span)?.ty, Ty::Slice(_)) {
                pre.fact(
                    eq(seq_len(v.clone()), seq_len(replaced.clone())),
                    format!("s{site}: the loop-cut version of `{}` keeps its length", self.local_name(*l)),
                );
            }
        }
        for (j, inv) in invs.iter().enumerate() {
            let mut env = self.env(&pre);
            self.wd_top(&mut pre, &mut env, &inv.prop, key)?;
            let t = self.prop_in(&env, false, &inv.prop)?;
            pre.fact(t, format!("s{site}: invariant {} at the pre-head", j + 1));
        }
        let mut m0 = Vec::new();
        if !self.partial() {
            let mut env = self.env(&pre);
            for m in measure {
                self.wd_top(&mut pre, &mut env, m, key)?;
                m0.push(self.data_in(&env, false, m)?);
            }
        }
        let depth = self.loops.len();
        self.loops.push(LoopFrame { site, invs: invs.to_vec(), measure: measure.to_vec(), m0, in_head: true, breaks: Vec::new() });
        let r = self.loop_rest(pre, s, head, cond, body);
        self.loops.truncate(depth);
        r
    }

    /// Steps 3 to 5 of §2.6 with the frame of the loop pushed, then the loop exit join of
    /// §9.7.
    fn loop_rest(&mut self, pre: State, s: &Stmt, head: &[Stmt], cond: &Operand, body: &[Stmt]) -> R<Option<State>> {
        let key = site_key(s.site);
        let span = s.span;
        let site = s.site.0;
        let me = self.loops.len() - 1;
        // 3. Head.
        let Some(h) = self.block(pre, head)? else { return Ok(None) };
        self.loops[me].in_head = false;
        let ct = self.operand(&h, cond, span)?;
        // 4. True edge and back edge.
        let mut t = h.clone();
        t.fact(eq(ct.clone(), Term::BTrue), format!("s{site}: loop condition holds"));
        if let Some(back) = self.block(t, body)? {
            self.back_edge(back, me, key, span, "the back edge")?;
        }
        // 5. False edge.
        let mut f = h.clone();
        f.fact(eq(ct, Term::BFalse), format!("s{site}: loop condition fails"));
        let breaks = std::mem::take(&mut self.loops[me].breaks);
        if breaks.is_empty() {
            return Ok(Some(f));
        }
        self.exit_join(&h, f, breaks, site, span).map(Some)
    }

    /// The loop frame a `Break` or `Continue` of this depth names.
    fn target(&self, depth: u32, what: &str, span: Span) -> R<usize> {
        let n = self.loops.len();
        let i = n.checked_sub(1 + depth as usize).ok_or_else(|| shape(span, format!("`{what}` names no enclosing loop")))?;
        if self.loops[i].in_head {
            return Err(shape(span, format!("`{what}` in the head of the loop it names")));
        }
        Ok(i)
    }

    /// Step 4 of §2.6 at the end of the body or at a `Continue` (§9.7): the
    /// `invariant_preserved` goals, then the `termination` goal against `m₀` (none in a
    /// partial function, §9.10), attributed to `key`.
    fn back_edge(&mut self, mut back: State, i: usize, key: Key, span: Span, at: &str) -> R<()> {
        let invs = self.loops[i].invs.clone();
        let measure = self.loops[i].measure.clone();
        for (j, inv) in invs.iter().enumerate() {
            let mut env = self.env(&back);
            self.wd_top(&mut back, &mut env, &inv.prop, key)?;
            let claim = self.prop_in(&env, false, &inv.prop)?;
            let what = if at == "the back edge" {
                format!("invariant {} is preserved: `{}`", j + 1, self.desc(&inv.prop))
            } else {
                format!("invariant {} of the loop at s{} is preserved at {at}: `{}`", j + 1, self.loops[i].site, self.desc(&inv.prop))
            };
            // The ordinary back edge belongs to the invariant. An explicit continue
            // has its own site and span, including when it targets an outer loop.
            let origin = if key == Key::Site(self.loops[i].site) { inv.span } else { span };
            self.raise(&back, key, Class::InvariantPreserved, origin, what, None, claim.clone());
            back.fact(claim, format!("invariant {} re-established", j + 1));
        }
        if self.partial() {
            return Ok(());
        }
        let mut env = self.env(&back);
        let mut m1 = Vec::new();
        for m in &measure {
            self.wd_top(&mut back, &mut env, m, key)?;
            m1.push(self.data_in(&env, false, m)?);
        }
        let what = if at == "the back edge" {
            "the loop measure decreases on the back edge".to_string()
        } else {
            format!("the measure of the loop at s{} decreases at {at}", self.loops[i].site)
        };
        let m0 = self.loops[i].m0.clone();
        self.raise(&back, key, Class::Termination, span, what, None, descent_claim(&m1, &m0));
        Ok(())
    }

    /// [0.2] The loop exit join (ch. 04 §9.7): a join of §2.1 whose incoming edges are the
    /// false edge, then each `Break` of this loop in pre-order of sites.
    ///
    /// The edge guards are `ex<s> = 0` for the false edge and `ex<s> = k` for the `k`-th
    /// `Break`, over a fresh selector `ex<s>` (`s` the loop's site), allocated after every
    /// edge's own binders and before the join versions. The guards must be mutually
    /// exclusive on every execution, or a fact of one edge would be imposed on an execution
    /// of another; the branch tests enclosing a `Break` are not (in
    /// `if b { break } if c { break }` both `b` and `c` may hold, and the second edge knows
    /// `b = false`), and the full path condition of an edge would repeat every fact of the
    /// body. A selector is exclusive by construction: for an execution along edge `k`, take
    /// `ex<s> = k`; every other edge's facts are then guarded by a false premise, and the
    /// binders only those edges allocated are unconstrained.
    fn exit_join(&mut self, h: &State, f: State, breaks: Vec<State>, site: u32, span: Span) -> R<State> {
        let sel = Bv::new(format!("ex{site}"));
        let mark = h.facts.len();
        let mut arms = vec![(eq(sel.var(), int(0)), mark, Some(f))];
        for (k, b) in breaks.into_iter().enumerate() {
            arms.push((eq(sel.var(), int(k as u64 + 1)), mark, Some(b)));
        }
        // `sel` was created first, so its id precedes the join versions'.
        let mut out = self
            .join(h, arms, &format!("the exit of the loop at s{site}"), span)?
            .ok_or_else(|| shape(span, "a loop exit join without edges"))?;
        out.binders.push(GoalBinder {
            bv: sel,
            carrier: Carrier::Int,
            source: format!("the exit edge taken from the loop at s{site} (0: its condition failed; k: its k-th `break`)"),
        });
        out.binders.sort_by_key(|b| b.bv.id);
        Ok(out)
    }

    // ---------------------------------------------------------------------------------------
    // Returns (ch. 04 §2.5)

    fn ret(&mut self, st: &State, s: &Stmt, value: Option<&Operand>) -> R<()> {
        let p = self.p;
        let key = site_key(s.site);
        let span = s.span;
        let This::Fn(fid) = self.this else { return Err(shape(span, "`return` outside a function")) };
        let f = p.func(fid);
        let v = match value {
            Some(o) => Some(self.operand(st, o, span)?),
            None => None,
        };
        let mut env = Env { cur: self.entry.clone(), old: self.entry.clone(), result: v.clone(), ..Env::default() };
        for prm in &f.params {
            if prm.mode == ParamMode::RefMut {
                env.cur[prm.local.index()] = st.cur[prm.local.index()].clone();
            }
        }
        let mut seen_refinement: Vec<serde_json::Value> = Vec::new();
        for (j, ens) in f.ensures.iter().enumerate() {
            let class = if ens.origin == ClauseOrigin::Refinement {
                let k = spec_key(&ens.prop);
                if seen_refinement.contains(&k) {
                    continue;
                }
                seen_refinement.push(k);
                Class::Refinement
            } else {
                Class::Postcondition
            };
            let claim = Rn::new(p, &env, false).prop(&ens.prop)?;
            self.raise(st, key, class, ens.span, format!("ensures clause {} holds at this return: `{}`", j + 1, self.desc(&ens.prop)), None, claim);
        }
        if let Some(v) = &v {
            if aggregate_with_refinement(p, &f.ret, span)? {
                let w = wf(p, &f.ret, v, 0, span)?;
                self.raise(st, key, Class::Refinement, span, format!("the returned value is well-formed at `{}`", pretty::ty(p, &f.ret)), None, w);
            }
        }
        for prm in &f.params {
            let ty = &f.locals[prm.local.index()].ty;
            if prm.mode == ParamMode::RefMut && aggregate_with_refinement(p, ty, span)? {
                let cur = st.cur[prm.local.index()].clone().ok_or_else(|| shape(span, "`&mut` parameter without a value at return"))?;
                let w = wf(p, ty, &cur, 0, span)?;
                self.raise(st, key, Class::Refinement, span, format!("`{}` is well-formed at `{}` at this return", self.local_name(prm.local), pretty::ty(p, ty)), None, w);
            }
        }
        Ok(())
    }

    // ---------------------------------------------------------------------------------------
    // Ghost statements (ch. 04 §2.8)

    pub fn steps(&mut self, mut st: State, steps: &[GhostStmt]) -> R<State> {
        for g in steps {
            self.ghost(&mut st, &g.kind, g.site, g.span)?;
        }
        Ok(st)
    }

    fn ghost(&mut self, st: &mut State, k: &GhostKind, site: Site, span: Span) -> R<()> {
        let p = self.p;
        let key = site_key(site);
        let s = site.0;
        match k {
            GhostKind::Assert { prop, hint } => {
                if matches!(self.this, This::Fn(id) if p.func(id).test) {
                    self.case_bindings.insert(s, crate::contract_cases::bindings(prop, st));
                }
                let mut env = self.env(st);
                self.wd_top(st, &mut env, prop, key)?;
                let claim = self.prop_in(&env, false, prop)?;
                self.raise(st, key, Class::Assert, span, format!("assertion `{}`", self.desc(prop)), Some(hint.clone()), claim.clone());
                st.fact(claim, format!("s{s}: assertion"));
            }
            GhostKind::AssertBy { prop, steps } => {
                let mut env = self.env(st);
                self.wd_top(st, &mut env, prop, key)?;
                let inner = self.steps(st.clone(), steps)?;
                let ienv = self.env(&inner);
                let claim = self.prop_in(&ienv, false, prop)?;
                self.raise(&inner, key, Class::Assert, span, format!("assertion `{}`", self.desc(prop)), None, claim);
                let t = self.prop_in(&env, false, prop)?;
                st.fact(t, format!("s{s}: assertion"));
            }
            GhostKind::AssertForall { binders, guard, prop, steps } => {
                let mut c = st.clone();
                let mut env = self.env(&c);
                self.open_spec_binders(&mut c, &mut env, false, binders, key, span)?;
                if let Some(g) = guard {
                    self.wd_top(&mut c, &mut env, g, key)?;
                    let gt = self.prop_in(&env, false, g)?;
                    c.fact(gt, format!("s{s}: guard of the `assert forall`"));
                }
                self.wd_top(&mut c, &mut env, prop, key)?;
                c.bound = env.bound.clone();
                let inner = self.steps(c, steps)?;
                let ienv = self.env(&inner);
                let claim = self.prop_in(&ienv, false, prop)?;
                self.raise(&inner, key, Class::Assert, span, format!("`assert forall` conclusion `{}`", self.desc(prop)), None, claim);
                // The exported closed universal: binder guards, then the source guard.
                let oenv = self.env(st);
                let mut rn = Rn::new(p, &oenv, false);
                let mut saved = Vec::new();
                let mut opened = Vec::new();
                rn.open_binders(binders, span, &mut saved, &mut opened)?;
                let pt = rn.prop(prop)?;
                let body = match guard {
                    Some(g) => imp(rn.prop(g)?, pt),
                    None => pt,
                };
                st.fact(close_quantifier(false, opened, body), format!("s{s}: `assert forall`"));
            }
            GhostKind::Assume { prop } => {
                let mut env = self.env(st);
                self.wd_top(st, &mut env, prop, key)?;
                let t = self.prop_in(&env, false, prop)?;
                st.fact(t, format!("s{s}: assume (assumption ledger)"));
            }
            GhostKind::Let { dst, value } => {
                let mut env = self.env(st);
                self.wd_top(st, &mut env, value, key)?;
                let v = self.data_in(&env, false, value)?;
                let d = self.alloc(st, *dst, &format!("ghost let at s{s}"), span)?;
                let origin = format!("s{s}: ghost `{} = {}`", self.local_name(*dst), self.desc(value));
                st.fact(eq(d.clone(), v), origin.clone());
                let ty = self.decl(*dst, span)?.ty.clone();
                self.wf_fact(st, &ty, &d, &origin, span)?;
            }
            GhostKind::LemmaCall { lemma, args } => {
                let l = p.lemmas.get(lemma.index()).ok_or_else(|| shape(span, "call of a missing lemma"))?;
                if l.params.len() != args.len() {
                    return Err(shape(span, "lemma call with the wrong number of arguments"));
                }
                let mut snap = vec![None; l.locals.len()];
                for (prm, a) in l.params.iter().zip(args) {
                    let mut env = self.env(st);
                    self.wd_top(st, &mut env, a, key)?;
                    *snap.get_mut(prm.index()).ok_or_else(|| shape(span, "lemma parameter out of range"))? = Some(self.data_in(&env, false, a)?);
                }
                let cenv = Env { cur: snap.clone(), old: snap, ..Env::default() };
                for (j, req) in l.requires.iter().enumerate() {
                    let claim = Rn::new(p, &cenv, false).prop(&req.prop)?;
                    let class = if req.origin == ClauseOrigin::Refinement { Class::Refinement } else { Class::Precondition };
                    self.raise(st, key, class, req.span, format!("requires clause {} of `{}`", j + 1, l.name), None, claim);
                }
                if self.this == This::Lemma(*lemma) {
                    self.descent(st, &cenv, &l.decreases, key, span, &l.name.to_string())?;
                }
                let what = if l.is_axiom() { "axiom" } else { "lemma" };
                for (j, ens) in l.ensures.iter().enumerate() {
                    let t = Rn::new(p, &cenv, false).prop(&ens.prop)?;
                    st.fact(t, format!("s{s}: {what} `{}`, ensures clause {}", l.name, j + 1));
                }
            }
            GhostKind::If { cond, then_steps, else_steps } => {
                let mut env = self.env(st);
                self.wd_top(st, &mut env, cond, key)?;
                let c = self.prop_in(&env, false, cond)?;
                let mut arms = Vec::new();
                for (ci, b) in [(c.clone(), then_steps), (not(c), else_steps)] {
                    let mut a = st.clone();
                    a.fact(ci.clone(), format!("s{s}: ghost branch test"));
                    let mark = a.facts.len();
                    arms.push((ci, mark, Some(self.steps(a, b)?)));
                }
                *st = self.join(st, arms, &format!("s{s}"), span)?.ok_or_else(|| shape(span, "ghost `if` without a successor"))?;
            }
            GhostKind::Match { scrutinee, arms } => {
                let mut env = self.env(st);
                self.wd_top(st, &mut env, scrutinee, key)?;
                let sv = self.data_in(&env, false, scrutinee)?;
                let mut tests = Vec::new();
                let mut out = Vec::new();
                for arm in arms {
                    let tag = self.spec_tag(&sv, &scrutinee.ty, &arm.pattern, &tests, span)?;
                    tests.push(tag.clone());
                    let mut a = st.clone();
                    let origin = format!("s{s}: ghost arm test");
                    a.fact(tag.clone(), origin.clone());
                    let mark = a.facts.len();
                    if let SpecPattern::Some(Some(b)) = &arm.pattern {
                        let pty = match scrutinee.ty.base(p) {
                            Ty::Option(t) => (**t).clone(),
                            _ => return Err(shape(span, "`Some` pattern on a non-Option")),
                        };
                        let bv = self.open(&mut a, names::bound(b.id.0, &b.name, span)?, carrier(p, &pty, span)?, format!("pattern variable `{}`", b.name));
                        a.bound.insert(b.id.0, bv.var());
                        a.fact(eq(sv.clone(), app1("some", bv.var())), origin.clone());
                        self.wf_fact(&mut a, &pty, &bv.var(), &origin, span)?;
                    }
                    for (id, v) in self.spec_binds(&mut a, &sv, &scrutinee.ty, &arm.pattern, &origin, span)? {
                        a.bound.insert(id, v);
                    }
                    out.push((tag, mark, Some(self.steps(a, &arm.steps)?)));
                }
                *st = self.join(st, out, &format!("s{s}"), span)?.ok_or_else(|| shape(span, "ghost `match` without a successor"))?;
            }
        }
        Ok(())
    }
}

/// A Core constant as a term.
pub(crate) fn const_term(c: &ConstVal, span: Span) -> R<Term> {
    Ok(match c {
        ConstVal::Unit => Term::Unit,
        ConstVal::Bool(true) => Term::BTrue,
        ConstVal::Bool(false) => Term::BFalse,
        ConstVal::Int { value, .. } => Term::Int(parse_int(value).ok_or_else(|| shape(span, format!("integer constant `{value}`")))?),
        ConstVal::Bytes(_) => return Err(shape(span, "a byte string outside `print_str`")),
    })
}

/// A span-free structural key of a specification expression (to recognize identical
/// expanded refinement clauses, ch. 04 §2.5).
fn spec_key(e: &Spec) -> serde_json::Value {
    fn strip(v: &mut serde_json::Value) {
        match v {
            serde_json::Value::Object(m) => {
                m.remove("span");
                for (_, x) in m.iter_mut() {
                    strip(x);
                }
            }
            serde_json::Value::Array(xs) => xs.iter_mut().for_each(strip),
            _ => {}
        }
    }
    let mut v = serde_json::to_value(e).unwrap_or(serde_json::Value::Null);
    strip(&mut v);
    v
}

// -------------------------------------------------------------------------------------------
// Structural analyses of loops

/// The modified set of ch. 04 §2.6, accumulated over a block.
pub(crate) fn modified_set(b: &[Stmt], out: &mut BTreeSet<LocalId>) {
    fn op(o: &Operand, out: &mut BTreeSet<LocalId>) {
        if let Operand::Move(l) = o {
            out.insert(*l);
        }
    }
    fn ghost(k: &GhostKind, out: &mut BTreeSet<LocalId>) {
        match k {
            GhostKind::Let { dst, .. } => {
                out.insert(*dst);
            }
            GhostKind::AssertBy { steps, .. } | GhostKind::AssertForall { steps, .. } => steps.iter().for_each(|g| ghost(&g.kind, out)),
            GhostKind::If { then_steps, else_steps, .. } => {
                then_steps.iter().chain(else_steps).for_each(|g| ghost(&g.kind, out));
            }
            GhostKind::Match { arms, .. } => arms.iter().flat_map(|a| &a.steps).for_each(|g| ghost(&g.kind, out)),
            _ => {}
        }
    }
    for s in b {
        match &s.kind {
            StmtKind::Let { dst, rv } => {
                out.insert(*dst);
                match rv {
                    Rvalue::Use(o) | Rvalue::Coerce(o) | Rvalue::Some(o) => op(o, out),
                    Rvalue::Unary { arg, .. } | Rvalue::Cast { arg, .. } => op(arg, out),
                    Rvalue::Binary { lhs, rhs, .. } => {
                        op(lhs, out);
                        op(rhs, out);
                    }
                    Rvalue::Struct { fields: xs, .. } | Rvalue::Array(xs) => xs.iter().for_each(|o| op(o, out)),
                    Rvalue::Repeat { elem, .. } => op(elem, out),
                    Rvalue::Variant { fields: xs, .. } => xs.iter().for_each(|o| op(o, out)),
                    Rvalue::Unbox(o) | Rvalue::Unpack(o) => op(o, out),
                    Rvalue::Load(_) | Rvalue::Len(_) | Rvalue::None | Rvalue::Tag(_) => {}
                }
            }
            StmtKind::BoundsCheck { dst, index, .. } => {
                out.insert(*dst);
                op(index, out);
            }
            StmtKind::Assign { place, src } => {
                out.insert(place.local);
                op(src, out);
            }
            StmtKind::Call { dst, args, .. } => {
                if let Some(d) = dst {
                    out.insert(*d);
                }
                for a in args {
                    match a {
                        Arg::Value(o) => op(o, out),
                        Arg::Mut(pl) => {
                            out.insert(pl.local);
                        }
                        Arg::Shared(_) | Arg::Scratch(_) | Arg::Const(_) => {}
                    }
                }
            }
            StmtKind::If { cond, then_block, else_block } => {
                op(cond, out);
                modified_set(then_block, out);
                modified_set(else_block, out);
            }
            StmtKind::Switch { scrutinee, arms } => {
                op(scrutinee, out);
                for a in arms {
                    if let Pattern::Some(Some(l)) = a.pattern {
                        out.insert(l);
                    }
                    if let Pattern::Bind { binds, .. } = &a.pattern {
                        out.extend(binds.iter().flatten().copied());
                    }
                    modified_set(&a.body, out);
                }
            }
            StmtKind::While { head, cond, body, .. } => {
                op(cond, out);
                modified_set(head, out);
                modified_set(body, out);
            }
            StmtKind::Return { value: Some(o) } => op(o, out),
            StmtKind::Ghost(k) => ghost(k, out),
            StmtKind::Return { value: None } | StmtKind::Unreachable => {}
            // [0.2] Refused by `stmt` under rules version 1; the set is still complete.
            StmtKind::Break { .. } | StmtKind::Continue { .. } | StmtKind::VariantCheck { .. } => {}
            StmtKind::RangeCheck { lo, hi, lo_dst, hi_dst, .. } => {
                op(lo, out);
                op(hi, out);
                out.insert(*lo_dst);
                out.insert(*hi_dst);
            }
            StmtKind::Drop { place } => {
                out.insert(place.local);
            }
            StmtKind::Spawn { dst, args, .. } => {
                args.iter().for_each(|o| op(o, out));
                out.insert(*dst);
            }
            StmtKind::WithLock { dst, mutex, args, .. } => {
                out.insert(mutex.local);
                for a in args {
                    match a {
                        Arg::Value(o) => op(o, out),
                        Arg::Mut(pl) => {
                            out.insert(pl.local);
                        }
                        Arg::Shared(_) | Arg::Scratch(_) | Arg::Const(_) => {}
                    }
                }
                if let Some(d) = dst {
                    out.insert(*d);
                }
            }
        }
    }
}

/// Definite initialization after a block, structurally (`None`: no normal successor).
pub(crate) fn init_after(b: &[Stmt], mut init: BTreeSet<LocalId>) -> Option<BTreeSet<LocalId>> {
    fn mv(o: &Operand, init: &mut BTreeSet<LocalId>) {
        if let Operand::Move(l) = o {
            init.remove(l);
        }
    }
    fn ghost(k: &GhostKind, init: &mut BTreeSet<LocalId>) {
        match k {
            GhostKind::Let { dst, .. } => {
                init.insert(*dst);
            }
            GhostKind::If { then_steps, else_steps, .. } => {
                let mut a = init.clone();
                then_steps.iter().for_each(|g| ghost(&g.kind, &mut a));
                let mut b = init.clone();
                else_steps.iter().for_each(|g| ghost(&g.kind, &mut b));
                *init = a.intersection(&b).copied().collect();
            }
            GhostKind::Match { arms, .. } => {
                let mut acc: Option<BTreeSet<LocalId>> = None;
                for arm in arms {
                    let mut a = init.clone();
                    arm.steps.iter().for_each(|g| ghost(&g.kind, &mut a));
                    acc = Some(match acc {
                        None => a,
                        Some(x) => x.intersection(&a).copied().collect(),
                    });
                }
                if let Some(a) = acc {
                    *init = a;
                }
            }
            _ => {}
        }
    }
    for s in b {
        match &s.kind {
            StmtKind::Let { dst, rv } => {
                match rv {
                    Rvalue::Use(o) | Rvalue::Coerce(o) | Rvalue::Some(o) => mv(o, &mut init),
                    Rvalue::Unary { arg, .. } | Rvalue::Cast { arg, .. } => mv(arg, &mut init),
                    Rvalue::Binary { lhs, rhs, .. } => {
                        mv(lhs, &mut init);
                        mv(rhs, &mut init);
                    }
                    Rvalue::Struct { fields: xs, .. } | Rvalue::Array(xs) => xs.iter().for_each(|o| mv(o, &mut init)),
                    Rvalue::Repeat { elem, .. } => mv(elem, &mut init),
                    Rvalue::Variant { fields: xs, .. } => xs.iter().for_each(|o| mv(o, &mut init)),
                    Rvalue::Unbox(o) | Rvalue::Unpack(o) => mv(o, &mut init),
                    Rvalue::Load(_) | Rvalue::Len(_) | Rvalue::None | Rvalue::Tag(_) => {}
                }
                init.insert(*dst);
            }
            StmtKind::BoundsCheck { dst, .. } => {
                init.insert(*dst);
            }
            StmtKind::Assign { place, src } => {
                mv(src, &mut init);
                if place.proj.is_empty() {
                    init.insert(place.local);
                }
            }
            StmtKind::Call { dst, args, .. } => {
                for a in args {
                    if let Arg::Value(o) = a {
                        mv(o, &mut init);
                    }
                }
                if let Some(d) = dst {
                    init.insert(*d);
                }
            }
            StmtKind::If { then_block, else_block, .. } => {
                let a = init_after(then_block, init.clone());
                let b2 = init_after(else_block, init.clone());
                init = match (a, b2) {
                    (Some(a), Some(b2)) => a.intersection(&b2).copied().collect(),
                    (Some(a), None) | (None, Some(a)) => a,
                    (None, None) => return None,
                };
            }
            StmtKind::Switch { arms, .. } => {
                let mut acc: Option<BTreeSet<LocalId>> = None;
                for arm in arms {
                    let mut start = init.clone();
                    if let Pattern::Some(Some(l)) = arm.pattern {
                        start.insert(l);
                    }
                    if let Pattern::Bind { binds, .. } = &arm.pattern {
                        start.extend(binds.iter().flatten().copied());
                    }
                    if let Some(a) = init_after(&arm.body, start) {
                        acc = Some(match acc {
                            None => a,
                            Some(x) => x.intersection(&a).copied().collect(),
                        });
                    }
                }
                init = acc?;
            }
            StmtKind::While { head, body, .. } => {
                let back = init_after(head, init.clone()).and_then(|h| init_after(body, h));
                let pre: BTreeSet<LocalId> = match back {
                    Some(b2) => init.intersection(&b2).copied().collect(),
                    None => init.clone(),
                };
                init = init_after(head, pre)?;
            }
            StmtKind::Return { .. } | StmtKind::Unreachable => return None,
            StmtKind::Ghost(k) => ghost(k, &mut init),
            // [0.2] Refused by `stmt` under rules version 1; the analysis is still exact.
            StmtKind::Break { .. } | StmtKind::Continue { .. } => return None,
            StmtKind::VariantCheck { .. } => {}
            StmtKind::RangeCheck { lo, hi, lo_dst, hi_dst, .. } => {
                mv(lo, &mut init);
                mv(hi, &mut init);
                init.insert(*lo_dst);
                init.insert(*hi_dst);
            }
            StmtKind::Drop { place } => {
                if place.proj.is_empty() {
                    init.remove(&place.local);
                }
            }
            StmtKind::Spawn { dst, args, .. } => {
                args.iter().for_each(|o| mv(o, &mut init));
                init.insert(*dst);
            }
            StmtKind::WithLock { dst, args, .. } => {
                for a in args {
                    if let Arg::Value(o) = a {
                        mv(o, &mut init);
                    }
                }
                if let Some(d) = dst {
                    init.insert(*d);
                }
            }
        }
    }
    Some(init)
}

/// The direct sub-expressions of a specification expression, left to right (binder
/// endpoints excluded; callers handle binding forms themselves).
pub(crate) fn spec_children(e: &Spec) -> Vec<&Spec> {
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
        | SpecKind::SetEmpty => Vec::new(),
        SpecKind::Variant(_, _, xs) => xs.iter().collect(),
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
        | SpecKind::Capacity(a) => vec![a],
        SpecKind::Binary(_, a, b)
        | SpecKind::SeqIndex(a, b)
        | SpecKind::SeqPush(a, b)
        | SpecKind::SeqConcat(a, b)
        | SpecKind::MapRemove(a, b)
        | SpecKind::MapGet(a, b)
        | SpecKind::SetInsert(a, b)
        | SpecKind::SetRemove(a, b)
        | SpecKind::SetContains(a, b) => vec![a, b],
        SpecKind::SeqUpdate(a, b, c) | SpecKind::SeqSubrange(a, b, c) | SpecKind::If(a, b, c) | SpecKind::MapInsert(a, b, c) => vec![a, b, c],
        SpecKind::Machine(_, _, xs) | SpecKind::SeqLit(xs) | SpecKind::Call(_, xs) | SpecKind::Struct(_, xs) | SpecKind::Array(xs) => xs.iter().collect(),
        SpecKind::Match(s, arms) => std::iter::once(&**s).chain(arms.iter().map(|a| &a.body)).collect(),
        SpecKind::Let(_, v, b) => vec![v, b],
        SpecKind::Forall(_, b) | SpecKind::Exists(_, b) => vec![b],
    }
}

#[cfg(test)]
mod tests;
#[cfg(test)]
mod v2_tests;
