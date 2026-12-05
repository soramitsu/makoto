//! Evaluation of specification expressions over arbitrary-precision integers and sequences
//! (`kotowari/02-specification.md`, `kotowari/05-toolchain.md` §8).
//!
//! A proposition evaluates to true, false, or *unknown* with a reason; an operation applied
//! outside its domain (ch. 02 §5) is a *domain violation*, reported separately and never
//! turned into a truth value. Unknown propagates through every operation that needs its
//! value; the connectives use the classical value when it does not depend on the unknown
//! operand (`false && ?` is false), but a branch is never selected on an unknown condition.
//! Where the well-definedness of an operand is conditional on an unknown guard (the right
//! operand of `&&`, `||`, `==>` after an unknown left operand), that operand is evaluated
//! *speculatively*: a domain violation there is unknown, not reported.

use crate::value::{machine, missing_refinements, Slot, SpecValue};
use crate::Limits;
use makoto_base::Span;
use makoto_core::*;
use num_bigint::BigInt;
use num_traits::{Signed, ToPrimitive, Zero};
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;
use std::sync::Arc;

/// Why an evaluation stopped without a value.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Stop {
    /// Not executable, or a resource limit was reached; never a verdict.
    Unknown(String),
    /// An operation outside its domain (or a coercion whose predicate is false), at the
    /// node with this span.
    Domain { span: Span, reason: String },
}

pub(crate) type R<T> = Result<T, Stop>;

/// The state a specification expression is evaluated in.
pub(crate) struct Env<'a> {
    /// Locals at the evaluation point.
    pub cur: &'a [Slot],
    /// The entry snapshot, for `old(·)`.
    pub old: Option<&'a [Slot]>,
    pub result: Option<&'a SpecValue>,
    pub self_value: Option<&'a SpecValue>,
    cache: RefCell<BTreeMap<(bool, u32), SpecValue>>,
}

impl<'a> Env<'a> {
    pub fn new(cur: &'a [Slot], old: Option<&'a [Slot]>) -> Self {
        Env { cur, old, result: None, self_value: None, cache: RefCell::new(BTreeMap::new()) }
    }

    pub fn with_result(mut self, r: &'a SpecValue) -> Self {
        self.result = Some(r);
        self
    }

    pub fn with_self(mut self, v: &'a SpecValue) -> Self {
        self.self_value = Some(v);
        self
    }
}

/// Across loop iterations a prefix recurrence usually needs exactly the preceding
/// result. Keep one entry per recursive function, scoped to a single interpreter run.
#[derive(Clone, Default)]
pub(crate) struct Memo(Rc<RefCell<BTreeMap<SpecFnId, MemoEntry>>>);

struct MemoEntry {
    args: Vec<SpecValue>,
    value: SpecValue,
    steps: u64,
    depth: u32,
    coercions: u64,
}

/// One evaluation (of one check), with its own step budget.
pub(crate) struct Evaluator<'p> {
    p: &'p Program,
    limits: Limits,
    steps: u64,
    depth: u32,
    peak_depth: u32,
    memo: Option<Memo>,
    speculative: u32,
    in_old: bool,
    bounds: Vec<(BoundId, SpecValue)>,
    coercions: u64,
}

fn unknown<T>(reason: impl Into<String>) -> R<T> {
    Err(Stop::Unknown(reason.into()))
}

impl<'p> Evaluator<'p> {
    pub fn new(p: &'p Program, limits: Limits) -> Self {
        Evaluator { p, limits, steps: 0, depth: 0, peak_depth: 0, memo: None, speculative: 0, in_old: false, bounds: Vec::new(), coercions: 0 }
    }

    pub fn with_memo(mut self, memo: &Memo) -> Self {
        self.memo = Some(memo.clone());
        self
    }

    /// Start with these bound variables in scope (a ghost `match` arm, say).
    pub fn with_bounds(mut self, bounds: Vec<(BoundId, SpecValue)>) -> Self {
        self.bounds = bounds;
        self
    }

    fn domain<T>(&self, span: Span, reason: impl Into<String>) -> R<T> {
        if self.speculative > 0 {
            Err(Stop::Unknown(format!("ill-defined under an undecided guard: {}", reason.into())))
        } else {
            Err(Stop::Domain { span, reason: reason.into() })
        }
    }

    /// The number of coercion predicates evaluated so far.
    pub fn coercions_checked(&self) -> u64 {
        self.coercions
    }

    /// The left-to-right conjunction of `props` with the meaning of `&&`.
    pub fn conjunction(&mut self, env: &Env, props: &[&Spec]) -> R<bool> {
        let mut pending: Option<String> = None;
        for p in props {
            if pending.is_some() {
                match self.speculate(|s| s.truth(env, p)) {
                    Ok(false) => return Ok(false),
                    Ok(true) | Err(Stop::Unknown(_)) => {}
                    Err(d) => return Err(d),
                }
            } else {
                match self.truth(env, p) {
                    Ok(true) => {}
                    Ok(false) => return Ok(false),
                    Err(Stop::Unknown(r)) => pending = Some(r),
                    Err(d) => return Err(d),
                }
            }
        }
        match pending {
            Some(r) => Err(Stop::Unknown(r)),
            None => Ok(true),
        }
    }

    fn step(&mut self) -> R<()> {
        self.steps += 1;
        if self.steps > self.limits.max_spec_steps {
            return unknown(format!("evaluation step limit ({}) reached", self.limits.max_spec_steps));
        }
        Ok(())
    }

    fn speculate<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        // A decisive operand can mask an unknown or a speculative domain failure.
        // Such a result may depend on the available budget or the enclosing guard.
        self.memo = None;
        self.speculative += 1;
        let r = f(self);
        self.speculative -= 1;
        r
    }

    /// Evaluate a proposition.
    pub fn truth(&mut self, env: &Env, e: &Spec) -> R<bool> {
        match self.eval(env, e)? {
            SpecValue::Bool(b) => Ok(b),
            other => unknown(format!("internal: a proposition evaluated to {other:?}")),
        }
    }

    fn int(&mut self, env: &Env, e: &Spec) -> R<BigInt> {
        match self.eval(env, e)? {
            SpecValue::Int(v) => Ok(v),
            other => unknown(format!("internal: an integer expression evaluated to {other:?}")),
        }
    }

    fn seq(&mut self, env: &Env, e: &Spec) -> R<Arc<Vec<SpecValue>>> {
        match self.eval(env, e)? {
            SpecValue::Seq(v) => Ok(v),
            other => unknown(format!("internal: a sequence expression evaluated to {other:?}")),
        }
    }

    fn local(&mut self, env: &Env, l: LocalId) -> R<SpecValue> {
        let old = self.in_old;
        if let Some(v) = env.cache.borrow().get(&(old, l.0)) {
            return Ok(v.clone());
        }
        let slots = if old { env.old.unwrap_or(env.cur) } else { env.cur };
        let v = match slots.get(l.index()) {
            Some(Slot::Val(v)) => v.to_spec(),
            Some(Slot::Ghost(v)) => v.clone(),
            Some(Slot::GhostUnknown(r)) => return unknown(r.clone()),
            Some(Slot::Uninit) | None => return unknown(format!("local #{} has no value here", l.0)),
        };
        env.cache.borrow_mut().insert((old, l.0), v.clone());
        Ok(v)
    }

    /// Whether `v` satisfies the predicate of refinement `id` (that predicate only).
    pub fn refinement_holds(&mut self, id: TypeId, v: &SpecValue) -> R<bool> {
        let Some(TypeDef::Refine(r)) = self.p.types.get(id.index()) else {
            return unknown(format!("internal: type #{} is not a refinement", id.0));
        };
        let env = Env::new(&[], None).with_self(v);
        let saved = (std::mem::take(&mut self.bounds), self.in_old);
        self.in_old = false;
        let res = self.truth(&env, &r.pred);
        self.bounds = saved.0;
        self.in_old = saved.1;
        res
    }

    /// `wf_T(v)` (ch. 04 §2.2): machine ranges, `nat`, refinement predicates, recursively.
    pub fn wf(&mut self, v: &SpecValue, t: &Ty) -> R<bool> {
        self.step()?;
        Ok(match (t, v) {
            (Ty::Refined(id), _) => {
                let base = match self.p.types.get(id.index()) {
                    Some(TypeDef::Refine(r)) => r.base.clone(),
                    _ => return unknown("internal: bad refinement"),
                };
                self.wf(v, &base)? && self.refinement_holds(*id, v)?
            }
            (Ty::Int(it), SpecValue::Int(x)) => *x >= BigInt::from(IntTy::min(*it)) && *x <= BigInt::from(IntTy::max(*it)),
            (Ty::MathNat, SpecValue::Int(x)) => !x.is_negative(),
            (Ty::MathInt, SpecValue::Int(_)) | (Ty::Unit, SpecValue::Unit) | (Ty::Bool, SpecValue::Bool(_)) => true,
            (Ty::Enum(id), SpecValue::Enum(id2, i)) => {
                id == id2 && matches!(self.p.types.get(id.index()), Some(TypeDef::Enum(e)) if (*i as usize) < e.variants.len())
            }
            (Ty::Array(e, n), SpecValue::Seq(xs)) => {
                if xs.len() != *n as usize {
                    return Ok(false);
                }
                for x in xs.iter() {
                    if !self.wf(x, e)? {
                        return Ok(false);
                    }
                }
                true
            }
            (Ty::Slice(e), SpecValue::Seq(xs)) | (Ty::Seq(e), SpecValue::Seq(xs)) => {
                let limit = if **e == Ty::Int(IntTy::U8) { MAX_SCRATCH_BYTES as usize } else { 65535 };
                if matches!(t, Ty::Slice(_)) && xs.len() > limit {
                    return Ok(false);
                }
                for x in xs.iter() {
                    if !self.wf(x, e)? {
                        return Ok(false);
                    }
                }
                true
            }
            (Ty::Option(e), SpecValue::Option(o)) => match o {
                None => true,
                Some(x) => self.wf(x, e)?,
            },
            (Ty::Struct(id), SpecValue::Struct(id2, xs)) => {
                let fields = match self.p.types.get(id.index()) {
                    Some(TypeDef::Struct(s)) if id == id2 && s.fields.len() == xs.len() => s.fields.clone(),
                    _ => return Ok(false),
                };
                for (f, x) in fields.iter().zip(xs.iter()) {
                    if !self.wf(x, &f.ty)? {
                        return Ok(false);
                    }
                }
                true
            }
            _ => false,
        })
    }

    fn bound(&self, b: BoundId) -> R<SpecValue> {
        match self.bounds.iter().rev().find(|(id, _)| *id == b) {
            Some((_, v)) => Ok(v.clone()),
            None => unknown(format!("internal: bound variable ${} not in scope", b.0)),
        }
    }

    /// Evaluate a specification expression.
    pub fn eval(&mut self, env: &Env, e: &Spec) -> R<SpecValue> {
        self.step()?;
        let p = self.p;
        match &e.kind {
            SpecKind::Local(l) => self.local(env, *l),
            SpecKind::Bound(b) => self.bound(*b),
            SpecKind::SelfValue => match env.self_value {
                Some(v) => Ok(v.clone()),
                None => unknown("internal: `self` outside a refinement predicate"),
            },
            SpecKind::Result => match env.result {
                Some(v) => Ok(v.clone()),
                None => unknown("internal: `result` without a result"),
            },
            SpecKind::Old(x) => {
                if env.old.is_none() {
                    return unknown("no entry snapshot for `old`");
                }
                let saved = self.in_old;
                self.in_old = true;
                let r = self.eval(env, x);
                self.in_old = saved;
                r
            }
            SpecKind::Int(s) => match parse_int(s) {
                Some(v) => Ok(SpecValue::Int(v)),
                None => unknown(format!("internal: bad integer literal {s}")),
            },
            SpecKind::Bool(b) => Ok(SpecValue::Bool(*b)),
            SpecKind::Unit => Ok(SpecValue::Unit),
            SpecKind::IntMin(t) => Ok(SpecValue::int(IntTy::min(*t))),
            SpecKind::IntMax(t) => Ok(SpecValue::int(IntTy::max(*t))),
            SpecKind::Lift(x) => self.eval(env, x),
            SpecKind::Coerce(x) => {
                // Obligations base to outermost: `nat` first, then the named refinements.
                let v = self.eval(env, x)?;
                if e.ty == Ty::MathNat && x.ty != Ty::MathNat {
                    self.coercions += 1;
                    if let SpecValue::Int(n) = &v {
                        if n.is_negative() {
                            return self.domain(e.span, format!("coercion of {n} to nat"));
                        }
                    }
                }
                for id in missing_refinements(p, &x.ty, &e.ty) {
                    self.coercions += 1;
                    if !self.refinement_holds(id, &v)? {
                        let name = p.types[id.index()].name().to_string();
                        return self.domain(e.span, format!("coerced value violates refinement {name}"));
                    }
                }
                Ok(v)
            }
            SpecKind::Not(x) => Ok(SpecValue::Bool(!self.truth(env, x)?)),
            SpecKind::Neg(x) => Ok(SpecValue::Int(-self.int(env, x)?)),
            SpecKind::Binary(op, a, b) => self.binary(env, e, *op, a, b),
            SpecKind::Machine(op, t, args) => {
                let mut xs = Vec::new();
                for a in args {
                    let mut v = self.int(env, a)?;
                    // A cast can consume an arbitrarily large mathematical integer.
                    // Reduce before converting to the interpreter's word carrier.
                    if *op == MachineOp::CastWrap {
                        v %= BigInt::from(1u8) << t.bits();
                    }
                    match v.to_i128() {
                        None if *op == MachineOp::Cast => return self.domain(e.span, format!("cast to {t} outside its domain")),
                        Some(x) => xs.push(x),
                        None => return unknown("internal: machine operand out of range"),
                    }
                }
                match machine(*op, *t, &xs) {
                    Some(r) => Ok(SpecValue::int(r)),
                    None => self.domain(e.span, format!("{op:?} at {t} outside its domain")),
                }
            }
            SpecKind::Field(x, i) => match self.eval(env, x)? {
                SpecValue::Struct(_, fs) => match fs.get(*i as usize) {
                    Some(v) => Ok(v.clone()),
                    None => unknown("internal: no such field"),
                },
                _ => unknown("internal: field of a non-struct"),
            },
            SpecKind::View(x) => self.eval(env, x),
            SpecKind::SeqLen(x) => Ok(SpecValue::Int(BigInt::from(self.seq(env, x)?.len()))),
            SpecKind::SeqIndex(s, i) => {
                let s = self.seq(env, s)?;
                let i = self.int(env, i)?;
                match index_of(&i, s.len()) {
                    Some(k) => Ok(s[k].clone()),
                    None => self.domain(e.span, format!("index {i} outside 0..{}", s.len())),
                }
            }
            SpecKind::SeqUpdate(s, i, v) => {
                let s = self.seq(env, s)?;
                let i = self.int(env, i)?;
                let v = self.eval(env, v)?;
                match index_of(&i, s.len()) {
                    Some(k) => {
                        let mut out = (*s).clone();
                        out[k] = v;
                        Ok(SpecValue::seq(out))
                    }
                    None => self.domain(e.span, format!("update at {i} outside 0..{}", s.len())),
                }
            }
            SpecKind::SeqSubrange(s, a, b) => {
                let s = self.seq(env, s)?;
                let a = self.int(env, a)?;
                let b = self.int(env, b)?;
                let ok = !a.is_negative() && a <= b && b <= BigInt::from(s.len());
                if !ok {
                    return self.domain(e.span, format!("subrange({a}, {b}) of a sequence of length {}", s.len()));
                }
                let (a, b) = (a.to_usize().unwrap_or(0), b.to_usize().unwrap_or(0));
                Ok(SpecValue::seq(s[a..b].to_vec()))
            }
            SpecKind::SeqPush(s, v) => {
                let s = self.seq(env, s)?;
                let v = self.eval(env, v)?;
                let mut out = (*s).clone();
                out.push(v);
                Ok(SpecValue::seq(out))
            }
            SpecKind::SeqConcat(s, t) => {
                let s = self.seq(env, s)?;
                let t = self.seq(env, t)?;
                let mut out = (*s).clone();
                out.extend(t.iter().cloned());
                Ok(SpecValue::seq(out))
            }
            SpecKind::SeqEmpty => Ok(SpecValue::seq(Vec::new())),
            SpecKind::SeqLit(xs) | SpecKind::Array(xs) => {
                let mut out = Vec::with_capacity(xs.len());
                for x in xs {
                    out.push(self.eval(env, x)?);
                }
                Ok(SpecValue::seq(out))
            }
            SpecKind::Call(f, args) => {
                let mut vs = Vec::with_capacity(args.len());
                for a in args {
                    vs.push(self.eval(env, a)?);
                }
                self.call(*f, vs, e.span)
            }
            SpecKind::If(c, a, b) => {
                if self.truth(env, c)? {
                    self.eval(env, a)
                } else {
                    self.eval(env, b)
                }
            }
            SpecKind::Match(s, arms) => {
                let v = self.eval(env, s)?;
                for arm in arms {
                    if let Some(bind) = spec_pattern_matches(&arm.pattern, &v) {
                        let pushed = match (bind, &arm.pattern) {
                            (Some(payload), SpecPattern::Some(Some(b))) => {
                                self.bounds.push((b.id, payload));
                                true
                            }
                            _ => false,
                        };
                        let r = self.eval(env, &arm.body);
                        if pushed {
                            self.bounds.pop();
                        }
                        return r;
                    }
                }
                unknown("internal: no match arm applies")
            }
            SpecKind::Let(b, v, body) => {
                let v = self.eval(env, v)?;
                self.bounds.push((b.id, v));
                let r = self.eval(env, body);
                self.bounds.pop();
                r
            }
            SpecKind::Forall(bs, body) => Ok(SpecValue::Bool(self.quantifier(env, bs, body, true)?)),
            SpecKind::Exists(bs, body) => Ok(SpecValue::Bool(self.quantifier(env, bs, body, false)?)),
            SpecKind::Struct(id, xs) => {
                let mut out = Vec::with_capacity(xs.len());
                for x in xs {
                    out.push(self.eval(env, x)?);
                }
                Ok(SpecValue::Struct(*id, Arc::new(out)))
            }
            SpecKind::Repeat(x, n) => {
                // The element is evaluated exactly once, also for length 0.
                let v = self.eval(env, x)?;
                Ok(SpecValue::seq(vec![v; *n as usize]))
            }
            SpecKind::Some(x) => Ok(SpecValue::Option(Some(Arc::new(self.eval(env, x)?)))),
            SpecKind::None => Ok(SpecValue::Option(None)),
            SpecKind::Variant(id, i) => Ok(SpecValue::Enum(*id, *i)),
        }
    }

    fn binary(&mut self, env: &Env, e: &Spec, op: SpecBinOp, a: &Spec, b: &Spec) -> R<SpecValue> {
        use SpecBinOp::*;
        let boolv = |x: bool| Ok(SpecValue::Bool(x));
        match op {
            And | Or | Implies => {
                // The left operand decides when it can; the right operand's well-definedness
                // is owed only under the left operand's outcome (ch. 02 §5).
                let short = match op {
                    And => false,
                    Or => true,
                    _ => false,
                };
                let short_result = match op {
                    Implies => true,
                    x => x == Or,
                };
                match self.truth(env, a) {
                    Ok(l) if l == short => boolv(short_result),
                    Ok(_) => self.eval(env, b),
                    Err(Stop::Unknown(r)) => {
                        // `? && false` is false, `? || true` and `? ==> true` are true.
                        let decisive = !matches!(op, And);
                        match self.speculate(|s| s.truth(env, b)) {
                            Ok(x) if x == decisive => boolv(decisive),
                            Ok(_) => Err(Stop::Unknown(r)),
                            Err(Stop::Unknown(_)) => Err(Stop::Unknown(r)),
                            Err(d) => Err(d),
                        }
                    }
                    Err(d) => Err(d),
                }
            }
            Iff => {
                let x = self.truth(env, a);
                let y = self.truth(env, b);
                boolv(x? == y?)
            }
            Eq | Ne => {
                let x = self.eval(env, a);
                let y = self.eval(env, b);
                let eq = x? == y?;
                boolv(if op == Eq { eq } else { !eq })
            }
            Lt | Le | Gt | Ge => {
                let x = self.int(env, a);
                let y = self.int(env, b);
                let (x, y) = (x?, y?);
                boolv(match op {
                    Lt => x < y,
                    Le => x <= y,
                    Gt => x > y,
                    _ => x >= y,
                })
            }
            Add | Sub | Mul | Div | Mod => {
                let x = self.int(env, a);
                let y = self.int(env, b);
                let (x, y) = (x?, y?);
                Ok(SpecValue::Int(match op {
                    Add => x + y,
                    Sub => x - y,
                    Mul => x * y,
                    _ => {
                        if y.is_zero() {
                            return self.domain(e.span, "division by zero");
                        }
                        let (q, r) = euclid(&x, &y);
                        if op == Div {
                            q
                        } else {
                            r
                        }
                    }
                }))
            }
        }
    }

    /// A quantifier: bounded binders are enumerated (endpoints evaluated once per binding of
    /// the preceding binders); any unbounded binder makes the whole quantifier unknown.
    fn quantifier(&mut self, env: &Env, bs: &[Binder], body: &Spec, forall: bool) -> R<bool> {
        if let Some(b) = bs.iter().find(|b| b.range.is_none()) {
            return unknown(format!("unbounded quantifier over `{}`", b.name));
        }
        self.enumerate(env, bs, body, forall)
    }

    fn enumerate(&mut self, env: &Env, bs: &[Binder], body: &Spec, forall: bool) -> R<bool> {
        let Some((b, rest)) = bs.split_first() else {
            return self.truth(env, body);
        };
        let Some(range) = &b.range else {
            return unknown("unbounded quantifier");
        };
        let lo = self.int(env, &range.0)?;
        let hi = self.int(env, &range.1)?;
        let mut first_unknown: Option<String> = None;
        let mut i = lo;
        while i < hi {
            self.step()?;
            self.bounds.push((b.id, SpecValue::Int(i.clone())));
            let r = self.enumerate(env, rest, body, forall);
            self.bounds.pop();
            match r {
                Ok(v) if v != forall => return Ok(v),
                Ok(_) => {}
                Err(Stop::Unknown(r)) => {
                    self.memo = None;
                    if first_unknown.is_none() {
                        first_unknown = Some(r);
                    }
                }
                Err(d) => return Err(d),
            }
            i += 1;
        }
        match first_unknown {
            Some(r) => Err(Stop::Unknown(r)),
            None => Ok(forall),
        }
    }

    /// Call a spec function: its `requires` are well-definedness conditions of the call.
    fn call(&mut self, f: SpecFnId, args: Vec<SpecValue>, span: Span) -> R<SpecValue> {
        let p = self.p;
        let Some(sf) = p.spec_fns.get(f.index()) else {
            return unknown("internal: no such spec function");
        };
        if self.depth >= self.limits.max_spec_depth {
            return unknown(format!("spec function recursion depth limit ({}) reached", self.limits.max_spec_depth));
        }
        let key = if let Some(memo) = self.memo.as_ref().filter(|_| sf.recursive) {
            if let Some(hit) = memo.0.borrow().get(&f) {
                // Re-evaluate on a tight budget to report the exact first failing check.
                if hit.depth <= self.limits.max_spec_depth - self.depth
                    && hit.steps <= self.limits.max_spec_steps.saturating_sub(self.steps)
                    && hit.args.iter().rev().eq(args.iter().rev())
                {
                    self.steps += hit.steps;
                    self.coercions += hit.coercions;
                    self.peak_depth = self.peak_depth.max(self.depth + hit.depth);
                    return Ok(hit.value.clone());
                }
            }
            Some(args.clone())
        } else {
            None
        };
        let start_steps = self.steps;
        let start_coercions = self.coercions;
        let previous_peak = self.peak_depth;
        let mut slots = vec![Slot::Uninit; sf.locals.len()];
        for (l, v) in sf.params.iter().zip(args) {
            if let Some(s) = slots.get_mut(l.index()) {
                *s = Slot::Ghost(v);
            }
        }
        let env = Env::new(&slots, None);
        let saved_bounds = std::mem::take(&mut self.bounds);
        let saved_old = self.in_old;
        self.in_old = false;
        self.depth += 1;
        self.peak_depth = self.depth;
        let r = (|| {
            for (k, c) in sf.requires.iter().enumerate() {
                if !self.truth(&env, &c.prop)? {
                    return self.domain(span, format!("call of {} outside requires clause {}", sf.name, k + 1));
                }
            }
            self.eval(&env, &sf.body)
        })();
        self.depth -= 1;
        if let (Some(memo), Some(args), Ok(value)) = (&self.memo, key, &r) {
            memo.0.borrow_mut().insert(f, MemoEntry {
                args,
                value: value.clone(),
                steps: self.steps - start_steps,
                depth: self.peak_depth - self.depth,
                coercions: self.coercions - start_coercions,
            });
        }
        self.peak_depth = self.peak_depth.max(previous_peak);
        self.in_old = saved_old;
        self.bounds = saved_bounds;
        r
    }
}

/// `i` as an index into a sequence of length `len`.
fn index_of(i: &BigInt, len: usize) -> Option<usize> {
    let k = i.to_usize()?;
    (k < len).then_some(k)
}

/// Euclidean division: `x == q*y + r`, `0 <= r < |y|`.
pub(crate) fn euclid(x: &BigInt, y: &BigInt) -> (BigInt, BigInt) {
    let q0 = x / y;
    let r0 = x - &q0 * y;
    if r0.is_negative() {
        if y.is_positive() {
            (q0 - 1, r0 + y)
        } else {
            (q0 + 1, r0 - y)
        }
    } else {
        (q0, r0)
    }
}

/// `Some(payload)` if the pattern matches (`payload` is the `Some` payload when bound).
fn spec_pattern_matches(pat: &SpecPattern, v: &SpecValue) -> Option<Option<SpecValue>> {
    match (pat, v) {
        (SpecPattern::Wildcard, _) => Some(None),
        (SpecPattern::Some(_), SpecValue::Option(Some(x))) => Some(Some((**x).clone())),
        (SpecPattern::None, SpecValue::Option(None)) => Some(None),
        (SpecPattern::Variant(i), SpecValue::Enum(_, j)) if i == j => Some(None),
        (SpecPattern::Bool(b), SpecValue::Bool(c)) if b == c => Some(None),
        (SpecPattern::Int(s), SpecValue::Int(x)) if parse_int(s).as_ref() == Some(x) => Some(None),
        _ => None,
    }
}

/// The number of `refinement` obligations raised by the `Coerce` nodes of `e` (one per
/// missing predicate, plus one for a coercion to `nat`).
pub(crate) fn coerce_obligations(p: &Program, e: &Spec) -> u32 {
    let mut n = 0u32;
    makoto_validate::build::visit_spec(e, &mut |x| {
        if let SpecKind::Coerce(inner) = &x.kind {
            n += missing_refinements(p, &inner.ty, &x.ty).len() as u32;
            if x.ty == Ty::MathNat && inner.ty != Ty::MathNat {
                n += 1;
            }
        }
    });
    n
}

/// Whether two specification expressions are identical apart from their spans.
pub(crate) fn same_modulo_spans(a: &Spec, b: &Spec) -> bool {
    fn erase(e: &mut Spec) {
        e.span = Span::DUMMY;
        let erase_binder = |b: &mut Binder| {
            if let Some(r) = &mut b.range {
                erase(&mut r.0);
                erase(&mut r.1);
            }
        };
        match &mut e.kind {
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
            | SpecKind::Variant(..) => {}
            SpecKind::Old(a)
            | SpecKind::Lift(a)
            | SpecKind::Coerce(a)
            | SpecKind::Not(a)
            | SpecKind::Neg(a)
            | SpecKind::Field(a, _)
            | SpecKind::View(a)
            | SpecKind::SeqLen(a)
            | SpecKind::Repeat(a, _)
            | SpecKind::Some(a) => erase(a),
            SpecKind::Binary(_, a, b) | SpecKind::SeqIndex(a, b) | SpecKind::SeqPush(a, b) | SpecKind::SeqConcat(a, b) => {
                erase(a);
                erase(b);
            }
            SpecKind::SeqUpdate(a, b, c) | SpecKind::SeqSubrange(a, b, c) | SpecKind::If(a, b, c) => {
                erase(a);
                erase(b);
                erase(c);
            }
            SpecKind::Machine(_, _, xs) | SpecKind::SeqLit(xs) | SpecKind::Call(_, xs) | SpecKind::Struct(_, xs) | SpecKind::Array(xs) => {
                xs.iter_mut().for_each(erase)
            }
            SpecKind::Match(s, arms) => {
                erase(s);
                for a in arms {
                    if let SpecPattern::Some(Some(b)) = &mut a.pattern {
                        erase_binder(b);
                    }
                    erase(&mut a.body);
                }
            }
            SpecKind::Let(b, v, body) => {
                erase_binder(b);
                erase(v);
                erase(body);
            }
            SpecKind::Forall(bs, body) | SpecKind::Exists(bs, body) => {
                bs.iter_mut().for_each(erase_binder);
                erase(body);
            }
        }
    }
    let (mut x, mut y) = (a.clone(), b.clone());
    erase(&mut x);
    erase(&mut y);
    x == y
}


#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn euclidean_division() {
        let e = |x: i64, y: i64| {
            let (q, r) = euclid(&BigInt::from(x), &BigInt::from(y));
            (q.to_i64().unwrap(), r.to_i64().unwrap())
        };
        assert_eq!(e(-7, 3), (-3, 2));
        assert_eq!(e(7, -3), (-2, 1));
        assert_eq!(e(-7, -3), (3, 2));
        assert_eq!(e(7, 3), (2, 1));
        assert_eq!(e(0, 5), (0, 0));
    }
}
