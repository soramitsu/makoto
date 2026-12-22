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

use crate::value::{machine, machine_wide, missing_refinements, OpaqueKind, Slot, SpecValue, Value};
use crate::Limits;
use makoto_base::Span;
use makoto_core::*;
use num_bigint::BigInt;
use num_traits::{Signed, ToPrimitive, Zero};
use std::cell::{OnceCell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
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

/// Read a sequence element from its existing representation. Executable arrays and
/// slices contain scalars, so converting one selected element takes constant space.
enum SequenceView<'a> {
    Executable(&'a [Value]),
    Spec(Arc<Vec<SpecValue>>),
}

impl SequenceView<'_> {
    fn len(&self) -> usize {
        match self {
            Self::Executable(elements) => elements.len(),
            Self::Spec(elements) => elements.len(),
        }
    }

    fn at(&self, index: usize) -> SpecValue {
        match self {
            Self::Executable(elements) => elements[index].to_spec(),
            Self::Spec(elements) => elements[index].clone(),
        }
    }
}

/// A return from execution can be inspected in place. Whole-value checks and
/// refinement checks share one conversion when they need specification storage.
#[derive(Clone, Copy)]
pub(crate) enum ResultValue<'a> {
    Specification(&'a SpecValue),
    Executable(&'a Value, &'a OnceCell<SpecValue>),
}

impl<'a> ResultValue<'a> {
    pub fn specification(self) -> &'a SpecValue {
        match self {
            Self::Specification(v) => v,
            Self::Executable(v, cache) => cache.get_or_init(|| v.to_spec()),
        }
    }
}

enum Projection<'a> {
    Executable(&'a Value),
    Specification(SpecValue),
}

impl<'a> Projection<'a> {
    /// A `Box` or `Shared` value denotes its payload in specifications (ch. 02 §11.1).
    fn transparent(self) -> Self {
        match self {
            Self::Executable(Value::Box(x)) => Self::Executable(x).transparent(),
            Self::Executable(Value::Shared(x)) => Self::Executable(x).transparent(),
            other => other,
        }
    }

    fn field(self, index: u32) -> R<Self> {
        let item = match self.transparent() {
            Self::Executable(Value::Struct(_, fields)) => fields.get(index as usize).map(Self::Executable),
            Self::Specification(SpecValue::Struct(_, fields)) => fields.get(index as usize).cloned().map(Self::Specification),
            _ => return unknown("internal: field of a non-struct"),
        };
        item.ok_or_else(|| Stop::Unknown("internal: no such field".into()))
    }

    fn into_spec(self) -> SpecValue {
        match self {
            Self::Executable(v) => v.to_spec(),
            Self::Specification(v) => v,
        }
    }
}

/// The state a specification expression is evaluated in.
pub(crate) struct Env<'a> {
    /// Locals at the evaluation point.
    pub cur: &'a [Slot<'a>],
    /// The entry snapshot, for `old(·)`.
    pub old: Option<&'a [Slot<'a>]>,
    pub result: Option<ResultValue<'a>>,
    pub self_value: Option<&'a SpecValue>,
    cache: RefCell<BTreeMap<(bool, u32), SpecValue>>,
}

impl<'a> Env<'a> {
    pub fn new(cur: &'a [Slot<'a>], old: Option<&'a [Slot<'a>]>) -> Self {
        Env { cur, old, result: None, self_value: None, cache: RefCell::new(BTreeMap::new()) }
    }

    fn local_slot(&self, id: LocalId, in_old: bool) -> Option<&Slot<'_>> {
        let slots = if in_old { self.old.unwrap_or(self.cur) } else { self.cur };
        slots.get(id.index())
    }

    pub fn with_result(mut self, r: ResultValue<'a>) -> Self {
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
    /// In a proof reduction, stop at the first undecided operand even if a
    /// later operand could decide the enclosing connective or quantifier.
    strict: bool,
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
        Evaluator { p, limits, steps: 0, depth: 0, peak_depth: 0, memo: None, strict: false, speculative: 0, in_old: false, bounds: Vec::new(), coercions: 0 }
    }

    pub(crate) fn strict(mut self) -> Self {
        self.strict = true;
        self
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
                    Err(Stop::Unknown(r)) if !self.strict => pending = Some(r),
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

    /// Follow only selectors and transparent views. Computed expressions use
    /// ordinary evaluation, including its errors, coercions and resource costs.
    fn projection<'a>(&mut self, env: &'a Env<'_>, e: &Spec) -> R<Projection<'a>> {
        match &e.kind {
            SpecKind::Local(id) => {
                if let Some(v) = env.local_slot(*id, self.in_old).and_then(Slot::value) {
                    self.step()?;
                    return Ok(Projection::Executable(v));
                }
            }
            SpecKind::Result => {
                if let Some(ResultValue::Executable(v, _)) = env.result {
                    self.step()?;
                    return Ok(Projection::Executable(v));
                }
            }
            SpecKind::Field(parent, i) => {
                self.step()?;
                return self.projection(env, parent)?.field(*i);
            }
            SpecKind::View(inner) => {
                self.step()?;
                return self.projection(env, inner);
            }
            SpecKind::Old(inner) => {
                self.step()?;
                return self.at_entry(env, |ev| ev.projection(env, inner));
            }
            _ => {}
        }
        self.eval(env, e).map(Projection::Specification)
    }

    fn sequence_view<'a>(&mut self, env: &'a Env<'_>, e: &Spec) -> R<SequenceView<'a>> {
        match self.projection(env, e)?.transparent() {
            Projection::Executable(Value::Array(elements) | Value::Vec(elements, _)) => Ok(SequenceView::Executable(elements)),
            Projection::Specification(SpecValue::Seq(elements)) => Ok(SequenceView::Spec(elements)),
            other => unknown(format!("internal: a sequence expression evaluated to {:?}", other.into_spec())),
        }
    }

    fn at_entry<T>(&mut self, env: &Env, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        if env.old.is_none() {
            return unknown("no entry snapshot for `old`");
        }
        let saved = std::mem::replace(&mut self.in_old, true);
        let result = f(self);
        self.in_old = saved;
        result
    }

    fn local(&mut self, env: &Env, l: LocalId) -> R<SpecValue> {
        let old = self.in_old;
        if let Some(v) = env.cache.borrow().get(&(old, l.0)) {
            return Ok(v.clone());
        }
        let v = match env.local_slot(l, old) {
            Some(Slot::Val(v)) => v.to_spec(),
            Some(Slot::Shared(v)) => v.to_spec(),
            Some(Slot::Borrowed(v)) => v.to_spec(),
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
            (Ty::Int(it), SpecValue::Int(x)) => it.contains_big(x),
            (Ty::MathNat | Ty::BigUint, SpecValue::Int(x)) => !x.is_negative(),
            (Ty::MathInt | Ty::BigInt, SpecValue::Int(_)) | (Ty::Unit, SpecValue::Unit) | (Ty::Bool, SpecValue::Bool(_)) => true,
            (Ty::Enum(id), SpecValue::Enum(id2, i)) => {
                id == id2
                    && matches!(self.p.types.get(id.index()), Some(TypeDef::Enum(e))
                        if (*i as usize) < e.variants.len() && e.payload(*i).is_empty())
            }
            (Ty::Enum(id), SpecValue::Variant(id2, i, xs)) => {
                let payload = match self.p.types.get(id.index()) {
                    Some(TypeDef::Enum(e)) if id == id2 && (*i as usize) < e.variants.len() && e.payload(*i).len() == xs.len() => {
                        e.payload(*i).to_vec()
                    }
                    _ => return Ok(false),
                };
                for (t, x) in payload.iter().zip(xs.iter()) {
                    if !self.wf(x, t)? {
                        return Ok(false);
                    }
                }
                true
            }
            (Ty::Vec(e), SpecValue::Seq(xs)) => {
                for x in xs.iter() {
                    if !self.wf(x, e)? {
                        return Ok(false);
                    }
                }
                true
            }
            // `Box` and `Shared` denote their payload; cells and tasks have no specification
            // value, and their content is not part of `wf` (ch. 03 §6.4).
            (Ty::Box(e) | Ty::Shared(e), _) => self.wf(v, e)?,
            (Ty::Mutex(_), SpecValue::Opaque(OpaqueKind::Mutex, _))
            | (Ty::Atomic(_), SpecValue::Opaque(OpaqueKind::Atomic, _))
            | (Ty::Task(_), SpecValue::Opaque(OpaqueKind::Task, _)) => true,
            (Ty::MathMap(kt, vt), SpecValue::Map(m)) => {
                for (k, x) in m.iter() {
                    if !self.wf(k, kt)? || !self.wf(x, vt)? {
                        return Ok(false);
                    }
                }
                true
            }
            (Ty::MathSet(et), SpecValue::Set(s)) => {
                for x in s.iter() {
                    if !self.wf(x, et)? {
                        return Ok(false);
                    }
                }
                true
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
                Some(v) => Ok(v.specification().clone()),
                None => unknown("internal: `result` without a result"),
            },
            SpecKind::Old(x) => self.at_entry(env, |ev| ev.eval(env, x)),
            SpecKind::Int(s) => match parse_int(s) {
                Some(v) => Ok(SpecValue::Int(v)),
                None => unknown(format!("internal: bad integer literal {s}")),
            },
            SpecKind::Bool(b) => Ok(SpecValue::Bool(*b)),
            SpecKind::Unit => Ok(SpecValue::Unit),
            SpecKind::IntMin(t) => Ok(SpecValue::Int(t.min_big())),
            SpecKind::IntMax(t) => Ok(SpecValue::Int(t.max_big())),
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
            SpecKind::BigBits(op, args) => {
                let Some(first) = args.first() else { return unknown("internal: bitwise operation without operands") };
                let a = self.int(env, first)?;
                let b = args.get(1).map(|x| self.int(env, x)).transpose()?;
                match makoto_core::big_bits(*op, &a, b.as_ref()) {
                    Some(r) => Ok(SpecValue::Int(r)),
                    None => unknown("internal: invalid arbitrary-precision bitwise operation"),
                }
            }
            SpecKind::Machine(op, t, args) if t.is_wide() => {
                let mut xs = Vec::with_capacity(args.len());
                for a in args {
                    xs.push(self.int(env, a)?);
                }
                match machine_wide(*op, *t, &xs) {
                    Some(r) => Ok(SpecValue::Int(r)),
                    None => self.domain(e.span, format!("{op:?} at {t} outside its domain")),
                }
            }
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
            SpecKind::Field(x, i) => {
                // Whole aggregate fields reuse the materialized root across
                // clauses. A scalar field or a further projection needs no copy.
                let parent = if matches!(e.ty, Ty::Array(..) | Ty::Struct(_) | Ty::Option(_)) {
                    Projection::Specification(self.eval(env, x)?)
                } else {
                    self.projection(env, x)?
                };
                Ok(parent.field(*i)?.into_spec())
            }
            SpecKind::View(x) => self.eval(env, x),
            SpecKind::SeqLen(x) => Ok(SpecValue::Int(BigInt::from(self.sequence_view(env, x)?.len()))),
            SpecKind::SeqIndex(s, i) => {
                let s = self.sequence_view(env, s)?;
                let i = self.int(env, i)?;
                match index_of(&i, s.len()) {
                    Some(k) => Ok(s.at(k)),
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
                // Avoid expanding a borrowed tree just to inspect an
                // option tag. A binding arm still needs the full payload.
                let v = if matches!(s.ty, Ty::Option(_)) && arms.iter().all(|arm| match &arm.pattern {
                    SpecPattern::None | SpecPattern::Some(None) | SpecPattern::Wildcard => true,
                    SpecPattern::Bind { binders, .. } => binders.iter().all(Option::is_none),
                    _ => false,
                }) {
                    match self.projection(env, s)?.transparent() {
                        Projection::Executable(Value::Option(payload)) => {
                            let present = payload.is_some();
                            for arm in arms {
                                let applies = match &arm.pattern {
                                    SpecPattern::Wildcard => true,
                                    SpecPattern::None => !present,
                                    SpecPattern::Some(None) => present,
                                    SpecPattern::Bind { variant, binders } =>
                                        *variant == u32::from(present) && binders.len() == usize::from(present),
                                    _ => false,
                                };
                                if applies {
                                    return self.eval(env, &arm.body);
                                }
                            }
                            return unknown("internal: no match arm applies");
                        }
                        other => other.into_spec(),
                    }
                } else {
                    self.eval(env, s)?
                };
                for arm in arms {
                    if let Some(binds) = spec_pattern_binds(&arm.pattern, &v) {
                        let pushed = binds.len();
                        self.bounds.extend(binds);
                        let r = self.eval(env, &arm.body);
                        self.bounds.truncate(self.bounds.len() - pushed);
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
            SpecKind::Variant(id, i, payload) => {
                let mut out = Vec::with_capacity(payload.len());
                for x in payload {
                    out.push(self.eval(env, x)?);
                }
                Ok(SpecValue::variant(*id, *i, out))
            }
            SpecKind::MapEmpty => Ok(SpecValue::Map(Arc::new(BTreeMap::new()))),
            SpecKind::MapInsert(m, k, v) => {
                let m = self.map(env, m)?;
                let k = self.eval(env, k)?;
                let v = self.eval(env, v)?;
                let mut out = (*m).clone();
                out.insert(k, v);
                Ok(SpecValue::Map(Arc::new(out)))
            }
            SpecKind::MapRemove(m, k) => {
                let m = self.map(env, m)?;
                let k = self.eval(env, k)?;
                if !m.contains_key(&k) {
                    return Ok(SpecValue::Map(m));
                }
                let mut out = (*m).clone();
                out.remove(&k);
                Ok(SpecValue::Map(Arc::new(out)))
            }
            SpecKind::MapGet(m, k) => {
                let m = self.map(env, m)?;
                let k = self.eval(env, k)?;
                Ok(SpecValue::Option(m.get(&k).map(|v| Arc::new(v.clone()))))
            }
            SpecKind::MapDom(m) => {
                let m = self.map(env, m)?;
                Ok(SpecValue::Set(Arc::new(m.keys().cloned().collect())))
            }
            SpecKind::SetEmpty => Ok(SpecValue::Set(Arc::new(BTreeSet::new()))),
            SpecKind::SetInsert(s, x) | SpecKind::SetRemove(s, x) => {
                let s = self.set(env, s)?;
                let x = self.eval(env, x)?;
                let insert = matches!(e.kind, SpecKind::SetInsert(..));
                if s.contains(&x) == insert {
                    return Ok(SpecValue::Set(s));
                }
                let mut out = (*s).clone();
                if insert {
                    out.insert(x);
                } else {
                    out.remove(&x);
                }
                Ok(SpecValue::Set(Arc::new(out)))
            }
            SpecKind::SetContains(s, x) => {
                let s = self.set(env, s)?;
                let x = self.eval(env, x)?;
                Ok(SpecValue::Bool(s.contains(&x)))
            }
            SpecKind::SetLen(s) => Ok(SpecValue::Int(BigInt::from(self.set(env, s)?.len()))),
            SpecKind::Tag(x) => {
                let tag = match self.projection(env, x)?.transparent() {
                    Projection::Executable(v) => v.tag(),
                    Projection::Specification(v) => v.tag(),
                };
                match tag {
                    Some(k) => Ok(SpecValue::Int(BigInt::from(k))),
                    None => unknown("internal: the tag of a value that is not an enum or Option"),
                }
            }
            SpecKind::Capacity(x) => match self.projection(env, x)?.transparent() {
                Projection::Executable(Value::Vec(_, cap)) => Ok(SpecValue::Int(BigInt::from(*cap))),
                Projection::Executable(_) => unknown("internal: the capacity of a value that is not a Vec"),
                // A `Vec` seen as a sequence has lost its capacity (an example argument, a
                // ghost value): not checkable here.
                Projection::Specification(_) => unknown("the capacity of a specification value is not known"),
            },
        }
    }

    fn map(&mut self, env: &Env, e: &Spec) -> R<Arc<BTreeMap<SpecValue, SpecValue>>> {
        match self.eval(env, e)? {
            SpecValue::Map(m) => Ok(m),
            other => unknown(format!("internal: a map expression evaluated to {other:?}")),
        }
    }

    fn set(&mut self, env: &Env, e: &Spec) -> R<Arc<BTreeSet<SpecValue>>> {
        match self.eval(env, e)? {
            SpecValue::Set(s) => Ok(s),
            other => unknown(format!("internal: a set expression evaluated to {other:?}")),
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
                    Err(Stop::Unknown(r)) if !self.strict => {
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
            Eq | Ne if matches!(a.kind, SpecKind::None) || matches!(b.kind, SpecKind::None) => {
                // The option tag alone determines equality with None. Project both
                // sides in order, preserving steps and failures without lifting a
                // potentially deep borrowed child to a specification value.
                let absent = |v: Projection<'_>| matches!(v.transparent(),
                    Projection::Executable(Value::Option(None)) | Projection::Specification(SpecValue::Option(None)));
                let x = self.projection(env, a).map(absent);
                let y = self.projection(env, b).map(absent);
                let eq = x? == y?;
                boolv(if op == Eq { eq } else { !eq })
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
                Err(Stop::Unknown(r)) if !self.strict => {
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

/// The bound variables a specification pattern binds, if it matches (ch. 02 §11.2).
pub(crate) fn spec_pattern_binds(pat: &SpecPattern, v: &SpecValue) -> Option<Vec<(BoundId, SpecValue)>> {
    match (pat, v) {
        (SpecPattern::Wildcard, _) => Some(Vec::new()),
        (SpecPattern::Some(b), SpecValue::Option(Some(x))) => {
            Some(b.as_ref().map(|b| (b.id, (**x).clone())).into_iter().collect())
        }
        (SpecPattern::None, SpecValue::Option(None)) => Some(Vec::new()),
        (SpecPattern::Variant(i), SpecValue::Enum(_, j) | SpecValue::Variant(_, j, _)) if i == j => Some(Vec::new()),
        (SpecPattern::Bool(b), SpecValue::Bool(c)) if b == c => Some(Vec::new()),
        (SpecPattern::Int(s), SpecValue::Int(x)) if parse_int(s).as_ref() == Some(x) => Some(Vec::new()),
        (SpecPattern::Bind { variant, binders }, v) if v.tag() == Some(*variant) => {
            let payload = v.payload();
            if binders.len() != payload.len() {
                return None;
            }
            Some(binders.iter().zip(payload).filter_map(|(b, x)| b.as_ref().map(|b| (b.id, x))).collect())
        }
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
            | SpecKind::MapEmpty
            | SpecKind::SetEmpty => {}
            SpecKind::Variant(_, _, xs) => xs.iter_mut().for_each(erase),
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
            | SpecKind::Capacity(a) => erase(a),
            SpecKind::Binary(_, a, b)
            | SpecKind::SeqIndex(a, b)
            | SpecKind::SeqPush(a, b)
            | SpecKind::SeqConcat(a, b)
            | SpecKind::MapRemove(a, b)
            | SpecKind::MapGet(a, b)
            | SpecKind::SetInsert(a, b)
            | SpecKind::SetRemove(a, b)
            | SpecKind::SetContains(a, b) => {
                erase(a);
                erase(b);
            }
            SpecKind::SeqUpdate(a, b, c) | SpecKind::SeqSubrange(a, b, c) | SpecKind::If(a, b, c) | SpecKind::MapInsert(a, b, c) => {
                erase(a);
                erase(b);
                erase(c);
            }
            SpecKind::Machine(_, _, xs) | SpecKind::BigBits(_, xs) | SpecKind::SeqLit(xs) | SpecKind::Call(_, xs) | SpecKind::Struct(_, xs) | SpecKind::Array(xs) => {
                xs.iter_mut().for_each(erase)
            }
            SpecKind::Match(s, arms) => {
                erase(s);
                for a in arms {
                    match &mut a.pattern {
                        SpecPattern::Some(Some(b)) => erase_binder(b),
                        SpecPattern::Bind { binders, .. } => binders.iter_mut().flatten().for_each(erase_binder),
                        SpecPattern::Some(None)
                        | SpecPattern::None
                        | SpecPattern::Variant(_)
                        | SpecPattern::Int(_)
                        | SpecPattern::Bool(_)
                        | SpecPattern::Wildcard => {}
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
    fn comparing_option_tags_preserves_old_snapshots_and_spec_steps() {
        use makoto_validate::build::{s_eq, s_local, s_ne, s_none, s_old, ProgramBuilder};

        let p = ProgramBuilder::new("options").finish();
        let child = Value::Option(Some(Box::new(Value::Bool(true))));
        let current = [Slot::Borrowed(&child)];
        let entry = [Slot::Val(Value::Option(None))];
        let env = Env::new(&current, Some(&entry));
        let arg = s_local(LocalId(0), Ty::Option(Box::new(Ty::Bool)));
        let absent = s_none(Ty::Bool);
        for (expr, nodes, expected) in [
            (s_eq(arg.clone(), absent.clone()), 3, false),
            (s_eq(absent.clone(), s_old(arg.clone())), 4, true),
            (s_ne(absent.clone(), arg.clone()), 3, true),
            (s_ne(s_old(arg), absent), 4, false),
        ] {
            for budget in 0..=nodes {
                let limits = Limits { max_spec_steps: budget, ..Limits::default() };
                let result = Evaluator::new(&p, limits).eval(&env, &expr);
                if budget < nodes {
                    assert_eq!(result, unknown(format!("evaluation step limit ({budget}) reached")));
                } else {
                    assert_eq!(result, Ok(SpecValue::Bool(expected)));
                }
            }
        }
        assert!(env.cache.borrow().is_empty());
    }

    #[test]
    fn local_sequence_lengths_preserve_snapshots_and_step_limits() {
        use makoto_validate::build::{s_len, s_local, s_old, s_view, ProgramBuilder};

        let p = ProgramBuilder::new("lengths").finish();
        let arg = s_view(s_local(LocalId(0), Ty::Slice(Box::new(Ty::Bool))));
        let length = s_len(arg.clone());
        let current = [Slot::Val(Value::Array(vec![Value::Bool(true); 5]))];
        let entry = [Slot::Val(Value::Array(vec![]))];
        let env = Env::new(&current, Some(&entry));
        for budget in 0..=4 {
            let limits = Limits { max_spec_steps: budget, ..Limits::default() };
            for (expr, nodes, expected) in [(&length, 3, 5), (&s_old(length.clone()), 4, 0)] {
                let result = Evaluator::new(&p, limits).eval(&env, expr);
                if budget < nodes {
                    assert_eq!(result, unknown(format!("evaluation step limit ({budget}) reached")));
                } else {
                    assert_eq!(result, Ok(SpecValue::int(expected)));
                }
            }
        }
        assert!(env.cache.borrow().is_empty());
        for slot in [Slot::GhostUnknown("undecided".into()), Slot::Uninit, Slot::Val(Value::Bool(false))] {
            let slots = [slot];
            let env = Env::new(&slots, None);
            let mut ev = Evaluator::new(&p, Limits::default());
            assert_eq!(ev.sequence_view(&env, &arg).map(|s| s.len()), ev.seq(&env, &arg).map(|xs| xs.len()));
        }
    }

    #[test]
    fn local_sequence_index_matches_materialized_sequence() {
        use makoto_validate::build::{s_index, s_int, s_local, s_old, s_view, ProgramBuilder};

        let p = ProgramBuilder::new("index").finish();
        let arg = s_view(s_local(LocalId(0), Ty::Slice(Box::new(Ty::Int(IntTy::I16)))));
        let current = Value::Array(vec![Value::int(3, IntTy::I16), Value::int(-7, IntTy::I16)]);
        let entry = Value::Array(vec![Value::int(8, IntTy::I16)]);
        let ghost = [Slot::Ghost(current.to_spec())];
        let ghost_entry = [Slot::Ghost(entry.to_spec())];
        let materialized = Env::new(&ghost, Some(&ghost_entry));
        let cur = [Slot::Val(current)];
        let old = [Slot::Val(entry)];
        let executable = Env::new(&cur, Some(&old));
        for k in [-1, 0, 1, 2, i128::MAX] {
            let index = s_index(arg.clone(), s_int(k));
            for expr in [&index, &s_old(index.clone())] {
                for budget in 0..=5 {
                    let limits = Limits { max_spec_steps: budget, ..Limits::default() };
                    assert_eq!(Evaluator::new(&p, limits).eval(&executable, expr),
                               Evaluator::new(&p, limits).eval(&materialized, expr));
                }
            }
        }
        assert!(executable.cache.borrow().is_empty());
        // The sequence is evaluated first, even if evaluating the index would fail.
        let slots = [Slot::GhostUnknown("missing sequence".into()), Slot::Uninit];
        let expr = s_index(arg, s_local(LocalId(1), Ty::MathInt));
        assert_eq!(Evaluator::new(&p, Limits::default()).eval(&Env::new(&slots, None), &expr), unknown("missing sequence"));
    }

    #[test]
    fn projected_fields_match_whole_values_at_every_step_budget() {
        use makoto_validate::build::{s_field, s_index, s_int, s_len, s_local, s_old, s_result, s_view, ProgramBuilder};

        let mut pb = ProgramBuilder::new("fields");
        let byte = Ty::Int(IntTy::U8);
        let bytes = Ty::Array(Box::new(byte.clone()), 3);
        let inner = pb.add_struct("main", "Inner", &[("tag", byte.clone()), ("data", bytes.clone())], false);
        let outer = pb.add_struct("main", "Outer", &[("payload", bytes.clone()), ("inner", Ty::Struct(inner))], false);
        let p = pb.finish();
        let record = |tag| {
            let v = Value::int(tag, IntTy::U8);
            let data = Value::Array(vec![v.clone(); 3]);
            Value::Struct(outer, vec![data.clone(), Value::Struct(inner, vec![v, data])])
        };
        let cur = [Slot::Shared(Arc::new(record(10)))];
        let old = [Slot::Val(record(20))];
        let ret = record(30);
        let converted = OnceCell::new();
        let env = Env::new(&cur, Some(&old)).with_result(ResultValue::Executable(&ret, &converted));
        let ghost_cur = [Slot::Ghost(record(10).to_spec())];
        let ghost_old = [Slot::Ghost(record(20).to_spec())];
        let spec_ret = ret.to_spec();
        let materialized = Env::new(&ghost_cur, Some(&ghost_old)).with_result(ResultValue::Specification(&spec_ret));
        let local = s_local(LocalId(0), Ty::Struct(outer));
        let result = s_result(Ty::Struct(outer));
        for (base, expected) in [(local.clone(), 10), (s_old(local.clone()), 20), (result.clone(), 30)] {
            let nested = s_field(base, 1, Ty::Struct(inner));
            let tag = s_field(nested.clone(), 0, byte.clone());
            let field = s_view(s_field(nested.clone(), 1, bytes.clone()));
            let first = s_index(field.clone(), s_int(0));
            let bad = s_index(field.clone(), s_int(3));
            let missing = s_field(nested, 99, byte.clone());
            for (expr, want) in [(&tag, expected), (&first, expected), (&s_len(field.clone()), 3)] {
                assert_eq!(Evaluator::new(&p, Limits::default()).eval(&env, expr), Ok(SpecValue::int(want)));
            }
            for expr in [&tag, &first, &bad, &s_old(first.clone()), &missing, &s_len(field)] {
                for budget in 0..=9 {
                    let limits = Limits { max_spec_steps: budget, ..Limits::default() };
                    let mut projected = Evaluator::new(&p, limits);
                    let mut full = Evaluator::new(&p, limits);
                    assert_eq!(projected.eval(&env, expr), full.eval(&materialized, expr));
                    assert_eq!(projected.steps, full.steps);
                    assert!(!projected.in_old);
                }
            }
            assert_eq!(Evaluator::new(&p, Limits::default()).eval(&env, &missing), unknown("internal: no such field"));
        }
        assert!(env.cache.borrow().is_empty() && converted.get().is_none());
        // A contract comparing whole aggregate fields can share the full return
        // conversion across clauses, just as a whole-result equality can.
        let payload = s_field(result, 0, bytes);
        let mut ev = Evaluator::new(&p, Limits::default());
        let (Ok(SpecValue::Seq(a)), Ok(SpecValue::Seq(b))) = (ev.eval(&env, &payload), ev.eval(&env, &payload)) else {
            panic!("expected an aggregate field");
        };
        assert!(Arc::ptr_eq(&a, &b) && converted.get().is_some());
    }

    #[test]
    fn projection_errors_precede_index_evaluation_and_restore_old_state() {
        use makoto_validate::build::{s_field, s_index, s_local, s_old, s_view, ProgramBuilder};
        let p = ProgramBuilder::new("absent_field").finish();
        let bytes = Ty::Array(Box::new(Ty::Bool), 4);
        let malformed = s_view(s_field(s_local(LocalId(0), Ty::Bool), 0, bytes));
        let expr = s_index(malformed, s_local(LocalId(1), Ty::MathInt));
        let cur = [Slot::Val(Value::Bool(true)), Slot::Uninit];
        let old = [Slot::GhostUnknown("old value unavailable".into())];
        let env = Env::new(&cur, Some(&old));
        let mut ev = Evaluator::new(&p, Limits::default());
        assert_eq!(ev.eval(&env, &s_old(expr.clone())), unknown("old value unavailable"));
        assert!(!ev.in_old);
        assert_eq!(ev.eval(&env, &expr), unknown("internal: field of a non-struct"));
        assert_eq!(ev.eval(&Env::new(&cur, None), &s_old(expr)), unknown("no entry snapshot for `old`"));
    }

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

#[cfg(test)]
mod semantics;
