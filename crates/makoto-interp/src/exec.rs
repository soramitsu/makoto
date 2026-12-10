//! Execution of Core statements (ch. 03 §4.2) and the dynamic contract checks.

use crate::spec_eval::{coerce_obligations, same_modulo_spans, Env, Evaluator, Memo, ResultValue, Stop};
use crate::value::{
    arith, bitnot, cast, compare, fits, has_refinement, missing_refinements, neg, strip, to_exec, FaultClass, Slot,
    SpecValue, Value,
};
use crate::{
    CheckClass, CheckId, CheckLoc, CheckRecord, CheckStats, ConstantInconsistency, ConstantsReport, DomainViolation, Error, ExampleReport,
    Fault, Limits, Outcome, ResourceLimit, Run, Verdict,
};
use makoto_base::Span;
use makoto_core::*;
use num_bigint::BigInt;
use num_traits::Signed;
use std::io::{Read, Write};

/// Why execution stopped abnormally.
pub(crate) enum Abort {
    Fault(Fault),
    Limit(ResourceLimit),
    Io(std::io::Error),
    /// The interpreter found Core it cannot execute (a validator gap or an interpreter bug).
    Internal(String),
}

type X<T> = Result<T, Abort>;

fn internal<T>(m: impl Into<String>) -> X<T> {
    Err(Abort::Internal(m.into()))
}

enum Flow {
    Normal,
    Return(Value),
}

struct Frame<'p> {
    fid: FnId,
    f: &'p Func,
    slots: Vec<Slot>,
    /// The entry snapshot: the parameters at entry.
    entry: Vec<Slot>,
    /// The function's measure at entry, for the descent check of self-recursive calls.
    entry_measure: Option<Result<Vec<BigInt>, Stop>>,
}

/// Collects check results for one run.
#[derive(Default)]
struct Recorder {
    violations: Vec<CheckRecord>,
    unknown: Vec<CheckRecord>,
    domain: Vec<DomainViolation>,
    stats: CheckStats,
    dropped: u64,
    max: usize,
}

impl Recorder {
    fn push<T>(list: &mut Vec<T>, dropped: &mut u64, max: usize, x: T) {
        if list.len() < max {
            list.push(x);
        } else {
            *dropped += 1;
        }
    }

    /// Record the result of a check whose claim is `expect`.
    fn check(&mut self, id: CheckId, span: Span, r: Result<bool, Stop>, expect: bool) -> Verdict {
        let verdict = match r {
            Ok(b) if b == expect => {
                self.stats.held += 1;
                Verdict::Holds
            }
            Ok(_) => {
                self.stats.failed += 1;
                Verdict::Fails
            }
            Err(Stop::Unknown(reason)) => {
                self.stats.unknown += 1;
                Verdict::Unknown(reason)
            }
            Err(Stop::Domain { span: at, reason, .. }) => {
                self.stats.ill_defined += 1;
                let d = DomainViolation { item: id.item.clone(), loc: id.loc.clone(), check: Some(id.clone()), span: at, reason: reason.clone() };
                Self::push(&mut self.domain, &mut self.dropped, self.max, d);
                Verdict::IllDefined(reason)
            }
        };
        let rec = CheckRecord { id, span, verdict: verdict.clone() };
        match &verdict {
            Verdict::Fails => Self::push(&mut self.violations, &mut self.dropped, self.max, rec),
            Verdict::Unknown(_) => Self::push(&mut self.unknown, &mut self.dropped, self.max, rec),
            _ => {}
        }
        verdict
    }

    fn domain(&mut self, item: &QName, loc: CheckLoc, span: Span, reason: String) {
        self.stats.ill_defined += 1;
        let d = DomainViolation { item: item.clone(), loc, check: None, span, reason };
        Self::push(&mut self.domain, &mut self.dropped, self.max, d);
    }
}

pub(crate) struct Machine<'p> {
    coverage: Option<&'p crate::ExecutionCoverage>,
    p: &'p Program,
    limits: Limits,
    check: bool,
    out: Vec<u8>,
    input: Option<&'p mut (dyn Read + Send)>,
    stream: Option<&'p mut (dyn Write + Send)>,
    steps: u64,
    workspace_bytes: u64,
    depth: u32,
    rec: Recorder,
    memo: Memo,
    /// Computed on the first checked call with a mutable parameter.
    mut_entry_needed: std::collections::BTreeMap<FnId, bool>,
}

/// Bind harness arguments to the parameters of `f`, validating their shapes.
pub(crate) fn bind_arguments(p: &Program, f: FnId, args: &[Value], ghost_args: &[SpecValue]) -> Result<Vec<Slot>, Error> {
    let func = p.fns.get(f.index()).ok_or(Error::NoSuchFunction(f))?;
    if func.intrinsic.is_some() {
        return Err(Error::BadArguments(format!("{} is an intrinsic", func.name)));
    }
    let nvalue = func.params.iter().filter(|x| x.mode != ParamMode::Ghost).count();
    let nghost = func.params.len() - nvalue;
    if args.len() != nvalue || ghost_args.len() != nghost {
        return Err(Error::BadArguments(format!(
            "{} takes {nvalue} executable and {nghost} ghost arguments, given {} and {}",
            func.name,
            args.len(),
            ghost_args.len()
        )));
    }
    let (mut a, mut g) = (args.iter(), ghost_args.iter());
    let mut slots = Vec::new();
    for (k, prm) in func.params.iter().enumerate() {
        let ty = &func.locals[prm.local.index()].ty;
        if prm.mode == ParamMode::Ghost {
            slots.push(Slot::Ghost(g.next().cloned().unwrap_or(SpecValue::Unit)));
        } else {
            let v = a.next().cloned().unwrap_or(Value::Unit);
            if !fits(p, &v, ty) {
                return Err(Error::BadArguments(format!("argument {k} of {} does not fit its type", func.name)));
            }
            slots.push(Slot::Val(v));
        }
    }
    Ok(slots)
}

/// Re-check every constant (`ConstDef::value`): evaluate its literal tree, deciding the
/// refinement predicate of each `Coerce` leaf, and check `wf` of the value at the declared
/// type. The front end has already rejected every violation as a compile error, so a failure
/// here is an internal inconsistency, not an obligation of the program.
pub(crate) fn check_constants(p: &Program, limits: Limits) -> ConstantsReport {
    let mut report = ConstantsReport::default();
    for c in &p.consts {
        let mut ev = Evaluator::new(p, limits);
        let env = Env::new(&[], None);
        let r = ev.eval(&env, &c.value).and_then(|v| ev.wf(&v, &c.ty).map(|ok| (v, ok)));
        report.predicates_checked += ev.coercions_checked();
        let failure = match r {
            Ok((_, true)) => None,
            Ok((_, false)) => Some((c.span, format!("the value is not well-formed at its declared type `{}`", makoto_validate::pretty::ty(p, &c.ty)))),
            Err(Stop::Domain { span, reason }) => Some((span, reason)),
            Err(Stop::Unknown(reason)) => {
                report.undecided.push((c.name.clone(), reason));
                None
            }
        };
        if let Some((span, reason)) = failure {
            report.inconsistencies.push(ConstantInconsistency {
                constant: c.name.clone(),
                span,
                reason: format!("front end admitted a constant that violates its type: {reason}"),
            });
        }
    }
    report
}

/// The values a check of a pattern binds.
fn switch_matches(pat: &Pattern, v: &Value) -> Option<Option<(LocalId, Value)>> {
    match (pat, v) {
        (Pattern::Wildcard, _) => Some(None),
        (Pattern::Some(b), Value::Option(Some(x))) => Some(b.map(|l| (l, (**x).clone()))),
        (Pattern::None, Value::Option(None)) => Some(None),
        (Pattern::Variant(i), Value::Enum(_, j)) if i == j => Some(None),
        (Pattern::Bool(b), Value::Bool(c)) if b == c => Some(None),
        (Pattern::Int(s), Value::Int(x, _)) if s.parse::<i128>().ok() == Some(*x) => Some(None),
        _ => None,
    }
}

fn spec_pattern_payload(pat: &SpecPattern, v: &SpecValue) -> Option<Option<(BoundId, SpecValue)>> {
    match (pat, v) {
        (SpecPattern::Wildcard, _) => Some(None),
        (SpecPattern::Some(b), SpecValue::Option(Some(x))) => Some(b.as_ref().map(|b| (b.id, (**x).clone()))),
        (SpecPattern::None, SpecValue::Option(None)) => Some(None),
        (SpecPattern::Variant(i), SpecValue::Enum(_, j)) if i == j => Some(None),
        (SpecPattern::Bool(b), SpecValue::Bool(c)) if b == c => Some(None),
        (SpecPattern::Int(s), SpecValue::Int(x)) if parse_int(s).as_ref() == Some(x) => Some(None),
        _ => None,
    }
}

/// `new` is below `old` in the order of ch. 02 §3.2: at the first differing component `j`,
/// `new[j] < old[j]` and `0 <= old[j]`.
fn descends(old: &[BigInt], new: &[BigInt]) -> bool {
    for (o, n) in old.iter().zip(new) {
        if n != o {
            return n < o && !o.is_negative();
        }
    }
    false
}

/// Whether a type is an aggregate (not a scalar and not unit).
fn is_aggregate(p: &Program, t: &Ty) -> bool {
    matches!(strip(p, t), Ty::Array(..) | Ty::Slice(_) | Ty::Struct(_) | Ty::Option(_))
}

fn uses_old(expr: &Spec) -> bool {
    let mut found = false;
    makoto_validate::build::visit_spec(expr, &mut |node| found |= matches!(node.kind, SpecKind::Old(_)));
    found
}

/// Preconditions run before the body. Afterwards only an old-expression or
/// a recursive call's entry measure can observe the original mutable value.
/// Retain the snapshot for proof blocks, which can contain nested assertions.
fn body_needs_entry(body: &[Stmt]) -> bool {
    body.iter().any(|stmt| match &stmt.kind {
        StmtKind::Ghost(_) => true,
        StmtKind::While { head, body, invariants, decreases, .. } => {
            invariants.iter().any(|c| uses_old(&c.prop)) || decreases.iter().any(uses_old)
                || body_needs_entry(head) || body_needs_entry(body)
        }
        StmtKind::If { then_block, else_block, .. } => body_needs_entry(then_block) || body_needs_entry(else_block),
        StmtKind::Switch { arms, .. } => arms.iter().any(|arm| body_needs_entry(&arm.body)),
        StmtKind::Call { ghost_args, .. } => ghost_args.iter().any(uses_old),
        StmtKind::Let { .. } | StmtKind::BoundsCheck { .. } | StmtKind::Assign { .. }
        | StmtKind::Return { .. } | StmtKind::Unreachable => false,
        // [0.2] No nested block or ghost argument; executing one is refused in `stmt`.
        StmtKind::Break { .. } | StmtKind::Continue { .. } | StmtKind::VariantCheck { .. }
        | StmtKind::RangeCheck { .. } | StmtKind::Drop { .. } | StmtKind::Spawn { .. }
        | StmtKind::WithLock { .. } => false,
    })
}

impl<'p> Machine<'p> {
    pub(crate) fn new(p: &'p Program, limits: Limits, check: bool, coverage: Option<&'p crate::ExecutionCoverage>) -> Self {
        Machine { p, limits, check, coverage, input: None, stream: None, out: Vec::new(), steps: 0, workspace_bytes: 0, depth: 0, rec: Recorder { max: limits.max_records, ..Recorder::default() }, memo: Memo::default(), mut_entry_needed: Default::default() }
    }

    pub(crate) fn with_io(mut self, input: &'p mut (dyn Read + Send), output: &'p mut (dyn Write + Send)) -> Self {
        self.input = Some(input);
        self.stream = Some(output);
        self
    }

    fn read_byte(&mut self) -> X<Value> {
        // Test, example and embedded runs default to a deterministic empty stream.
        let Some(input) = &mut self.input else { return Ok(Value::Option(None)) };
        let mut byte = [0u8; 1];
        loop {
            match input.read(&mut byte) {
                Ok(0) => return Ok(Value::Option(None)),
                Ok(_) => return Ok(Value::Option(Some(Box::new(Value::Int(i128::from(byte[0]), IntTy::U8))))),
                Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                Err(e) => return Err(Abort::Io(std::io::Error::new(e.kind(), format!("read_byte: stdin read failed: {e}")))),
            }
        }
    }

    fn finish(self, outcome: Outcome, referents: Vec<Option<Value>>) -> Run {
        Run {
            outcome,
            output: self.out,
            violations: self.rec.violations,
            unknown: self.rec.unknown,
            domain_violations: self.rec.domain,
            stats: self.rec.stats,
            dropped_records: self.rec.dropped,
            steps: self.steps,
            referents,
        }
    }

    fn ev(&self) -> Evaluator<'p> {
        Evaluator::new(self.p, self.limits).with_memo(&self.memo)
    }

    /// Run function `fid` on parameter slots `params`; optionally check its `requires` at
    /// the harness entry.
    pub(crate) fn run_function(mut self, fid: FnId, params: Vec<Slot>, check_requires: bool) -> Result<Run, Error> {
        let f = self.p.fns.get(fid.index()).ok_or(Error::NoSuchFunction(fid))?;
        if self.check && check_requires {
            let env = Env::new(&params, Some(&params));
            self.check_clauses(&env, &f.requires, &f.name, CheckLoc::Entry, CheckClass::Precondition, 0, &[]);
        }
        match self.call_function(fid, params) {
            Ok((v, finals)) => {
                let referents = f
                    .params
                    .iter()
                    .enumerate()
                    .map(|(k, prm)| match prm.mode {
                        ParamMode::RefMut => finals.get(k).and_then(Slot::value).cloned(),
                        _ => None,
                    })
                    .collect();
                Ok(self.finish(Outcome::Returned(v), referents))
            }
            Err(Abort::Fault(fault)) => Ok(self.finish(Outcome::Fault(fault), Vec::new())),
            Err(Abort::Limit(l)) => Ok(self.finish(Outcome::ResourceLimit(l), Vec::new())),
            Err(Abort::Internal(m)) => Err(Error::Internal(m)),
            Err(Abort::Io(e)) => Err(Error::Io(e)),
        }
    }

    /// Check clauses in order; a clause from a refinement has class `refinement` and the
    /// others `class`, each numbered within its class (refinements from `refinement_base`).
    #[allow(clippy::too_many_arguments)]
    fn check_clauses(
        &mut self,
        env: &Env,
        clauses: &[Clause],
        item: &QName,
        loc: CheckLoc,
        class: CheckClass,
        refinement_base: u32,
        bounds: &[(BoundId, SpecValue)],
    ) -> u32 {
        let (mut n, mut r) = (0u32, refinement_base);
        for c in clauses {
            let (cls, ord) = if c.origin == ClauseOrigin::Refinement {
                r += 1;
                (CheckClass::Refinement, r)
            } else {
                n += 1;
                (class, n)
            };
            let res = self.ev().with_bounds(bounds.to_vec()).truth(env, &c.prop);
            let id = CheckId { item: item.clone(), loc: loc.clone(), class: cls, ordinal: ord };
            self.rec.check(id, c.span, res, true);
        }
        r
    }

    fn tick(&mut self) -> X<()> {
        self.steps += 1;
        if self.steps > self.limits.max_steps {
            return Err(Abort::Limit(ResourceLimit::Steps(self.limits.max_steps)));
        }
        Ok(())
    }

    fn emit(&mut self, bytes: &[u8]) -> X<()> {
        if (self.out.len() + bytes.len()) as u64 > self.limits.max_output_bytes {
            return Err(Abort::Limit(ResourceLimit::Output(self.limits.max_output_bytes)));
        }
        if let Some(sink) = &mut self.stream {
            sink.write_all(bytes).map_err(Abort::Io)?;
        }
        self.out.extend_from_slice(bytes);
        Ok(())
    }

    /// Execute a package-defined function on its parameter slots; returns the result and the
    /// final parameter slots.
    fn call_function(&mut self, fid: FnId, mut slots: Vec<Slot>) -> X<(Value, Vec<Slot>)> {
        let p = self.p;
        let Some(f) = p.fns.get(fid.index()) else { return internal("no such function") };
        let Some(body) = &f.body else { return internal(format!("{} has no body", f.name)) };
        if self.depth >= self.limits.max_call_depth {
            return Err(Abort::Limit(ResourceLimit::CallDepth(self.limits.max_call_depth)));
        }
        self.depth += 1;
        let nparams = slots.len();
        let mut entry = Vec::new();
        if self.check {
            entry.reserve(nparams);
            for (prm, slot) in f.params.iter().zip(&mut slots) {
                if prm.mode == ParamMode::RefMut && matches!(slot.value(), Some(Value::Array(_) | Value::Struct(..))) {
                    let needed = self.mut_entry_needed.entry(fid).or_insert_with(|| {
                        !f.decreases.is_empty() || f.ensures.iter().any(|c| uses_old(&c.prop)) || body_needs_entry(body)
                    });
                    entry.push(if *needed { slot.snapshot() } else { Slot::Uninit });
                } else {
                    entry.push(slot.snapshot());
                }
            }
        }
        slots.resize(f.locals.len(), Slot::Uninit);
        let mut fr = Frame { fid, f, slots, entry, entry_measure: None };
        let flow = self.block(&mut fr, body)?;
        self.depth -= 1;
        match flow {
            Flow::Return(v) => {
                fr.slots.truncate(nparams);
                Ok((v, fr.slots))
            }
            Flow::Normal => internal(format!("{} completed without Return", f.name)),
        }
    }

    fn block(&mut self, fr: &mut Frame<'p>, b: &'p [Stmt]) -> X<Flow> {
        for s in b {
            self.tick()?;
            if let Flow::Return(v) = self.stmt(fr, s)? {
                return Ok(Flow::Return(v));
            }
        }
        Ok(Flow::Normal)
    }

    fn fault(fr: &Frame, s: &Stmt, class: FaultClass) -> Abort {
        Abort::Fault(Fault { item: fr.f.name.clone(), site: s.site, class, ordinal: 1, span: s.span })
    }

    fn slot_value<'a>(fr: &'a Frame, l: LocalId) -> X<&'a Value> {
        match fr.slots.get(l.index()).and_then(Slot::value) {
            Some(v) => Ok(v),
            _ => internal(format!("{}: local #{} has no executable value", fr.f.name, l.0)),
        }
    }

    fn operand(&mut self, fr: &mut Frame, o: &Operand) -> X<Value> {
        match o {
            Operand::Copy(l) => Self::slot_value(fr, *l).cloned(),
            Operand::Move(l) => {
                match fr.slots.get_mut(l.index()).and_then(Slot::take_value) {
                    Some(v) => Ok(v),
                    None => internal(format!("{}: local #{} has no executable value", fr.f.name, l.0)),
                }
            }
            Operand::Const(c) => match c {
                ConstVal::Unit => Ok(Value::Unit),
                ConstVal::Bool(b) => Ok(Value::Bool(*b)),
                ConstVal::Int { .. } => match c.as_int() {
                    Some((v, t)) => Ok(Value::Int(v, t)),
                    None => internal("bad integer constant"),
                },
                ConstVal::Bytes(_) => internal("a byte string as an ordinary operand"),
            },
        }
    }

    /// Transfer between whole slots without materializing a private aggregate until a write.
    fn operand_slot(&mut self, fr: &mut Frame, o: &Operand) -> X<Slot> {
        let (Operand::Copy(l) | Operand::Move(l)) = o else {
            return self.operand(fr, o).map(Slot::Val);
        };
        let Some(slot) = fr.slots.get_mut(l.index()).filter(|slot| slot.value().is_some()) else {
            return internal(format!("{}: local #{} has no executable value", fr.f.name, l.0));
        };
        Ok(if matches!(o, Operand::Move(_)) {
            std::mem::replace(slot, Slot::Uninit)
        } else {
            slot.snapshot()
        })
    }

    fn operand_ty(fr: &Frame, o: &Operand) -> Ty {
        match o {
            Operand::Copy(l) | Operand::Move(l) => fr.f.locals[l.index()].ty.clone(),
            Operand::Const(ConstVal::Int { ty, .. }) => Ty::Int(*ty),
            Operand::Const(ConstVal::Bool(_)) => Ty::Bool,
            Operand::Const(_) => Ty::Unit,
        }
    }

    fn int_of(v: &Value) -> X<(i128, IntTy)> {
        match v {
            Value::Int(x, t) => Ok((*x, *t)),
            _ => internal("an integer operand is not an integer"),
        }
    }

    fn index_value(fr: &Frame, l: LocalId) -> X<usize> {
        match Self::slot_value(fr, l)? {
            Value::Int(i, _) => usize::try_from(*i).or_else(|_| internal("negative checked index")),
            _ => internal("a checked index is not an integer"),
        }
    }

    fn borrow_place<'a>(fr: &'a Frame, pl: &Place) -> X<&'a Value> {
        let mut v = Self::slot_value(fr, pl.local)?;
        for pr in &pl.proj {
            v = match (pr, v) {
                (Proj::Field(i), Value::Struct(_, fs)) => match fs.get(*i as usize) {
                    Some(x) => x,
                    None => return internal("no such field"),
                },
                (Proj::Index(l), Value::Array(xs)) => {
                    let i = Self::index_value(fr, *l)?;
                    match xs.get(i) {
                        Some(x) => x,
                        None => return internal("a checked index is out of range"),
                    }
                }
                _ => return internal("a projection does not fit the value"),
            };
        }
        Ok(v)
    }

    fn read_place(fr: &Frame, pl: &Place) -> X<Value> {
        Self::borrow_place(fr, pl).cloned()
    }

    fn write_place(fr: &mut Frame, pl: &Place, new: Value) -> X<()> {
        let mut idx = Vec::with_capacity(pl.proj.len());
        for pr in &pl.proj {
            idx.push(match pr {
                Proj::Index(l) => Some(Self::index_value(fr, *l)?),
                Proj::Field(_) => None,
                Proj::Deref | Proj::Variant(_) | Proj::Range(..) => {
                    return internal(format!("projection {pr:?}: not supported in 0.1"))
                }
            });
        }
        let Some(slot) = fr.slots.get_mut(pl.local.index()) else { return internal("no such local") };
        if pl.proj.is_empty() {
            *slot = Slot::Val(new);
            return Ok(());
        }
        let Some(root) = slot.value_mut() else { return internal("store into an uninitialized root") };
        let mut v: &mut Value = root;
        for (pr, ix) in pl.proj.iter().zip(idx) {
            v = match (pr, v, ix) {
                (Proj::Field(i), Value::Struct(_, fs), _) => match fs.get_mut(*i as usize) {
                    Some(x) => x,
                    None => return internal("no such field"),
                },
                (Proj::Index(_), Value::Array(xs), Some(i)) => match xs.get_mut(i) {
                    Some(x) => x,
                    None => return internal("a checked index is out of range"),
                },
                _ => return internal("a projection does not fit the value"),
            };
        }
        *v = new;
        Ok(())
    }

    fn array_len(fr: &Frame, pl: &Place) -> X<usize> {
        match Self::borrow_place(fr, pl)? {
            Value::Array(xs) => Ok(xs.len()),
            _ => internal("length of a non-array"),
        }
    }

    fn rvalue(&mut self, fr: &mut Frame<'p>, s: &Stmt, dst: LocalId, rv: &Rvalue) -> X<Slot> {
        match rv {
            Rvalue::Use(o) => return self.operand_slot(fr, o),
            Rvalue::Coerce(o) => {
                let from = Self::operand_ty(fr, o);
                let v = self.operand(fr, o)?;
                if self.check {
                    let to = fr.f.locals[dst.index()].ty.clone();
                    let sv = v.to_spec();
                    for (k, id) in missing_refinements(self.p, &from, &to).into_iter().enumerate() {
                        let r = self.ev().refinement_holds(id, &sv);
                        let cid = CheckId { item: fr.f.name.clone(), loc: CheckLoc::Site(s.site), class: CheckClass::Refinement, ordinal: k as u32 + 1 };
                        self.rec.check(cid, s.span, r, true);
                    }
                }
                Ok(v)
            }
            Rvalue::Unary { op, arg } => {
                let v = self.operand(fr, arg)?;
                match op {
                    UnOp::Not => match v {
                        Value::Bool(b) => Ok(Value::Bool(!b)),
                        _ => internal("`!` of a non-bool"),
                    },
                    UnOp::Neg => {
                        let (a, t) = Self::int_of(&v)?;
                        neg(t, a).map(|r| Value::Int(r, t)).map_err(|c| Self::fault(fr, s, c))
                    }
                    UnOp::BitNot => {
                        let (a, t) = Self::int_of(&v)?;
                        Ok(Value::Int(bitnot(t, a), t))
                    }
                }
            }
            Rvalue::Binary { op: op @ (BinOp::Eq | BinOp::Ne), lhs, rhs } => {
                let equal = match (lhs, rhs) {
                    (Operand::Copy(left), Operand::Copy(right)) => {
                        // Equality observes both values without consuming or modifying either slot.
                        let a = Self::slot_value(fr, *left)?;
                        let b = Self::slot_value(fr, *right)?;
                        std::ptr::eq(a, b) || a == b
                    }
                    _ => self.operand(fr, lhs)? == self.operand(fr, rhs)?,
                };
                Ok(Value::Bool(if *op == BinOp::Eq { equal } else { !equal }))
            }
            Rvalue::Binary { op, lhs, rhs } => {
                let a = self.operand(fr, lhs)?;
                let b = self.operand(fr, rhs)?;
                match op {
                    BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                        let ((x, _), (y, _)) = (Self::int_of(&a)?, Self::int_of(&b)?);
                        Ok(Value::Bool(compare(*op, x, y)))
                    }
                    _ => {
                        let ((x, t), (y, _)) = (Self::int_of(&a)?, Self::int_of(&b)?);
                        arith(*op, t, x, y).map(|r| Value::Int(r, t)).map_err(|c| Self::fault(fr, s, c))
                    }
                }
            }
            Rvalue::Cast { arg, to, wrapping } => {
                let (a, _) = Self::int_of(&self.operand(fr, arg)?)?;
                cast(a, *to, *wrapping).map(|r| Value::Int(r, *to)).map_err(|c| Self::fault(fr, s, c))
            }
            Rvalue::Load(pl) => Self::read_place(fr, pl),
            Rvalue::Len(pl) => Ok(Value::Int(Self::array_len(fr, pl)? as i128, IntTy::Usize)),
            Rvalue::Struct { ty, fields } => {
                let mut vs = Vec::with_capacity(fields.len());
                for o in fields {
                    vs.push(self.operand(fr, o)?);
                }
                Ok(Value::Struct(*ty, vs))
            }
            Rvalue::Array(xs) => {
                let mut vs = Vec::with_capacity(xs.len());
                for o in xs {
                    vs.push(self.operand(fr, o)?);
                }
                Ok(Value::Array(vs))
            }
            Rvalue::Repeat { elem, len } => {
                let v = self.operand(fr, elem)?;
                Ok(Value::Array(vec![v; *len as usize]))
            }
            Rvalue::Some(o) => Ok(Value::Option(Some(Box::new(self.operand(fr, o)?)))),
            Rvalue::None => Ok(Value::Option(None)),
            Rvalue::Variant { ty, index, fields } if fields.is_empty() => Ok(Value::Enum(*ty, *index)),
            Rvalue::Variant { .. } | Rvalue::Tag(_) | Rvalue::Unbox(_) => internal(format!("{rv:?}: not supported in 0.1")),
        }.map(Slot::Val)
    }

    fn stmt(&mut self, fr: &mut Frame<'p>, s: &'p Stmt) -> X<Flow> {
        if let Some(coverage) = self.coverage {
            coverage.record(s);
        }
        match &s.kind {
            StmtKind::Let { dst, rv } => {
                fr.slots[dst.index()] = self.rvalue(fr, s, *dst, rv)?;
                Ok(Flow::Normal)
            }
            StmtKind::BoundsCheck { dst, index, place } => {
                let (i, _) = Self::int_of(&self.operand(fr, index)?)?;
                let len = Self::array_len(fr, place)?;
                if i < 0 || i >= len as i128 {
                    return Err(Self::fault(fr, s, FaultClass::Bounds));
                }
                fr.slots[dst.index()] = Slot::Val(Value::Int(i, IntTy::Usize));
                Ok(Flow::Normal)
            }
            StmtKind::Assign { place, src } => {
                if place.proj.is_empty() {
                    let value = self.operand_slot(fr, src)?;
                    let Some(dst) = fr.slots.get_mut(place.local.index()) else { return internal("no such local") };
                    *dst = value;
                } else {
                    let v = self.operand(fr, src)?;
                    Self::write_place(fr, place, v)?;
                }
                Ok(Flow::Normal)
            }
            StmtKind::Call { dst, callee, args, ghost_args } => {
                self.call(fr, s, *dst, callee, args, ghost_args)?;
                Ok(Flow::Normal)
            }
            StmtKind::If { cond, then_block, else_block } => match self.operand(fr, cond)? {
                Value::Bool(true) => self.block(fr, then_block),
                Value::Bool(false) => self.block(fr, else_block),
                _ => internal("a condition is not a bool"),
            },
            StmtKind::Switch { scrutinee, arms } => {
                let v = self.operand(fr, scrutinee)?;
                for arm in arms {
                    if let Some(bind) = switch_matches(&arm.pattern, &v) {
                        if let Some((l, payload)) = bind {
                            fr.slots[l.index()] = Slot::Val(payload);
                        }
                        return self.block(fr, &arm.body);
                    }
                }
                internal("no switch arm matches")
            }
            StmtKind::While { head, cond, invariants, decreases, body, .. } => {
                self.run_loop(fr, s, head, cond, invariants, decreases, body)
            }
            StmtKind::Return { value } => {
                let v = match value {
                    Some(o) => self.operand(fr, o)?,
                    None => Value::Unit,
                };
                if self.check {
                    self.check_return(fr, s, &v);
                }
                Ok(Flow::Return(v))
            }
            StmtKind::Unreachable => Err(Self::fault(fr, s, FaultClass::Unreachable)),
            StmtKind::Ghost(k) => {
                if self.check {
                    let mut bounds = Vec::new();
                    self.ghost(fr, s.site, s.span, k, &mut bounds)?;
                }
                Ok(Flow::Normal)
            }
            StmtKind::Break { .. }
            | StmtKind::Continue { .. }
            | StmtKind::VariantCheck { .. }
            | StmtKind::RangeCheck { .. }
            | StmtKind::Drop { .. }
            | StmtKind::Spawn { .. }
            | StmtKind::WithLock { .. } => internal(format!("`{}`: not supported in 0.1", s.kind.kind_name())),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn run_loop(
        &mut self,
        fr: &mut Frame<'p>,
        s: &'p Stmt,
        head: &'p [Stmt],
        cond: &Operand,
        invariants: &[Clause],
        decreases: &[Spec],
        body: &'p [Stmt],
    ) -> X<Flow> {
        let item = fr.f.name.clone();
        let site = CheckLoc::Site(s.site);
        let mut first = true;
        let mut previous: Option<Result<Vec<BigInt>, Stop>> = None;
        loop {
            // The pre-head state: invariants, then the measure (ch. 04 §2.6).
            if self.check {
                let class = if first { CheckClass::InvariantEntry } else { CheckClass::InvariantPreserved };
                let env = Env::new(&fr.slots, Some(&fr.entry));
                for (k, c) in invariants.iter().enumerate() {
                    let r = self.ev().truth(&env, &c.prop);
                    let id = CheckId { item: item.clone(), loc: site.clone(), class, ordinal: k as u32 + 1 };
                    self.rec.check(id, c.span, r, true);
                }
                let now = self.measure(&env, decreases);
                if !first {
                    let r = match (&previous, &now) {
                        (Some(Ok(old)), Ok(new)) => Ok(descends(old, new)),
                        (Some(Err(e)), _) | (_, Err(e)) => Err(e.clone()),
                        (None, _) => Err(Stop::Unknown("no previous measure".into())),
                    };
                    let id = CheckId { item: item.clone(), loc: site.clone(), class: CheckClass::Termination, ordinal: 1 };
                    self.rec.check(id, s.span, r, true);
                }
                previous = Some(now);
            }
            first = false;
            self.tick()?;
            if let Flow::Return(v) = self.block(fr, head)? {
                return Ok(Flow::Return(v));
            }
            match self.operand(fr, cond)? {
                Value::Bool(false) => return Ok(Flow::Normal),
                Value::Bool(true) => {}
                _ => return internal("a loop condition is not a bool"),
            }
            if let Flow::Return(v) = self.block(fr, body)? {
                return Ok(Flow::Return(v));
            }
        }
    }

    fn measure(&self, env: &Env, ms: &[Spec]) -> Result<Vec<BigInt>, Stop> {
        let mut ev = self.ev();
        let mut out = Vec::with_capacity(ms.len());
        for m in ms {
            match ev.eval(env, m)? {
                SpecValue::Int(v) => out.push(v),
                other => return Err(Stop::Unknown(format!("internal: a measure evaluated to {other:?}"))),
            }
        }
        Ok(out)
    }

    /// The checks at a `Return` (ch. 04 §2.5): every `ensures` clause, then the result and
    /// `&mut` referents of aggregate types containing a refinement.
    fn check_return(&mut self, fr: &mut Frame<'p>, s: &Stmt, v: &Value) {
        let f = fr.f;
        let converted = std::cell::OnceCell::new();
        let result = ResultValue::Executable(v, &converted);
        let mut r = if f.ensures.is_empty() {
            0
        } else {
            self.check_postconditions(fr, s, result)
        };
        let mut wf_checks: Vec<(SpecValue, Ty)> = Vec::new();
        if is_aggregate(self.p, &f.ret) && has_refinement(self.p, &f.ret) {
            wf_checks.push((result.specification().clone(), f.ret.clone()));
        }
        for (k, prm) in f.params.iter().enumerate() {
            let ty = &f.locals[k].ty;
            if prm.mode == ParamMode::RefMut && is_aggregate(self.p, ty) && has_refinement(self.p, ty) {
                if let Some(x) = fr.slots[k].value() {
                    wf_checks.push((x.to_spec(), ty.clone()));
                }
            }
        }
        for (x, ty) in wf_checks {
            r += 1;
            let res = self.ev().wf(&x, &ty);
            let id = CheckId { item: f.name.clone(), loc: CheckLoc::Site(s.site), class: CheckClass::Refinement, ordinal: r };
            self.rec.check(id, s.span, res, true);
        }
    }

    fn check_postconditions(&mut self, fr: &mut Frame<'p>, s: &Stmt, result: ResultValue<'_>) -> u32 {
        let f = fr.f;
        let n = f.params.len();
        let mut view = vec![Slot::Uninit; n];
        for (k, prm) in f.params.iter().enumerate() {
            view[k] = if prm.mode == ParamMode::RefMut { fr.slots[k].snapshot() } else { fr.entry[k].clone() };
        }
        let env = Env::new(&view, Some(&fr.entry)).with_result(result);
        // Each `ensures` clause; an expanded refinement clause identical to one already raised
        // at this `Return` is raised once (ch. 04 §2.5).
        let (mut post, mut r) = (0u32, 0u32);
        let mut raised: Vec<&Spec> = Vec::new();
        for c in &f.ensures {
            let (class, ordinal) = if c.origin == ClauseOrigin::Refinement {
                if raised.iter().any(|x| same_modulo_spans(x, &c.prop)) {
                    continue;
                }
                raised.push(&c.prop);
                r += 1;
                (CheckClass::Refinement, r)
            } else {
                post += 1;
                (CheckClass::Postcondition, post)
            };
            let res = self.ev().truth(&env, &c.prop);
            let id = CheckId { item: f.name.clone(), loc: CheckLoc::Site(s.site), class, ordinal };
            self.rec.check(id, c.span, res, true);
        }
        r
    }

    fn call(&mut self, fr: &mut Frame<'p>, s: &Stmt, dst: Option<LocalId>, callee: &Callee, args: &[Arg], ghost_args: &[Spec]) -> X<()> {
        let p = self.p;
        let Callee::Fn(fid) = callee;
        let Some(target) = p.fns.get(fid.index()) else { return internal("no such callee") };
        if let Some(i) = target.intrinsic {
            return self.intrinsic(fr, dst, i, args);
        }
        // Ghost arguments are specification expressions evaluated at the call.
        let mut ghost_vals: Vec<Slot> = Vec::with_capacity(ghost_args.len());
        for g in ghost_args {
            ghost_vals.push(if self.check {
                let env = Env::new(&fr.slots, Some(&fr.entry));
                match self.ev().eval(&env, g) {
                    Ok(v) => Slot::Ghost(v),
                    Err(Stop::Unknown(r)) => Slot::GhostUnknown(r),
                    Err(Stop::Domain { span, reason, .. }) => {
                        self.rec.domain(&fr.f.name, CheckLoc::Site(s.site), span, reason.clone());
                        Slot::GhostUnknown(format!("ill-defined ghost argument: {reason}"))
                    }
                }
            } else {
                Slot::GhostUnknown("contracts are not checked".into())
            });
        }
        // Evaluate value arguments and acquire loans in source order.
        let mut params: Vec<Slot> = Vec::with_capacity(target.params.len());
        let mut writeback: Vec<(usize, &Place)> = Vec::new();
        let initial_workspace = self.workspace_bytes;
        let (mut a, mut g) = (args.iter(), ghost_vals.into_iter());
        for (k, prm) in target.params.iter().enumerate() {
            let slot = match prm.mode {
                ParamMode::Ghost => g.next().unwrap_or(Slot::GhostUnknown("missing ghost argument".into())),
                _ => match a.next() {
                    Some(Arg::Scratch(n)) => {
                        self.workspace_bytes += u64::from(*n);
                        if self.workspace_bytes > self.limits.max_workspace_bytes {
                            return Err(Abort::Limit(ResourceLimit::Workspace(self.limits.max_workspace_bytes)));
                        }
                        Slot::Val(Value::Array(vec![Value::Int(0, IntTy::U8); *n as usize]))
                    }
                    Some(Arg::Value(o)) => self.operand_slot(fr, o)?,
                    Some(Arg::Const(n)) => return internal(format!("a loan of constant {n}: not supported in 0.1")),
                    Some(Arg::Shared(pl)) if pl.proj.is_empty() => {
                        match fr.slots.get_mut(pl.local.index()).and_then(Slot::shared_loan) {
                            Some(slot) => slot,
                            None => return internal(format!("{}: local #{} has no executable value", fr.f.name, pl.local.0)),
                        }
                    }
                    Some(Arg::Shared(pl)) => Slot::Val(Self::read_place(fr, pl)?),
                    Some(Arg::Mut(pl)) => {
                        writeback.push((k, pl));
                        if pl.proj.is_empty() {
                            // Validation makes this root exclusive for the duration of the call.
                            Self::slot_value(fr, pl.local)?;
                            std::mem::replace(&mut fr.slots[pl.local.index()], Slot::Uninit)
                        } else {
                            Slot::Val(Self::read_place(fr, pl)?)
                        }
                    }
                    None => return internal("missing argument"),
                },
            };
            params.push(slot);
        }
        if self.check {
            let env = Env::new(&params, Some(&params));
            let base = ghost_args.iter().map(|g| coerce_obligations(p, g)).sum();
            self.check_clauses(&env, &target.requires, &fr.f.name, CheckLoc::Site(s.site), CheckClass::Precondition, base, &[]);
            if *fid == fr.fid {
                let r = self.recursive_descent(fr, target, &params);
                let id = CheckId { item: fr.f.name.clone(), loc: CheckLoc::Site(s.site), class: CheckClass::Termination, ordinal: 1 };
                self.rec.check(id, s.span, r, true);
            }
        }
        let result = self.call_function(*fid, params);
        self.workspace_bytes = initial_workspace;
        let (v, mut finals) = result?;
        for (k, pl) in writeback {
            let Some(value) = finals.get(k).and_then(Slot::value) else {
                return internal("a &mut referent has no value at return");
            };
            if pl.proj.is_empty() {
                fr.slots[pl.local.index()] = std::mem::replace(&mut finals[k], Slot::Uninit);
            } else {
                Self::write_place(fr, pl, value.clone())?;
            }
        }
        if let Some(d) = dst {
            fr.slots[d.index()] = Slot::Val(v);
        }
        Ok(())
    }

    fn recursive_descent(&mut self, fr: &mut Frame<'p>, f: &Func, params: &[Slot]) -> Result<bool, Stop> {
        if fr.entry_measure.is_none() {
            let env = Env::new(&fr.entry, Some(&fr.entry));
            fr.entry_measure = Some(self.measure(&env, &f.decreases));
        }
        let env = Env::new(params, Some(params));
        let new = self.measure(&env, &f.decreases)?;
        match fr.entry_measure.as_ref() {
            Some(Ok(old)) => Ok(descends(old, &new)),
            Some(Err(e)) => Err(e.clone()),
            None => Err(Stop::Unknown("no entry measure".into())),
        }
    }

    fn intrinsic(&mut self, fr: &mut Frame, dst: Option<LocalId>, i: Intrinsic, args: &[Arg]) -> X<()> {
        let bytes: Vec<u8> = match i {
            Intrinsic::Host(HostOp::Wipe) => {
                let [Arg::Mut(place)] = args else { return internal("invalid byte wipe argument") };
                let Value::Array(mut bytes) = Self::read_place(fr, place)? else { return internal("expected byte buffer") };
                bytes.fill(Value::Int(0, IntTy::U8));
                Self::write_place(fr, place, Value::Array(bytes))?;
                if let Some(d) = dst {
                    fr.slots[d.index()] = Slot::Val(Value::Int(0, IntTy::I64));
                }
                return Ok(());
            }
            Intrinsic::Host(op) => return Err(Abort::Io(std::io::Error::other(format!("{} requires checked native execution", op.name())))),
            Intrinsic::PrintBytes | Intrinsic::EprintBytes | Intrinsic::Heap(_) | Intrinsic::Sync(_) => {
                return internal(format!("intrinsic {i:?}: not supported in 0.1"))
            }
            Intrinsic::ReadByte => {
                let byte = self.read_byte()?;
                if let Some(d) = dst {
                    fr.slots[d.index()] = Slot::Val(byte);
                }
                return Ok(());
            }
            Intrinsic::Println => {
                self.emit(b"\n")?;
                if let Some(sink) = &mut self.stream {
                    sink.flush().map_err(Abort::Io)?;
                }
                return Ok(());
            }
            Intrinsic::PrintStr => match args {
                [Arg::Value(Operand::Const(ConstVal::Bytes(b)))] => b.clone(),
                _ => return internal("print_str without a byte string"),
            },
            Intrinsic::PrintInt | Intrinsic::PrintUint | Intrinsic::PrintBool => {
                let v = match args {
                    [Arg::Value(o)] => self.operand(fr, o)?,
                    _ => return internal("a print intrinsic without its argument"),
                };
                match v {
                    Value::Int(x, _) => x.to_string().into_bytes(),
                    Value::Bool(b) => (if b { "true" } else { "false" }).as_bytes().to_vec(),
                    _ => return internal("a print intrinsic with a bad argument"),
                }
            }
        };
        self.emit(&bytes)
    }

    // ---------------------------------------------------------------------------------------
    // Ghost statements: checked, never affecting execution.

    fn ghost(&mut self, fr: &mut Frame<'p>, site: Site, span: Span, k: &'p GhostKind, bounds: &mut Vec<(BoundId, SpecValue)>) -> X<()> {
        let item = fr.f.name.clone();
        let loc = CheckLoc::Site(site);
        let assert_id = CheckId { item: item.clone(), loc: loc.clone(), class: CheckClass::Assert, ordinal: 1 };
        match k {
            GhostKind::Assert { prop, .. } => {
                let env = Env::new(&fr.slots, Some(&fr.entry));
                let r = self.ev().with_bounds(bounds.clone()).truth(&env, prop);
                self.rec.check(assert_id, span, r, true);
            }
            GhostKind::AssertBy { prop, steps } => {
                self.ghost_steps(fr, steps, bounds)?;
                let env = Env::new(&fr.slots, Some(&fr.entry));
                let r = self.ev().with_bounds(bounds.clone()).truth(&env, prop);
                self.rec.check(assert_id, span, r, true);
            }
            GhostKind::AssertForall { binders, guard, prop, steps } => {
                let mut budget = self.limits.max_spec_steps;
                let r = self.assert_forall(fr, binders, guard.as_ref(), prop, steps, bounds, &mut budget)?;
                self.rec.check(assert_id, span, r, true);
            }
            GhostKind::Assume { .. } => {
                // An assumption is a ledger entry, not a check.
            }
            GhostKind::Let { dst, value } => {
                let env = Env::new(&fr.slots, Some(&fr.entry));
                let slot = match self.ev().with_bounds(bounds.clone()).eval(&env, value) {
                    Ok(v) => Slot::Ghost(v),
                    Err(Stop::Unknown(r)) => Slot::GhostUnknown(r),
                    Err(Stop::Domain { span: at, reason, .. }) => {
                        self.rec.domain(&item, loc.clone(), at, reason.clone());
                        Slot::GhostUnknown(format!("ill-defined: {reason}"))
                    }
                };
                fr.slots[dst.index()] = slot;
            }
            GhostKind::LemmaCall { lemma, args } => {
                let Some(l) = self.p.lemmas.get(lemma.index()) else { return internal("no such lemma") };
                let env = Env::new(&fr.slots, Some(&fr.entry));
                let mut slots = vec![Slot::Uninit; l.locals.len()];
                for (prm, a) in l.params.iter().zip(args) {
                    slots[prm.index()] = match self.ev().with_bounds(bounds.clone()).eval(&env, a) {
                        Ok(v) => Slot::Ghost(v),
                        Err(Stop::Unknown(r)) => Slot::GhostUnknown(r),
                        Err(Stop::Domain { span: at, reason, .. }) => {
                            self.rec.domain(&item, loc.clone(), at, reason.clone());
                            Slot::GhostUnknown(format!("ill-defined lemma argument: {reason}"))
                        }
                    };
                }
                let lenv = Env::new(&slots, None);
                let base = args.iter().map(|a| coerce_obligations(self.p, a)).sum();
                self.check_clauses(&lenv, &l.requires, &item, loc.clone(), CheckClass::Precondition, base, &[]);
                if !l.is_axiom() {
                    // The instance of the lemma's conclusions (its `lemma` obligations).
                    for (k, c) in l.ensures.iter().enumerate() {
                        let r = self.ev().truth(&lenv, &c.prop);
                        let id = CheckId { item: l.name.clone(), loc: CheckLoc::Decl, class: CheckClass::Lemma, ordinal: k as u32 + 1 };
                        self.rec.check(id, c.span, r, true);
                    }
                }
            }
            GhostKind::If { cond, then_steps, else_steps } => {
                let env = Env::new(&fr.slots, Some(&fr.entry));
                match self.ev().with_bounds(bounds.clone()).truth(&env, cond) {
                    Ok(true) => self.ghost_steps(fr, then_steps, bounds)?,
                    Ok(false) => self.ghost_steps(fr, else_steps, bounds)?,
                    Err(Stop::Unknown(_)) => self.rec.stats.unexplored_ghost_branches += 1,
                    Err(Stop::Domain { span: at, reason, .. }) => self.rec.domain(&item, loc.clone(), at, reason),
                }
            }
            GhostKind::Match { scrutinee, arms } => {
                let env = Env::new(&fr.slots, Some(&fr.entry));
                match self.ev().with_bounds(bounds.clone()).eval(&env, scrutinee) {
                    Ok(v) => {
                        for arm in arms {
                            if let Some(bind) = spec_pattern_payload(&arm.pattern, &v) {
                                let pushed = bind.is_some();
                                if let Some(b) = bind {
                                    bounds.push(b);
                                }
                                self.ghost_steps(fr, &arm.steps, bounds)?;
                                if pushed {
                                    bounds.pop();
                                }
                                break;
                            }
                        }
                    }
                    Err(Stop::Unknown(_)) => self.rec.stats.unexplored_ghost_branches += 1,
                    Err(Stop::Domain { span: at, reason, .. }) => self.rec.domain(&item, loc.clone(), at, reason),
                }
            }
        }
        Ok(())
    }

    fn ghost_steps(&mut self, fr: &mut Frame<'p>, steps: &'p [GhostStmt], bounds: &mut Vec<(BoundId, SpecValue)>) -> X<()> {
        for g in steps {
            self.ghost(fr, g.site, g.span, &g.kind, bounds)?;
        }
        Ok(())
    }

    /// `assert forall |x̄| G ==> P by { steps }` with every binder ranged: for each instance
    /// in the ranges where `G` holds, execute the steps and evaluate `P`. A typed (unranged)
    /// binder makes the assertion unknown.
    #[allow(clippy::too_many_arguments)]
    fn assert_forall(
        &mut self,
        fr: &mut Frame<'p>,
        binders: &'p [Binder],
        guard: Option<&'p Spec>,
        prop: &'p Spec,
        steps: &'p [GhostStmt],
        bounds: &mut Vec<(BoundId, SpecValue)>,
        budget: &mut u64,
    ) -> X<Result<bool, Stop>> {
        if let Some(b) = binders.iter().find(|b| b.range.is_none()) {
            return Ok(Err(Stop::Unknown(format!("unbounded `assert forall` over `{}`", b.name))));
        }
        let Some((b, rest)) = binders.split_first() else {
            let env = Env::new(&fr.slots, Some(&fr.entry));
            if let Some(g) = guard {
                match self.ev().with_bounds(bounds.clone()).truth(&env, g) {
                    Ok(true) => {}
                    Ok(false) => return Ok(Ok(true)),
                    Err(e) => return Ok(Err(e)),
                }
            }
            self.ghost_steps(fr, steps, bounds)?;
            let env = Env::new(&fr.slots, Some(&fr.entry));
            return Ok(self.ev().with_bounds(bounds.clone()).truth(&env, prop));
        };
        let range = b.range.as_deref();
        let Some((lo_e, hi_e)) = range else { return Ok(Err(Stop::Unknown("unbounded".into()))) };
        let env = Env::new(&fr.slots, Some(&fr.entry));
        let mut ev = self.ev().with_bounds(bounds.clone());
        let lo = match ev.eval(&env, lo_e) {
            Ok(SpecValue::Int(v)) => v,
            Ok(_) => return Ok(Err(Stop::Unknown("internal: non-integer endpoint".into()))),
            Err(e) => return Ok(Err(e)),
        };
        let hi = match ev.eval(&env, hi_e) {
            Ok(SpecValue::Int(v)) => v,
            Ok(_) => return Ok(Err(Stop::Unknown("internal: non-integer endpoint".into()))),
            Err(e) => return Ok(Err(e)),
        };
        let mut unknown: Option<Stop> = None;
        let mut i = lo;
        while i < hi {
            if *budget == 0 {
                return Ok(Err(Stop::Unknown("enumeration limit of `assert forall` reached".into())));
            }
            *budget -= 1;
            bounds.push((b.id, SpecValue::Int(i.clone())));
            let r = self.assert_forall(fr, rest, guard, prop, steps, bounds, budget);
            bounds.pop();
            match r? {
                Ok(true) => {}
                Ok(false) => return Ok(Ok(false)),
                Err(Stop::Unknown(r)) => {
                    unknown.get_or_insert(Stop::Unknown(r));
                }
                Err(d) => return Ok(Err(d)),
            }
            i += 1;
        }
        Ok(match unknown {
            Some(u) => Err(u),
            None => Ok(true),
        })
    }

    // ---------------------------------------------------------------------------------------
    // Examples (ch. 02 §10.2, ch. 05 §8).

    pub(crate) fn run_example(self, index: usize) -> Result<ExampleReport, Error> {
        let p = self.p;
        let limits = self.limits;
        let ex = &p.examples[index];
        let f = p.fns.get(ex.callee.index()).ok_or(Error::NoSuchFunction(ex.callee))?;
        let mut rec = Recorder { max: limits.max_records, ..Recorder::default() };
        let id = |n: u32| CheckId { item: ex.name.clone(), loc: CheckLoc::Decl, class: CheckClass::Example, ordinal: n };
        let closed = Env::new(&[], None);

        // The stated values.
        let mut stated: Vec<Result<(SpecValue, Option<SpecValue>), Stop>> = Vec::new();
        for a in &ex.args {
            let mut ev = Evaluator::new(p, limits);
            let before = ev.eval(&closed, &a.before);
            let after = a.after.as_ref().map(|x| ev.eval(&closed, x));
            stated.push(match (before, after) {
                (Ok(b), None) => Ok((b, None)),
                (Ok(b), Some(Ok(a))) => Ok((b, Some(a))),
                (Err(e), _) | (_, Some(Err(e))) => Err(e),
            });
        }
        let outcome = ex.outcome.as_ref().map(|o| Evaluator::new(p, limits).eval(&closed, o));
        let first_err = stated
            .iter()
            .find_map(|s| s.as_ref().err().cloned())
            .or_else(|| outcome.as_ref().and_then(|o| o.as_ref().err().cloned()));

        let mut checks = Vec::new();
        if let Some(e) = first_err {
            // Not even the stated values could be evaluated: every obligation is unknown or
            // ill-defined.
            let total = 2 + f.requires.len() as u32;
            for n in 1..=total {
                let v = rec.check(id(n), ex.span, Err(e.clone()), true);
                checks.push(CheckRecord { id: id(n), span: ex.span, verdict: v });
            }
            return Ok(ExampleReport { inputs: Vec::new(), index, name: ex.name.clone(), checks, run: None, stated_outcome_matches: None, domain_violations: rec.domain });
        }
        let stated: Vec<(SpecValue, Option<SpecValue>)> = stated.into_iter().map(|s| s.unwrap_or((SpecValue::Unit, None))).collect();
        let outcome = outcome.map(|o| o.unwrap_or(SpecValue::Unit));

        // (1) Well-formedness of the entry tuple and the stated outcome, with the shape of
        // every `&mut` array or slice preserved.
        let wf = {
            let mut ev = Evaluator::new(p, limits);
            let mut all: Result<bool, Stop> = Ok(true);
            let mut add = |r: Result<bool, Stop>| {
                all = match (&all, r) {
                    (Ok(false), _) | (_, Ok(false)) => Ok(false),
                    (Err(Stop::Domain { .. }), _) => all.clone(),
                    (_, Err(d @ Stop::Domain { .. })) => Err(d),
                    (Err(u), _) => Err(u.clone()),
                    (Ok(true), r) => r,
                };
            };
            for ((before, after), prm) in stated.iter().zip(&f.params) {
                let ty = &f.locals[prm.local.index()].ty;
                add(ev.wf(before, ty));
                if let Some(after) = after {
                    add(ev.wf(after, ty));
                    if let (SpecValue::Seq(x), SpecValue::Seq(y)) = (before, after) {
                        add(Ok(x.len() == y.len()));
                    }
                }
            }
            if let Some(o) = &outcome {
                add(ev.wf(o, &f.ret));
            }
            all
        };
        let v = rec.check(id(1), ex.span, wf, true);
        checks.push(CheckRecord { id: id(1), span: ex.span, verdict: v });

        // (2) Each `requires` clause at the entry tuple.
        let entry: Vec<Slot> = stated.iter().map(|(b, _)| Slot::Ghost(b.clone())).collect();
        let env = Env::new(&entry, Some(&entry));
        for (k, c) in f.requires.iter().enumerate() {
            let n = k as u32 + 2;
            let r = Evaluator::new(p, limits).truth(&env, &c.prop);
            let v = rec.check(id(n), c.span, r, true);
            checks.push(CheckRecord { id: id(n), span: c.span, verdict: v });
        }

        // (3) The conjunction of the `ensures` clauses at the entry tuple and stated outcome:
        // true for `==`, false for `!=`.
        let fin: Vec<Slot> = stated
            .iter()
            .map(|(b, a)| Slot::Ghost(a.clone().unwrap_or_else(|| b.clone())))
            .collect();
        let unit = SpecValue::Unit;
        let result = outcome.as_ref().unwrap_or(&unit);
        let env = Env::new(&fin, Some(&entry)).with_result(ResultValue::Specification(result));
        let props: Vec<&Spec> = f.ensures.iter().map(|c| &c.prop).collect();
        let r = Evaluator::new(p, limits).conjunction(&env, &props);
        let n = f.requires.len() as u32 + 2;
        let v = rec.check(id(n), ex.span, r, ex.positive);
        checks.push(CheckRecord { id: id(n), span: ex.span, verdict: v });

        // The actual run, in fresh storage.
        let mut slots = Vec::new();
        let mut executable = true;
        for ((before, _), prm) in stated.iter().zip(&f.params) {
            let ty = &f.locals[prm.local.index()].ty;
            if prm.mode == ParamMode::Ghost {
                slots.push(Slot::Ghost(before.clone()));
            } else {
                match to_exec(p, before, ty) {
                    Some(v) => slots.push(Slot::Val(v)),
                    None => executable = false,
                }
            }
        }
        let (run, stated_outcome_matches) = if executable {
            let run = self.run_function(ex.callee, slots, false)?;
            let matches = if ex.positive {
                match &run.outcome {
                    Outcome::Returned(v) => {
                        let result_ok = outcome.as_ref().is_none_or(|o| v.to_spec() == *o);
                        let refs_ok = stated.iter().zip(&run.referents).all(|((_, after), actual)| match (after, actual) {
                            (Some(a), Some(x)) => x.to_spec() == *a,
                            (None, _) => true,
                            (Some(_), None) => false,
                        });
                        Some(result_ok && refs_ok)
                    }
                    _ => Some(false),
                }
            } else {
                None
            };
            (Some(run), matches)
        } else {
            (None, None)
        };
        let inputs = stated.into_iter().map(|(v, _)| v).collect();
        Ok(ExampleReport { inputs, index, name: ex.name.clone(), checks, run, stated_outcome_matches, domain_violations: rec.domain })
    }
}

#[cfg(test)]
mod place_tests {
    use super::*;
    use makoto_validate::build::{pl_field, pl_index, ret_unit, FnBuilder};

    #[test]
    fn executable_equality_preserves_borrowed_and_consumed_operands() {
        use makoto_validate::build::ProgramBuilder;
        let program = ProgramBuilder::new("equality").finish();
        let f = FnBuilder::new("main", "compare", Ty::Unit).finish(vec![ret_unit()]);
        let mut machine = Machine::new(&program, Limits::default(), true, None);
        let data = |bits: &[bool]| Value::Struct(TypeId(0), vec![Value::Array(bits.iter().copied().map(Value::Bool).collect())]);
        let mut source = Slot::Val(data(&[true, false, true]));
        let snapshot = source.snapshot();
        let mut fr = Frame {
            fid: FnId(0), f: &f, entry: vec![], entry_measure: None,
            slots: vec![source, snapshot, Slot::Val(data(&[true, false, true])),
                        Slot::Val(data(&[false, false, true])), Slot::Val(data(&[true, false, false])), Slot::Uninit],
        };
        fn cmp<'p>(m: &mut Machine<'p>, fr: &mut Frame<'p>, op: BinOp, lhs: Operand, rhs: Operand) -> X<Value> {
            m.rvalue(fr, &ret_unit(), LocalId(0), &Rvalue::Binary { op, lhs, rhs })
                .map(|mut slot| slot.take_value().unwrap())
        }
        let c = |i| Operand::Copy(LocalId(i));
        for (left, right, equal) in [(0, 0, true), (0, 1, true), (0, 2, true), (0, 3, false), (0, 4, false)] {
            for (op, expected) in [(BinOp::Eq, equal), (BinOp::Ne, !equal)] {
                assert!(matches!(cmp(&mut machine, &mut fr, op, c(left), c(right)), Ok(Value::Bool(x)) if x == expected));
            }
        }
        assert!(std::ptr::eq(fr.slots[0].value().unwrap(), fr.slots[1].value().unwrap()));
        // A write after the comparison must still detach from the other shared slot.
        *fr.slots[0].value_mut().unwrap() = data(&[]);
        assert!(matches!(cmp(&mut machine, &mut fr, BinOp::Ne, c(0), c(1)), Ok(Value::Bool(true))));
        assert!(matches!(cmp(&mut machine, &mut fr, BinOp::Eq, c(5), c(8)), Err(Abort::Internal(m)) if m.contains("local #5")));
        assert!(matches!(cmp(&mut machine, &mut fr, BinOp::Eq, c(0), c(5)), Err(Abort::Internal(m)) if m.contains("local #5")));
        let yes = Operand::Const(ConstVal::Bool(true));
        assert!(matches!(cmp(&mut machine, &mut fr, BinOp::Eq, yes.clone(), yes), Ok(Value::Bool(true))));
        let moved = Operand::Move(LocalId(2));
        assert!(matches!(cmp(&mut machine, &mut fr, BinOp::Eq, moved, c(2)), Err(Abort::Internal(m)) if m.contains("local #2")));
        assert_eq!(fr.slots[2], Slot::Uninit);
    }

    #[test]
    fn whole_local_copy_and_move_preserve_aggregate_snapshots() {
        use makoto_validate::build::{assign, copy, let_, mov, pl, use_, ProgramBuilder};
        let program = ProgramBuilder::new("transfer").finish();
        let f = FnBuilder::new("main", "copy", Ty::Unit).finish(vec![ret_unit()]);
        let mut machine = Machine::new(&program, Limits::default(), true, None);
        let (src, dst, moved, index) = (LocalId(0), LocalId(1), LocalId(2), LocalId(3));
        let packet = || Value::Struct(TypeId(0), vec![Value::Array(vec![Value::Bool(true)])]);
        let mut fr = Frame {
            fid: FnId(0), f: &f, entry: vec![], entry_measure: None,
            slots: vec![Slot::Val(packet()), Slot::Uninit, Slot::Uninit, Slot::Val(Value::int(0, IntTy::Usize))],
        };
        let copy_let = let_(dst, use_(copy(src)));
        let move_assign = assign(pl(moved), mov(dst));
        let self_assign = assign(pl(src), copy(src));
        for statement in [&copy_let, &move_assign, &self_assign] {
            assert!(matches!(machine.stmt(&mut fr, statement), Ok(Flow::Normal)));
        }
        assert_eq!(fr.slots[dst.index()], Slot::Uninit);
        assert!(std::ptr::eq(fr.slots[src.index()].value().unwrap(), fr.slots[moved.index()].value().unwrap()));
        let cell = pl_index(pl_field(moved, &[0]), index);
        assert!(Machine::write_place(&mut fr, &cell, Value::Bool(false)).is_ok());
        assert_eq!(fr.slots[src.index()].value(), Some(&packet()));
        assert_eq!(Machine::read_place(&fr, &cell).ok(), Some(Value::Bool(false)));
        for invalid in [Slot::Uninit, Slot::Ghost(SpecValue::Bool(true))] {
            fr.slots[dst.index()] = invalid.clone();
            for op in [copy(dst), mov(dst)] {
                assert!(matches!(machine.operand_slot(&mut fr, &op), Err(Abort::Internal(m)) if m.contains("local #1")));
            }
            assert_eq!(fr.slots[dst.index()], invalid);
        }
    }

    #[test]
    fn projected_write_preserves_earlier_shared_loans() {
        let f = FnBuilder::new("main", "test", Ty::Unit).finish(vec![ret_unit()]);
        let mut root = Slot::Val(Value::Struct(TypeId(0), vec![Value::Array(vec![Value::Bool(true)])]));
        let first = root.shared_loan().unwrap();
        let second = root.shared_loan().unwrap();
        assert!(std::ptr::eq(first.value().unwrap(), second.value().unwrap()));
        let mut fr = Frame {
            fid: FnId(0), f: &f, entry: vec![first.clone()], entry_measure: None,
            slots: vec![root, Slot::Val(Value::int(0, IntTy::Usize))],
        };
        let cell = pl_index(pl_field(LocalId(0), &[0]), LocalId(1));
        assert!(Machine::write_place(&mut fr, &cell, Value::Bool(false)).is_ok());
        assert_eq!(Machine::read_place(&fr, &cell).ok(), Some(Value::Bool(false)));
        assert_eq!(first.value(), Some(&Value::Struct(TypeId(0), vec![Value::Array(vec![Value::Bool(true)])])));
        assert!(std::ptr::eq(first.value().unwrap(), fr.entry[0].value().unwrap()));
    }

    #[test]
    fn malformed_projections_keep_the_same_read_and_length_errors() {
        let f = FnBuilder::new("main", "test", Ty::Unit).finish(vec![ret_unit()]);
        let mut fr = Frame {
            fid: FnId(0), f: &f, entry: vec![], entry_measure: None,
            slots: vec![
                Slot::Val(Value::Struct(TypeId(0), vec![Value::Array(vec![Value::Bool(true)])])),
                Slot::Val(Value::Bool(false)),
            ],
        };
        let field = pl_field(LocalId(0), &[0]);
        let cell = pl_index(field.clone(), LocalId(1));
        let check = |fr: &Frame, p: &Place, expected: &str| {
            assert!(matches!(Machine::read_place(fr, p), Err(Abort::Internal(s)) if s == expected));
            assert!(matches!(Machine::array_len(fr, p), Err(Abort::Internal(s)) if s == expected));
        };
        check(&fr, &pl_field(LocalId(0), &[1]), "no such field");
        check(&fr, &cell, "a checked index is not an integer");
        fr.slots[1] = Slot::Val(Value::Int(-1, IntTy::I32));
        check(&fr, &cell, "negative checked index");
        fr.slots[1] = Slot::Val(Value::Int(1, IntTy::Usize));
        check(&fr, &cell, "a checked index is out of range");
        fr.slots[1] = Slot::Val(Value::Int(0, IntTy::Usize));
        assert!(matches!(Machine::array_len(&fr, &field), Ok(1)));
        assert!(matches!(Machine::read_place(&fr, &cell), Ok(Value::Bool(true))));
        assert!(matches!(Machine::array_len(&fr, &cell), Err(Abort::Internal(s)) if s == "length of a non-array"));
    }
}
