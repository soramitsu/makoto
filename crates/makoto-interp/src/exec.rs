//! Execution of Core statements (ch. 03 §4.2, §6.4) and the dynamic contract checks.
//!
//! Frames live on the heap, one stack of frames per task, and each frame keeps its own
//! stack of continuations (the blocks and loops it is inside). The machine therefore steps a
//! task statement by statement and can leave it at a switch point deep inside its calls,
//! resume another task, and come back later, all on one OS thread (ch. 05 §11.8). The
//! scheduler is in `sched.rs`, the intrinsics of the 0.2 profile in `builtins.rs`.

mod case_values;
mod fold;
pub mod contract_cases;
use crate::sched::{Sched, TaskMeta};
use crate::spec_eval::{coerce_obligations, same_modulo_spans, spec_pattern_binds, Env, Evaluator, Memo, ResultValue, Stop};
use crate::value::{
    arith, arith_wide, bitnot, bitnot_wide, cast, cast_big, compare, compare_big, fits, has_refinement, is_linear,
    missing_refinements, neg, neg_wide, strip, to_exec, FaultClass, Slot, SpecValue, Value,
};
use crate::world::World;
use crate::{
    AllocFailure, CheckClass, CheckId, CheckLoc, CheckRecord, CheckStats, ConformanceViolation, ConstantInconsistency,
    ConstantsReport, DomainViolation, Error, ExampleDifference, ExampleReport, Fault, Limits, Outcome, ResourceLimit, Run, RunOptions,
    Verdict,
};
use makoto_base::Span;
use makoto_core::*;
use num_bigint::BigInt;
use num_traits::Signed;
use std::collections::BTreeMap;
use std::io::{Read, Write};

/// Why execution stopped abnormally.
pub(crate) enum Abort {
    Fault(Fault),
    Limit(ResourceLimit),
    Io(std::io::Error),
    /// The run cannot reach a verdict: a deadlock, an exhausted world sequence, an effect the
    /// interpreter refuses, or an intrinsic called outside its precondition (ch. 05 §11.8).
    Inconclusive(String),
    /// The interpreter found Core it cannot execute (a validator gap or an interpreter bug).
    Internal(String),
}

pub(crate) type X<T> = Result<T, Abort>;

pub(crate) fn internal<T>(m: impl Into<String>) -> X<T> {
    Err(Abort::Internal(m.into()))
}

/// What a statement asks the driver to do next.
pub(crate) enum Step<'p> {
    /// Continue with the next statement of the current block.
    Next,
    /// Execute a nested block (an `If` branch or a `Switch` arm).
    Enter(&'p [Stmt]),
    /// Execute a `While` statement.
    Loop(&'p Stmt),
    /// Execute a call: the callee's frame, which completes the call when it returns.
    Call(Box<Frame<'p>>),
    /// Reuse this fold's active frame for a strict child of its borrowed node.
    Descend { dst: LocalId, node: &'p Value, fuel: i128 },
    Return(Value),
    /// `Break`/`Continue` to the `While` at this depth (ch. 03 §6.2).
    Break(u32),
    Continue(u32),
    /// A switch point (ch. 05 §11.8): the scheduler may run another task before this one
    /// continues with its next statement.
    Switch,
}

/// The pre-head state of a loop, its head, and its body.
#[derive(Clone, Copy, PartialEq, Eq)]
enum LoopPhase {
    Top,
    Head,
    Body,
}

/// Where a frame is inside its function body.
enum Cont<'p> {
    Block { stmts: &'p [Stmt], pc: usize },
    Loop { s: &'p Stmt, phase: LoopPhase, first: bool, previous: Option<Result<Vec<BigInt>, Stop>> },
}

/// How a `&mut` argument is written back when the callee returns.
pub(crate) enum Writeback<'p> {
    /// The whole slot was transferred to the callee and comes back.
    Root(LocalId),
    /// The referent at a projected place is replaced (a `Range` place replaces exactly its
    /// window, ch. 03 §6.4).
    Place(&'p Place),
}

/// What the caller still has to do when a callee frame returns.
pub(crate) struct Pending<'p> {
    pub dst: Option<LocalId>,
    pub writeback: Vec<(usize, Writeback<'p>)>,
    /// Scratch bytes allocated for this call, released at its return.
    pub scratch: u64,
    /// `WithLock`: the cell whose content is the callee's first parameter.
    pub lock: Option<crate::value::CellId>,
}

pub(crate) struct Frame<'p> {
    pub fid: FnId,
    pub f: &'p Func,
    pub slots: Vec<Slot<'p>>,
    /// The entry snapshot: the parameters at entry.
    pub entry: Vec<Slot<'p>>,
    /// The function's measure at entry, for the descent check of self-recursive calls.
    pub entry_measure: Option<Result<Vec<BigInt>, Stop>>,
    conts: Vec<Cont<'p>>,
    /// `None` for the first frame of a task.
    pub pending: Option<Pending<'p>>,
    nparams: usize,
    /// Cached on first direct recursive call with a borrowed record.
    foldable: Option<bool>,
    /// The task has passed the switch point before the `WithLock` at the current position.
    lock_switched: bool,
}

impl<'p> Frame<'p> {
    /// A frame for `f` on its parameter slots, positioned at the start of the body.
    pub(crate) fn new(fid: FnId, f: &'p Func, mut slots: Vec<Slot<'p>>, entry: Vec<Slot<'p>>, pending: Option<Pending<'p>>) -> Self {
        let nparams = slots.len();
        slots.resize(f.locals.len(), Slot::Uninit);
        let conts = match &f.body {
            Some(body) => vec![Cont::Block { stmts: body, pc: 0 }],
            None => Vec::new(),
        };
        Frame { fid, f, slots, entry, entry_measure: None, conts, pending, nparams, foldable: None, lock_switched: false }
    }
}

/// How one task's run segment ended.
pub(crate) enum Event<'p> {
    /// The task's first frame returned: its value and final parameter slots.
    Returned(Value, Vec<Slot<'p>>),
    /// The task reached a switch point (and may now be blocked).
    Switch,
}

/// Collects check results for one run.
#[derive(Default)]
struct Recorder {
    violations: Vec<CheckRecord>,
    unknown: Vec<CheckRecord>,
    domain: Vec<DomainViolation>,
    conformance: Vec<ConformanceViolation>,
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

    fn conformance(&mut self, v: ConformanceViolation) {
        Self::push(&mut self.conformance, &mut self.dropped, self.max, v);
    }
}

pub(crate) struct Machine<'p> {
    pub(crate) coverage: Option<&'p crate::ExecutionCoverage>,
    /// Per-call observation sink used only by the comparison runner.
    pub(crate) comparisons: Option<&'p mut Vec<std::cmp::Ordering>>,
    pub(crate) p: &'p Program,
    pub(crate) limits: Limits,
    pub(crate) explicit_call_depth: bool,
    pub(crate) check: bool,
    /// Only set by the closed-test normalizer. Track successful visits to
    /// direct assertions of this entry function, keyed by Core statement site.
    reduction: Option<(FnId, BTreeMap<u32, u64>)>,
    out: Vec<u8>,
    err: Vec<u8>,
    input: Option<&'p mut (dyn Read + Send)>,
    stream: Option<&'p mut (dyn Write + Send)>,
    err_stream: Option<&'p mut (dyn Write + Send)>,
    steps: u64,
    workspace_bytes: u64,
    rec: Recorder,
    memo: Memo,
    /// Computed on the first checked call with a mutable parameter.
    mut_entry_needed: BTreeMap<FnId, bool>,
    /// The locals whose types are linear or may own heap storage, per function: the locals
    /// the conformance check at `Return` inspects.
    owning_locals: Vec<Option<Box<[usize]>>>,
    /// Evaluated package constants lent by `Arg::Const`.
    consts: BTreeMap<u32, Value>,
    /// Values of the long decimal constants already used. Conversion from decimal is quadratic
    /// in the length, and a loop body can use the same constant many times.
    integers: BTreeMap<String, BigInt>,
    // --- [0.2] the inputs of an execution beyond the console: allocation oracle, world.
    alloc_failure: AllocFailure,
    pub(crate) failure_positions: Option<&'p [u64]>,
    alloc_rng: crate::sched::SplitMix64,
    pub(crate) allocations: u64,
    pub(crate) layouts: crate::layout::Layouts,
    // All runs on an interpreter share the immutable input. Only the cursor advances.
    pub(crate) world: &'p World,
    pub(crate) world_pos: crate::world::Cursor,
    // --- [0.2] tasks and cells.
    pub(crate) sched: Sched<'p>,
    /// The task running now (its frames are held by the driver).
    pub(crate) cur: TaskMeta,
}

/// Bind harness arguments to the parameters of `f`, validating their shapes.
pub(crate) fn bind_arguments<'p>(p: &Program, f: FnId, args: &'p [Value], ghost_args: &[SpecValue]) -> Result<Vec<Slot<'p>>, Error> {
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
            let v = a.next().unwrap_or(&Value::Unit);
            if !fits(p, v, ty) {
                return Err(Error::BadArguments(format!("argument {k} of {} does not fit its type", func.name)));
            }
            slots.push(if prm.mode == ParamMode::Ref && matches!(v, Value::Struct(..)) {
                Slot::Borrowed(v)
            } else {
                Slot::Val(v.clone())
            });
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

/// The locals a pattern binds, with their values, if it matches. A payload field without a
/// bind local is dropped (ch. 03 §6.2).
fn switch_matches(pat: &Pattern, v: Value) -> Result<Vec<(LocalId, Value)>, Value> {
    match (pat, v) {
        (Pattern::Wildcard, _) => Ok(Vec::new()),
        (Pattern::Some(b), Value::Option(Some(x))) => Ok(b.map(|l| (l, *x)).into_iter().collect()),
        (Pattern::None, Value::Option(None)) => Ok(Vec::new()),
        (Pattern::Variant(i), v @ (Value::Enum(..) | Value::Variant(..))) if v.tag() == Some(*i) => Ok(Vec::new()),
        (Pattern::Bool(b), Value::Bool(c)) if *b == c => Ok(Vec::new()),
        (Pattern::Int(s), Value::Int(x, _)) if s.parse::<i128>().ok() == Some(x) => Ok(Vec::new()),
        (Pattern::Int(s), Value::Big(x, _) | Value::BigInt(x, _)) if parse_int(s).as_ref() == Some(&*x) => Ok(Vec::new()),
        (Pattern::Bind { variant, binds }, v) if v.tag() == Some(*variant) => {
            let payload = match v {
                Value::Variant(_, _, xs) => xs,
                Value::Option(Some(x)) => vec![*x],
                _ => Vec::new(),
            };
            if payload.len() != binds.len() {
                return Err(Value::Unit);
            }
            Ok(binds.iter().zip(payload).filter_map(|(b, x)| b.map(|l| (l, x))).collect())
        }
        (_, v) => Err(v),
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
    match strip(p, t) {
        Ty::Array(..) | Ty::Slice(_) | Ty::Struct(_) | Ty::Option(_) | Ty::Vec(_) | Ty::Box(_) | Ty::Shared(_) => true,
        Ty::Enum(id) => matches!(p.types.get(id.index()), Some(TypeDef::Enum(e)) if e.has_payloads()),
        _ => false,
    }
}

/// Whether a value of this type may own heap storage (a `Box`, `Vec` or `Shared` inside).
fn may_own_heap(p: &Program, t: &Ty) -> bool {
    fn go(p: &Program, t: &Ty, seen: &mut Vec<TypeId>) -> bool {
        match t {
            Ty::Box(_) | Ty::Vec(_) | Ty::Shared(_) => true,
            Ty::Array(e, _) | Ty::Option(e) => go(p, e, seen),
            Ty::Refined(id) | Ty::Struct(id) | Ty::Enum(id) => {
                if seen.contains(id) {
                    return false;
                }
                seen.push(*id);
                match p.types.get(id.index()) {
                    Some(TypeDef::Refine(r)) => go(p, &r.base, seen),
                    Some(TypeDef::Struct(s)) => s.fields.iter().any(|f| go(p, &f.ty, seen)),
                    Some(TypeDef::Enum(e)) => e.payloads.iter().flatten().any(|f| go(p, f, seen)),
                    None => false,
                }
            }
            _ => false,
        }
    }
    go(p, t, &mut Vec::new())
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
        // [0.2] No nested block and no ghost argument.
        StmtKind::Break { .. } | StmtKind::Continue { .. } | StmtKind::VariantCheck { .. }
        | StmtKind::RangeCheck { .. } | StmtKind::Drop { .. } | StmtKind::Spawn { .. }
        | StmtKind::WithLock { .. } => false,
    })
}

/// The elements of an array, slice or `Vec` value. A `Vec` lent at a slice formal keeps its
/// representation (unsizing lends the elements, ch. 03 §6.2).
pub(crate) fn elements(v: &Value) -> Option<&Vec<Value>> {
    match v {
        Value::Array(xs) | Value::Vec(xs, _) => Some(xs),
        _ => None,
    }
}

pub(crate) fn elements_mut(v: &mut Value) -> Option<&mut Vec<Value>> {
    match v {
        Value::Array(xs) | Value::Vec(xs, _) => Some(xs),
        _ => None,
    }
}

/// A place resolved for reading: a whole value, or the window of a `Range` projection.
pub(crate) enum PlaceRef<'a> {
    Whole(&'a Value),
    Window(&'a [Value]),
}

impl PlaceRef<'_> {
    fn to_value(&self) -> Value {
        match self {
            PlaceRef::Whole(v) => (*v).clone(),
            PlaceRef::Window(xs) => Value::Array(xs.to_vec()),
        }
    }

    fn len(&self) -> Option<usize> {
        match self {
            PlaceRef::Whole(v) => elements(v).map(Vec::len),
            PlaceRef::Window(xs) => Some(xs.len()),
        }
    }
}

impl<'p> Machine<'p> {
    pub(crate) fn new(p: &'p Program, limits: Limits, check: bool, coverage: Option<&'p crate::ExecutionCoverage>) -> Self {
        static DEFAULTS: std::sync::LazyLock<RunOptions> = std::sync::LazyLock::new(RunOptions::default);
        Self::with_options(p, limits, check, coverage, &DEFAULTS)
    }

    pub(crate) fn with_options(
        p: &'p Program,
        limits: Limits,
        check: bool,
        coverage: Option<&'p crate::ExecutionCoverage>,
        options: &'p RunOptions,
    ) -> Self {
        let alloc_seed = match options.alloc_failure {
            AllocFailure::Seed(s) => s,
            _ => 0,
        };
        Machine {
            p,
            limits,
            explicit_call_depth: true,
            check,
            reduction: None,
            coverage,
            comparisons: None,
            input: None,
            stream: None,
            err_stream: None,
            out: Vec::new(),
            err: Vec::new(),
            steps: 0,
            workspace_bytes: 0,
            rec: Recorder { max: limits.max_records, ..Recorder::default() },
            memo: Memo::default(),
            mut_entry_needed: BTreeMap::new(),
            owning_locals: Vec::new(),
            consts: BTreeMap::new(),
            integers: BTreeMap::new(),
            alloc_failure: options.alloc_failure,
            failure_positions: None,
            alloc_rng: crate::sched::SplitMix64::new(alloc_seed ^ 0xa110_c0de),
            allocations: 0,
            layouts: crate::layout::Layouts::default(),
            world: &options.world,
            world_pos: crate::world::Cursor::default(),
            sched: Sched::new(options.sched_seed),
            cur: TaskMeta::main(),
        }
    }

    pub(crate) fn with_io(mut self, input: &'p mut (dyn Read + Send), output: &'p mut (dyn Write + Send)) -> Self {
        self.input = Some(input);
        self.stream = Some(output);
        self
    }

    pub(crate) fn with_error_stream(mut self, error: &'p mut (dyn Write + Send)) -> Self {
        self.err_stream = Some(error);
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
            stderr: self.err,
            violations: self.rec.violations,
            unknown: self.rec.unknown,
            domain_violations: self.rec.domain,
            conformance: self.rec.conformance,
            stats: self.rec.stats,
            dropped_records: self.rec.dropped,
            steps: self.steps,
            referents,
            allocations: self.allocations,
            tasks_spawned: self.sched.spawned,
        }
    }

    pub(crate) fn ev(&self) -> Evaluator<'p> {
        Evaluator::new(self.p, self.limits).with_memo(&self.memo)
    }

    /// The caller has validated Core and checked the entire static call graph
    /// with `closed_test_assertions`. All other ghost code is erased.
    pub(crate) fn reduce_test(p: &'p Program, test: FnId, limits: Limits) -> Option<crate::TestReduction> {
        let mut machine = Self::new(p, limits, false, None);
        machine.reduction = Some((test, BTreeMap::new()));
        let (Value::Unit, _) = machine.run_main(test, vec![]).ok()? else { return None };
        if !machine.rec.conformance.is_empty() || machine.rec.dropped != 0 || machine.allocations != 0 || machine.sched.spawned != 0 {
            return None;
        }
        let (_, visits) = machine.reduction?;
        Some(crate::TestReduction { steps: machine.steps, visits })
    }

    /// Run function `fid` on parameter slots `params`; optionally check its `requires` at
    /// the harness entry.
    pub(crate) fn run_function(mut self, fid: FnId, params: Vec<Slot<'p>>, check_requires: bool) -> Result<Run, Error> {
        let f = self.p.fns.get(fid.index()).ok_or(Error::NoSuchFunction(fid))?;
        if self.check && check_requires {
            let env = Env::new(&params, Some(&params));
            self.check_clauses(&env, &f.requires, &f.name, CheckLoc::Entry, CheckClass::Precondition, 0, &[]);
        }
        match self.run_main(fid, params) {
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
            Err(Abort::Inconclusive(m)) => Ok(self.finish(Outcome::Inconclusive(m), Vec::new())),
            Err(Abort::Internal(m)) => Err(Error::Internal(m)),
            Err(Abort::Io(e)) => Err(Error::Io(e)),
        }
    }

    /// The first frame of a task running `fid` on `slots`, with its entry snapshot.
    pub(crate) fn enter(&mut self, fid: FnId, mut slots: Vec<Slot<'p>>, pending: Option<Pending<'p>>) -> X<Frame<'p>> {
        let p = self.p;
        let Some(f) = p.fns.get(fid.index()) else { return internal("no such function") };
        let Some(body) = &f.body else { return internal(format!("{} has no body", f.name)) };
        let mut entry = Vec::new();
        if self.check {
            entry.reserve(slots.len());
            for (prm, slot) in f.params.iter().zip(&mut slots) {
                if prm.mode == ParamMode::RefMut && matches!(slot.value(), Some(Value::Array(_) | Value::Struct(..) | Value::Vec(..))) {
                    let needed = self.mut_entry_needed.entry(fid).or_insert_with(|| {
                        !f.decreases.is_empty() || f.ensures.iter().any(|c| uses_old(&c.prop)) || body_needs_entry(body)
                    });
                    entry.push(if *needed { slot.snapshot() } else { Slot::Uninit });
                } else {
                    entry.push(slot.snapshot());
                }
            }
        }
        Ok(Frame::new(fid, f, slots, entry, pending))
    }

    /// Check clauses in order; a clause from a refinement has class `refinement` and the
    /// others `class`, each numbered within its class (refinements from `refinement_base`).
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn check_clauses(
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

    pub(crate) fn emit(&mut self, bytes: &[u8]) -> X<()> {
        if (self.out.len() + self.err.len() + bytes.len()) as u64 > self.limits.max_output_bytes {
            return Err(Abort::Limit(ResourceLimit::Output(self.limits.max_output_bytes)));
        }
        if let Some(sink) = &mut self.stream {
            sink.write_all(bytes).map_err(Abort::Io)?;
        }
        self.out.extend_from_slice(bytes);
        Ok(())
    }

    /// [0.2] Append to the error stream (`eprint_bytes`). Output and error bytes share the
    /// output limit.
    pub(crate) fn emit_err(&mut self, bytes: &[u8]) -> X<()> {
        if (self.out.len() + self.err.len() + bytes.len()) as u64 > self.limits.max_output_bytes {
            return Err(Abort::Limit(ResourceLimit::Output(self.limits.max_output_bytes)));
        }
        if let Some(sink) = &mut self.err_stream {
            sink.write_all(bytes).map_err(Abort::Io)?;
        }
        self.err.extend_from_slice(bytes);
        Ok(())
    }

    /// [0.2] Consult the allocation oracle (D-173): `true` when the allocation succeeds.
    /// Allocations are numbered from 0 in execution order across all tasks.
    pub(crate) fn allocate(&mut self) -> bool {
        let index = self.allocations;
        self.allocations += 1;
        if let Some(failures) = self.failure_positions {
            return failures.binary_search(&index).is_err();
        }
        match self.alloc_failure {
            AllocFailure::Never => true,
            AllocFailure::At(n) => index != n,
            // One allocation in four fails.
            AllocFailure::Seed(_) => self.alloc_rng.below(4) != 0,
        }
    }

    pub(crate) fn conformance(&mut self, item: &QName, site: Option<Site>, span: Span, reason: String) {
        self.rec.conformance(ConformanceViolation { item: item.clone(), site, span, reason });
    }

    // -------------------------------------------------------------------------------------
    // The driver.

    /// Run one task's frames until its first frame returns or it reaches a switch point.
    pub(crate) fn run_frames(&mut self, frames: &mut Vec<Frame<'p>>) -> X<Event<'p>> {
        // An eligible fold only calls itself and synchronous vector intrinsics.
        // Its continuation stack therefore lives within this execution segment.
        let mut folds = fold::Folds::default();
        loop {
            let depth = frames.len() + folds.depth();
            let Some(fr) = frames.last_mut() else { return internal("a task without frames") };
            let step = match fr.conts.last_mut() {
                None => return internal(format!("{} completed without Return", fr.f.name)),
                Some(Cont::Block { stmts, pc }) => {
                    let stmts: &'p [Stmt] = *stmts;
                    if *pc == stmts.len() {
                        fr.conts.pop();
                        continue;
                    }
                    let s = &stmts[*pc];
                    // The start of a `WithLock` is a switch point: leave before executing it
                    // once, and execute it when the task resumes.
                    if matches!(s.kind, StmtKind::WithLock { .. }) && !fr.lock_switched && self.sched.has_others() {
                        fr.lock_switched = true;
                        return Ok(Event::Switch);
                    }
                    fr.lock_switched = false;
                    *pc += 1;
                    self.tick()?;
                    self.stmt(fr, s)?
                }
                Some(Cont::Loop { .. }) => self.loop_step(fr)?,
            };
            match step {
                Step::Next => {}
                Step::Enter(b) => fr.conts.push(Cont::Block { stmts: b, pc: 0 }),
                Step::Loop(s) => fr.conts.push(Cont::Loop { s, phase: LoopPhase::Top, first: true, previous: None }),
                Step::Call(callee) => {
                    if depth >= self.limits.max_call_depth as usize {
                        return Err(Abort::Limit(ResourceLimit::CallDepth(self.limits.max_call_depth)));
                    }
                    frames.push(*callee);
                }
                Step::Descend { dst, node, fuel } => {
                    if self.explicit_call_depth && depth >= self.limits.max_call_depth as usize {
                        return Err(Abort::Limit(ResourceLimit::CallDepth(self.limits.max_call_depth)));
                    }
                    folds.descend(fr, dst, node, fuel)?;
                }
                Step::Return(v) if folds.depth() != 0 => folds.resume(fr, v)?,
                Step::Return(v) => {
                    let Some(mut done) = frames.pop() else { return internal("no frame to return from") };
                    done.slots.truncate(done.nparams);
                    let Some(pending) = done.pending.take() else { return Ok(Event::Returned(v, done.slots)) };
                    let Some(caller) = frames.last_mut() else { return internal("a call without a caller") };
                    let lock = pending.lock.is_some();
                    self.complete_call(caller, pending, v, done.slots)?;
                    if lock {
                        // The end of a `WithLock` is a switch point.
                        return Ok(Event::Switch);
                    }
                }
                Step::Break(d) | Step::Continue(d) => {
                    let is_break = matches!(step, Step::Break(_));
                    Self::exit_loops(fr, d, is_break)?;
                }
                Step::Switch => return Ok(Event::Switch),
            }
        }
    }

    /// Unwind to the `While` at depth `d`: it completes normally on `break`, and runs its
    /// head again (after the pre-head checks) on `continue` (ch. 03 §6.4).
    fn exit_loops(fr: &mut Frame<'p>, mut d: u32, is_break: bool) -> X<()> {
        loop {
            match fr.conts.pop() {
                Some(Cont::Block { .. }) => {}
                Some(Cont::Loop { s, phase, previous, .. }) => {
                    if d == 0 {
                        if phase == LoopPhase::Head {
                            return internal("`break`/`continue` in the head of the loop it names");
                        }
                        if !is_break {
                            fr.conts.push(Cont::Loop { s, phase: LoopPhase::Top, first: false, previous });
                        }
                        return Ok(());
                    }
                    d -= 1;
                }
                None => return internal("`break`/`continue` outside a loop of its function"),
            }
        }
    }

    /// One phase of the `While` on top of the continuation stack.
    fn loop_step(&mut self, fr: &mut Frame<'p>) -> X<Step<'p>> {
        let Some(Cont::Loop { s, phase, first, previous }) = fr.conts.last_mut() else { return internal("not in a loop") };
        let s: &'p Stmt = *s;
        let StmtKind::While { head, cond, invariants, decreases, body, .. } = &s.kind else {
            return internal("a loop continuation without a While");
        };
        match *phase {
            LoopPhase::Top => {
                // The pre-head state: invariants, then the measure (ch. 04 §2.6).
                if self.check {
                    let item = fr.f.name.clone();
                    let site = CheckLoc::Site(s.site);
                    let class = if *first { CheckClass::InvariantEntry } else { CheckClass::InvariantPreserved };
                    let was_first = *first;
                    let before = previous.take();
                    let env = Env::new(&fr.slots, Some(&fr.entry));
                    for (k, c) in invariants.iter().enumerate() {
                        let r = self.ev().truth(&env, &c.prop);
                        let id = CheckId { item: item.clone(), loc: site.clone(), class, ordinal: k as u32 + 1 };
                        self.rec.check(id, c.span, r, true);
                    }
                    let now = self.measure(&env, decreases);
                    if !was_first {
                        let r = match (&before, &now) {
                            (Some(Ok(old)), Ok(new)) => Ok(descends(old, new)),
                            (Some(Err(e)), _) | (_, Err(e)) => Err(e.clone()),
                            (None, _) => Err(Stop::Unknown("no previous measure".into())),
                        };
                        let id = CheckId { item, loc: site, class: CheckClass::Termination, ordinal: 1 };
                        self.rec.check(id, s.span, r, true);
                    }
                    drop(env);
                    let Some(Cont::Loop { previous, .. }) = fr.conts.last_mut() else { return internal("not in a loop") };
                    *previous = Some(now);
                }
                let Some(Cont::Loop { phase, first, .. }) = fr.conts.last_mut() else { return internal("not in a loop") };
                *first = false;
                *phase = LoopPhase::Head;
                self.tick()?;
                Ok(Step::Enter(head))
            }
            LoopPhase::Head => match self.operand(fr, cond)? {
                Value::Bool(false) => {
                    fr.conts.pop();
                    Ok(Step::Next)
                }
                Value::Bool(true) => {
                    let Some(Cont::Loop { phase, .. }) = fr.conts.last_mut() else { return internal("not in a loop") };
                    *phase = LoopPhase::Body;
                    Ok(Step::Enter(body))
                }
                _ => internal("a loop condition is not a bool"),
            },
            LoopPhase::Body => {
                *phase = LoopPhase::Top;
                Ok(Step::Next)
            }
        }
    }

    pub(crate) fn fault(fr: &Frame, s: &Stmt, class: FaultClass) -> Abort {
        Abort::Fault(Fault { item: fr.f.name.clone(), site: s.site, class, ordinal: 1, span: s.span })
    }

    fn slot_value<'a>(fr: &'a Frame, l: LocalId) -> X<&'a Value> {
        match fr.slots.get(l.index()).and_then(Slot::value) {
            Some(v) => Ok(v),
            _ => internal(format!("{}: local #{} has no executable value", fr.f.name, l.0)),
        }
    }

    fn constant(&mut self, n: u32, ty: &Ty) -> X<Value> {
        if let Some(v) = self.consts.get(&n) {
            return Ok(v.clone());
        }
        let Some(c) = self.p.consts.get(n as usize) else { return internal(format!("no constant {n}")) };
        let evaluator = Evaluator::new(self.p, self.limits);
        let mut evaluator = if self.reduction.is_some() { evaluator.strict() } else { evaluator };
        let v = match evaluator.eval(&Env::new(&[], None), &c.value) {
            Ok(v) => v,
            Err(Stop::Unknown(r) | Stop::Domain { reason: r, .. }) => return internal(format!("constant {} cannot be evaluated: {r}", c.name)),
        };
        // The formal is `&T` at the constant's type, `&[T]` or `&str`.
        let Some(value) = to_exec(self.p, &v, &c.ty).or_else(|| to_exec(self.p, &v, ty)) else {
            return internal(format!("constant {} does not fit its type", c.name));
        };
        self.consts.insert(n, value.clone());
        Ok(value)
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
                ConstVal::BigInt { value, unsigned } => match self.big_constant(value) {
                    Some(n) if !*unsigned || !n.is_negative() => Ok(Value::BigInt(Box::new(n), *unsigned)),
                    _ => internal("invalid arbitrary-precision integer"),
                },
                ConstVal::Int { .. } => match c.as_int_big() {
                    Some((v, t)) if t.contains_big(&v) => Ok(Value::int_big(v, t)),
                    _ => internal("bad integer constant"),
                },
                ConstVal::Bytes(_) => internal("a byte string as an ordinary operand"),
            },
        }
    }

    fn big_constant(&mut self, decimal: &str) -> Option<BigInt> {
        if decimal.len() < 80 {
            return decimal.parse().ok();
        }
        if let Some(n) = self.integers.get(decimal) {
            return Some(n.clone());
        }
        let n: BigInt = decimal.parse().ok()?;
        self.integers.insert(decimal.to_owned(), n.clone());
        Some(n)
    }

    /// Transfer between whole slots without materializing a private aggregate until a write.
    fn operand_slot(&mut self, fr: &mut Frame<'p>, o: &Operand) -> X<Slot<'p>> {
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
            Operand::Const(ConstVal::BigInt { unsigned, .. }) => Ty::big(*unsigned),
            Operand::Const(ConstVal::Bool(_)) => Ty::Bool,
            Operand::Const(_) => Ty::Unit,
        }
    }

    fn big_of(v: &Value) -> X<(BigInt, IntTy)> {
        match v.as_big() {
            Some(x) => Ok(x),
            None => internal("an integer operand is not an integer"),
        }
    }

    fn index_value(fr: &Frame, l: LocalId) -> X<usize> {
        match Self::slot_value(fr, l)? {
            Value::Int(i, _) => usize::try_from(*i).or_else(|_| internal("negative checked index")),
            _ => internal("a checked index is not an integer"),
        }
    }

    /// The checked ends of a `Range` projection.
    fn range_value(fr: &Frame, lo: LocalId, hi: LocalId) -> X<(usize, usize)> {
        let (lo, hi) = (Self::index_value(fr, lo)?, Self::index_value(fr, hi)?);
        if lo > hi {
            return internal("a checked range is reversed");
        }
        Ok((lo, hi))
    }

    pub(crate) fn borrow_place<'a>(fr: &'a Frame, pl: &Place) -> X<PlaceRef<'a>> {
        Self::project(fr, pl, Self::slot_value(fr, pl.local)?)
    }

    fn project<'a>(fr: &Frame, pl: &Place, mut v: &'a Value) -> X<PlaceRef<'a>> {
        let mut proj = pl.proj.iter();
        while let Some(pr) = proj.next() {
            v = match (pr, v) {
                (Proj::Field(i), Value::Struct(_, fs)) => match fs.get(*i as usize) {
                    Some(x) => x,
                    None => return internal("no such field"),
                },
                (Proj::Index(l), Value::Array(xs) | Value::Vec(xs, _)) => {
                    let i = Self::index_value(fr, *l)?;
                    match xs.get(i) {
                        Some(x) => x,
                        None => return internal("a checked index is out of range"),
                    }
                }
                (Proj::Deref, Value::Box(x)) => x,
                (Proj::Deref, Value::Shared(x)) => x,
                (Proj::Variant(k), value) => {
                    let Some(Proj::Field(i)) = proj.next() else { return internal("a variant payload without a field projection") };
                    match (value, *k, *i) {
                        (Value::Variant(_, j, fs), k, i) if *j == k => match fs.get(i as usize) {
                            Some(x) => x,
                            None => return internal("no such payload field"),
                        },
                        (Value::Option(Some(x)), 1, 0) => x,
                        _ => return internal("a variant projection on another variant (no dominating VariantCheck)"),
                    }
                }
                (Proj::Range(lo, hi), Value::Array(xs) | Value::Vec(xs, _)) => {
                    let (lo, hi) = Self::range_value(fr, *lo, *hi)?;
                    if proj.next().is_some() {
                        return internal("a projection after a Range");
                    }
                    return match xs.get(lo..hi) {
                        Some(w) => Ok(PlaceRef::Window(w)),
                        None => internal("a checked range is out of bounds"),
                    };
                }
                _ => return internal("a projection does not fit the value"),
            };
        }
        Ok(PlaceRef::Whole(v))
    }

    pub(crate) fn read_place(fr: &Frame, pl: &Place) -> X<Value> {
        Self::borrow_place(fr, pl).map(|r| r.to_value())
    }

    pub(crate) fn write_place(fr: &mut Frame, pl: &Place, new: Value) -> X<()> {
        enum Ix {
            None,
            At(usize),
            Window(usize, usize),
        }
        let mut idx = Vec::with_capacity(pl.proj.len());
        for pr in &pl.proj {
            idx.push(match pr {
                Proj::Index(l) => Ix::At(Self::index_value(fr, *l)?),
                Proj::Range(lo, hi) => {
                    let (lo, hi) = Self::range_value(fr, *lo, *hi)?;
                    Ix::Window(lo, hi)
                }
                Proj::Field(_) | Proj::Variant(_) => Ix::None,
                Proj::Deref => Ix::None,
            });
        }
        let Some(slot) = fr.slots.get_mut(pl.local.index()) else { return internal("no such local") };
        if pl.proj.is_empty() {
            *slot = Slot::Val(new);
            return Ok(());
        }
        let Some(root) = slot.value_mut() else { return internal("store into an uninitialized root") };
        let mut v: &mut Value = root;
        let mut steps = pl.proj.iter().zip(idx).peekable();
        while let Some((pr, ix)) = steps.next() {
            v = match (pr, v, ix) {
                (Proj::Field(i), Value::Struct(_, fs), _) => match fs.get_mut(*i as usize) {
                    Some(x) => x,
                    None => return internal("no such field"),
                },
                (Proj::Index(_), Value::Array(xs) | Value::Vec(xs, _), Ix::At(i)) => match xs.get_mut(i) {
                    Some(x) => x,
                    None => return internal("a checked index is out of range"),
                },
                (Proj::Deref, Value::Box(x), _) => x,
                (Proj::Deref, Value::Shared(_), _) => return internal("a write through Shared"),
                (Proj::Variant(k), value, _) => {
                    let Some((Proj::Field(i), _)) = steps.next() else { return internal("a variant payload without a field projection") };
                    match (value, *k, *i) {
                        (Value::Variant(_, j, fs), k, i) if *j == k => match fs.get_mut(i as usize) {
                            Some(x) => x,
                            None => return internal("no such payload field"),
                        },
                        (Value::Option(Some(x)), 1, 0) => x,
                        _ => return internal("a variant projection on another variant (no dominating VariantCheck)"),
                    }
                }
                (Proj::Range(..), Value::Array(xs) | Value::Vec(xs, _), Ix::Window(lo, hi)) => {
                    // Write-back through a window replaces exactly its elements.
                    let Some(new_elems) = elements(&new) else { return internal("a window written with a non-sequence") };
                    if new_elems.len() != hi - lo || hi > xs.len() || steps.peek().is_some() {
                        return internal("a window write changes its length");
                    }
                    xs.splice(lo..hi, new_elems.iter().cloned());
                    return Ok(());
                }
                _ => return internal("a projection does not fit the value"),
            };
        }
        *v = new;
        Ok(())
    }

    fn array_len(fr: &Frame, pl: &Place) -> X<usize> {
        match Self::borrow_place(fr, pl)?.len() {
            Some(n) => Ok(n),
            None => internal("length of a non-array"),
        }
    }

    fn observe_equality(&mut self, a: &Value, b: &Value) {
        if let (Some(orders), Value::Int(x, t), Value::Int(y, u)) = (&mut self.comparisons, a, b) {
            if orders.len() < 32 && t == u && !t.is_wide() {
                orders.push(x.cmp(y));
            }
        }
    }

    fn rvalue(&mut self, fr: &mut Frame<'p>, s: &Stmt, dst: LocalId, rv: &Rvalue) -> X<Slot<'p>> {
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
                let to = &fr.f.locals[dst.index()].ty;
                if to.is_big() {
                    let n = match v {
                        Value::BigInt(n, _) => n,
                        v => Box::new(Self::big_of(&v)?.0),
                    };
                    if *to == Ty::BigUint && n.is_negative() {
                        return Err(Self::fault(fr, s, FaultClass::Overflow));
                    }
                    return Ok(Slot::Val(Value::BigInt(n, *to == Ty::BigUint)));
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
                    UnOp::Neg => match v {
                        Value::BigInt(n, false) => Ok(Value::BigInt(Box::new(-*n), false)),
                        Value::Int(a, t) if !t.is_wide() => neg(t, a).map(|r| Value::Int(r, t)).map_err(|c| Self::fault(fr, s, c)),
                        v => {
                            let (a, t) = Self::big_of(&v)?;
                            neg_wide(t, &a).map(|r| Value::int_big(r, t)).map_err(|c| Self::fault(fr, s, c))
                        }
                    },
                    UnOp::BitNot => match v {
                        Value::Int(a, t) if !t.is_wide() => Ok(Value::Int(bitnot(t, a), t)),
                        Value::BigInt(n, false) => Ok(Value::BigInt(Box::new(-*n - 1), false)),
                        v => {
                            let (a, t) = Self::big_of(&v)?;
                            Ok(Value::int_big(bitnot_wide(t, &a), t))
                        }
                    },
                }
            }
            Rvalue::Binary { op: op @ (BinOp::Eq | BinOp::Ne), lhs, rhs } => {
                let equal = match (lhs, rhs) {
                    (Operand::Copy(left), Operand::Copy(right)) => {
                        // Equality observes both values without consuming or modifying either slot.
                        let a = Self::slot_value(fr, *left)?;
                        let b = Self::slot_value(fr, *right)?;
                        self.observe_equality(a, b);
                        std::ptr::eq(a, b) || a == b
                    }
                    _ => {
                        let a = self.operand(fr, lhs)?;
                        let b = self.operand(fr, rhs)?;
                        self.observe_equality(&a, &b);
                        a == b
                    }
                };
                Ok(Value::Bool(if *op == BinOp::Eq { equal } else { !equal }))
            }
            Rvalue::Binary { op, lhs, rhs } => {
                let a = self.operand(fr, lhs)?;
                let b = self.operand(fr, rhs)?;
                match (op, &a, &b) {
                    (_, Value::BigInt(x, unsigned), Value::BigInt(y, _)) => {
                        use BinOp::*;
                        let (x, y) = (x.as_ref(), y.as_ref());
                        let n = match op {
                            Lt | Le | Gt | Ge => return Ok(Slot::Val(Value::Bool(compare_big(*op, x, y)))),
                            Add => x + y,
                            Sub => x - y,
                            Mul => x * y,
                            Div | Rem if y.sign() == num_bigint::Sign::NoSign => return Err(Self::fault(fr, s, FaultClass::DivZero)),
                            Div => x / y,
                            Rem => x % y,
                            BitAnd => x & y,
                            BitOr => x | y,
                            BitXor => x ^ y,
                            _ => return internal("invalid arbitrary-precision operator"),
                        };
                        if *unsigned && n.is_negative() {
                            return Err(Self::fault(fr, s, FaultClass::Overflow));
                        }
                        Ok(Value::BigInt(Box::new(n), *unsigned))
                    }
                    (BinOp::Shl | BinOp::Shr, Value::BigInt(x, unsigned), Value::Int(k, IntTy::U32)) => {
                        let Ok(k) = u32::try_from(*k) else { return internal("invalid shift count") };
                        let n = if *op == BinOp::Shl { x.as_ref() << k } else { x.as_ref() >> k };
                        Ok(Value::BigInt(Box::new(n), *unsigned))
                    }
                    (BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge, Value::Int(x, _), Value::Int(y, _)) => {
                        Ok(Value::Bool(compare(*op, *x, *y)))
                    }
                    (BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge, _, _) => {
                        let ((x, _), (y, _)) = (Self::big_of(&a)?, Self::big_of(&b)?);
                        Ok(Value::Bool(compare_big(*op, &x, &y)))
                    }
                    (_, Value::Int(x, t), Value::Int(y, _)) if !t.is_wide() => {
                        arith(*op, *t, *x, *y).map(|r| Value::Int(r, *t)).map_err(|c| Self::fault(fr, s, c))
                    }
                    _ => {
                        // [0.2] The 128-bit types: exact arithmetic, then the fit.
                        let ((x, t), (y, _)) = (Self::big_of(&a)?, Self::big_of(&b)?);
                        arith_wide(*op, t, &x, &y).map(|r| Value::int_big(r, t)).map_err(|c| Self::fault(fr, s, c))
                    }
                }
            }
            Rvalue::Cast { arg, to, wrapping } => match self.operand(fr, arg)? {
                Value::BigInt(n, _) => cast_big(&n, *to, *wrapping).map(|r| Value::int_big(r, *to)).map_err(|c| Self::fault(fr, s, c)),
                Value::Int(a, from) if !from.is_wide() && !to.is_wide() => {
                    cast(a, *to, *wrapping).map(|r| Value::Int(r, *to)).map_err(|c| Self::fault(fr, s, c))
                }
                v => {
                    let (a, _) = Self::big_of(&v)?;
                    cast_big(&a, *to, *wrapping).map(|r| Value::int_big(r, *to)).map_err(|c| Self::fault(fr, s, c))
                }
            },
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
            Rvalue::Variant { ty, index, fields } => {
                let mut vs = Vec::with_capacity(fields.len());
                for o in fields {
                    vs.push(self.operand(fr, o)?);
                }
                Ok(Value::variant(*ty, *index, vs))
            }
            Rvalue::Tag(pl) => match Self::borrow_place(fr, pl)? {
                PlaceRef::Whole(v) => match v.tag() {
                    Some(k) => Ok(Value::Int(i128::from(k), IntTy::U32)),
                    None => internal("the tag of a value that is not an enum or Option"),
                },
                PlaceRef::Window(_) => internal("the tag of a window"),
            },
            Rvalue::Unpack(o) => match self.operand(fr, o)? {
                Value::Struct(_, mut fields) if fields.len() == 1 => Ok(fields.remove(0)),
                _ => internal("Unpack requires a single-field struct"),
            },
            Rvalue::Unbox(o) => match self.operand(fr, o)? {
                Value::Box(x) => Ok(*x),
                _ => internal("Unbox of a value that is not a Box"),
            },
        }.map(Slot::Val)
    }

    pub(crate) fn stmt(&mut self, fr: &mut Frame<'p>, s: &'p Stmt) -> X<Step<'p>> {
        if let Some(coverage) = self.coverage {
            coverage.record(s);
        }
        match &s.kind {
            StmtKind::Let { dst, rv } => {
                fr.slots[dst.index()] = self.rvalue(fr, s, *dst, rv)?;
                Ok(Step::Next)
            }
            StmtKind::BoundsCheck { dst, index, place } => {
                let i = match self.operand(fr, index)? {
                    Value::Int(i, _) => i,
                    Value::Big(..) => -1,
                    _ => return internal("an integer operand is not an integer"),
                };
                let len = Self::array_len(fr, place)?;
                if i < 0 || i >= len as i128 {
                    return Err(Self::fault(fr, s, FaultClass::Bounds));
                }
                fr.slots[dst.index()] = Slot::Val(Value::Int(i, IntTy::Usize));
                Ok(Step::Next)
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
                Ok(Step::Next)
            }
            StmtKind::Call { dst, callee, args, ghost_args } => self.call(fr, s, *dst, callee, args, ghost_args),
            StmtKind::If { cond, then_block, else_block } => match self.operand(fr, cond)? {
                Value::Bool(true) => Ok(Step::Enter(then_block)),
                Value::Bool(false) => Ok(Step::Enter(else_block)),
                _ => internal("a condition is not a bool"),
            },
            StmtKind::Switch { scrutinee, arms } => {
                let mut v = self.operand(fr, scrutinee)?;
                for arm in arms {
                    match switch_matches(&arm.pattern, v) {
                        Ok(binds) => {
                            for (l, payload) in binds {
                                fr.slots[l.index()] = Slot::Val(payload);
                            }
                            return Ok(Step::Enter(&arm.body));
                        }
                        Err(rest) => v = rest,
                    }
                }
                internal("no switch arm matches")
            }
            StmtKind::While { .. } => Ok(Step::Loop(s)),
            StmtKind::Return { value } => {
                let v = match value {
                    Some(o) => self.operand(fr, o)?,
                    None => Value::Unit,
                };
                if self.check {
                    self.check_return(fr, s, &v);
                }
                self.check_consumed(fr, s);
                Ok(Step::Return(v))
            }
            StmtKind::Unreachable => Err(Self::fault(fr, s, FaultClass::Unreachable)),
            StmtKind::Ghost(k) => {
                if self.check {
                    let mut bounds = Vec::new();
                    self.ghost(fr, s.site, s.span, k, &mut bounds)?;
                } else if let Some((test, visits)) = &mut self.reduction {
                    if *test == fr.fid {
                        let GhostKind::Assert { prop, .. } = k else { return internal("unsupported closed test ghost") };
                        let env = Env::new(&fr.slots, Some(&fr.entry));
                        let mut evaluator = Evaluator::new(self.p, self.limits).strict();
                        if !matches!(evaluator.truth(&env, prop), Ok(true)) {
                            return Err(Abort::Inconclusive("closed test assertion did not reduce to true".into()));
                        }
                        *visits.entry(s.site.0).or_default() += 1;
                    }
                }
                Ok(Step::Next)
            }
            StmtKind::Break { depth } => Ok(Step::Break(*depth)),
            StmtKind::Continue { depth } => Ok(Step::Continue(*depth)),
            StmtKind::VariantCheck { place, variant } => {
                let tag = match Self::borrow_place(fr, place)? {
                    PlaceRef::Whole(v) => v.tag(),
                    PlaceRef::Window(_) => None,
                };
                match tag {
                    Some(k) if k == *variant => Ok(Step::Next),
                    Some(_) => Err(Self::fault(fr, s, FaultClass::Variant)),
                    None => internal("a variant check of a value that is not an enum or Option"),
                }
            }
            StmtKind::RangeCheck { place, lo, hi, lo_dst, hi_dst } => {
                let lo = self.operand(fr, lo)?;
                let hi = self.operand(fr, hi)?;
                let len = Self::array_len(fr, place)? as i128;
                let (Value::Int(a, _), Value::Int(b, _)) = (&lo, &hi) else {
                    return internal("range ends are not usize values");
                };
                if !(0 <= *a && a <= b && *b <= len) {
                    return Err(Self::fault(fr, s, FaultClass::Bounds));
                }
                fr.slots[lo_dst.index()] = Slot::Val(Value::Int(*a, IntTy::Usize));
                fr.slots[hi_dst.index()] = Slot::Val(Value::Int(*b, IntTy::Usize));
                Ok(Step::Next)
            }
            StmtKind::Drop { place } => {
                let ty = Self::place_ty(self.p, fr, place);
                if ty.as_ref().is_some_and(|t| is_linear(self.p, t)) {
                    self.conformance(&fr.f.name, Some(s.site), s.span, format!("`Drop` of a linear value at local #{}", place.local.0));
                }
                if place.proj.is_empty() {
                    match fr.slots.get_mut(place.local.index()) {
                        Some(slot) if slot.value().is_some() => *slot = Slot::Uninit,
                        _ => {
                            let reason = format!("`Drop` of uninitialised local #{}", place.local.0);
                            self.conformance(&fr.f.name, Some(s.site), s.span, reason);
                        }
                    }
                } else if place.proj.iter().all(|pr| matches!(pr, Proj::Field(_))) {
                    // Dropping every field consumes a struct without a final root Drop.
                    // The validator prevents reads of this hole until it is refilled.
                    // Unit carries no storage, so check_consumed sees only live siblings.
                    Self::write_place(fr, place, Value::Unit)?;
                } else {
                    // Other projected drops precede replacement or root consumption.
                    Self::borrow_place(fr, place)?;
                }
                Ok(Step::Next)
            }
            StmtKind::Spawn { dst, callee, args } => self.spawn(fr, s, *dst, *callee, args),
            StmtKind::WithLock { dst, mutex, callee, args } => self.with_lock(fr, s, *dst, mutex, *callee, args),
        }
    }

    /// The type of a place, looking through projections (`None` where it cannot be told).
    pub(crate) fn place_ty(p: &Program, fr: &Frame, pl: &Place) -> Option<Ty> {
        let mut t = fr.f.locals.get(pl.local.index())?.ty.clone();
        let mut proj = pl.proj.iter();
        while let Some(pr) = proj.next() {
            t = match (pr, strip(p, &t).clone()) {
                (Proj::Field(i), Ty::Struct(id)) => match p.types.get(id.index())? {
                    TypeDef::Struct(s) => s.fields.get(*i as usize)?.ty.clone(),
                    _ => return None,
                },
                (Proj::Index(_), Ty::Array(e, _) | Ty::Slice(e) | Ty::Vec(e)) => *e,
                (Proj::Range(..), Ty::Array(e, _) | Ty::Slice(e) | Ty::Vec(e)) => Ty::Slice(e),
                (Proj::Deref, Ty::Box(e) | Ty::Shared(e)) => *e,
                (Proj::Variant(k), base) => {
                    let Some(Proj::Field(i)) = proj.next() else { return None };
                    match base {
                        Ty::Option(e) if *k == 1 && *i == 0 => *e,
                        Ty::Enum(id) => match p.types.get(id.index())? {
                            TypeDef::Enum(e) => e.payload(*k).get(*i as usize)?.clone(),
                            _ => return None,
                        },
                        _ => return None,
                    }
                }
                _ => return None,
            };
        }
        Some(t)
    }

    /// [0.2] The conformance check at `Return` (ch. 05 §11.8): no linear value and no value
    /// holding heap storage is left initialised in a local the function owns, except the
    /// returned operand (which has been moved). A reference parameter is the caller's.
    fn check_consumed(&mut self, fr: &mut Frame<'p>, s: &Stmt) {
        let p = self.p;
        let f = fr.f;
        if self.owning_locals.len() <= fr.fid.index() {
            self.owning_locals.resize(fr.fid.index() + 1, None);
        }
        let locals = self.owning_locals[fr.fid.index()].get_or_insert_with(|| {
            f.locals
                .iter()
                .enumerate()
                .filter(|(k, l)| {
                    !l.ghost
                        && f.params.get(*k).is_none_or(|prm| prm.mode == ParamMode::Value)
                        && (is_linear(p, &l.ty) || may_own_heap(p, &l.ty))
                })
                .map(|(k, _)| k)
                .collect()
        });
        if locals.is_empty() {
            return;
        }
        let mut found = Vec::new();
        for &k in locals.iter() {
            if let Some(v) = fr.slots.get(k).and_then(Slot::value) {
                let ty = &f.locals[k].ty;
                if is_linear(p, ty) {
                    found.push(format!("linear local #{k} is not consumed at `Return`"));
                } else if v.owns_heap() {
                    found.push(format!("local #{k} still holds heap storage at `Return` (missing `Drop`)"));
                }
            }
        }
        for reason in found {
            self.conformance(&f.name, Some(s.site), s.span, reason);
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

    /// Evaluate ghost arguments at a call (specification expressions in the caller's state).
    fn ghost_values(&mut self, fr: &Frame<'p>, s: &Stmt, ghost_args: &[Spec]) -> Vec<Slot<'p>> {
        let mut ghost_vals: Vec<Slot<'p>> = Vec::with_capacity(ghost_args.len());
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
        ghost_vals
    }

    /// Bind the arguments of a call to the parameters of `target` from parameter `first` on:
    /// value arguments, loans (with their write-back) and scratch buffers, in source order.
    #[allow(clippy::too_many_arguments)]
    fn bind_args(
        &mut self,
        fr: &mut Frame<'p>,
        target: &'p Func,
        first: usize,
        args: &'p [Arg],
        ghost_vals: Vec<Slot<'p>>,
        params: &mut Vec<Slot<'p>>,
        pending: &mut Pending<'p>,
    ) -> X<()> {
        let (mut a, mut g) = (args.iter(), ghost_vals.into_iter());
        for (k, prm) in target.params.iter().enumerate().skip(first) {
            let slot = match prm.mode {
                ParamMode::Ghost => g.next().unwrap_or(Slot::GhostUnknown("missing ghost argument".into())),
                _ => match a.next() {
                    Some(Arg::Scratch(n)) => {
                        self.workspace_bytes += u64::from(*n);
                        pending.scratch += u64::from(*n);
                        if self.workspace_bytes > self.limits.max_workspace_bytes {
                            return Err(Abort::Limit(ResourceLimit::Workspace(self.limits.max_workspace_bytes)));
                        }
                        Slot::Val(Value::Array(vec![Value::Int(0, IntTy::U8); *n as usize]))
                    }
                    Some(Arg::Value(o)) => self.operand_slot(fr, o)?,
                    Some(Arg::Const(n)) => {
                        let ty = target.locals[prm.local.index()].ty.clone();
                        Slot::Val(self.constant(*n, &ty)?)
                    }
                    Some(Arg::Shared(pl)) if pl.proj.is_empty() => {
                        match fr.slots.get_mut(pl.local.index()).and_then(Slot::shared_loan) {
                            Some(slot) => slot,
                            None => return internal(format!("{}: local #{} has no executable value", fr.f.name, pl.local.0)),
                        }
                    }
                    Some(Arg::Shared(pl)) => match fr.slots.get(pl.local.index()) {
                        // A subloan of an external record remains valid for the entire run.
                        // In particular a recursive call can borrow an owned child in O(1).
                        Some(Slot::Borrowed(root)) => match Self::project(fr, pl, root)? {
                            PlaceRef::Whole(value @ Value::Struct(..)) => Slot::Borrowed(value),
                            other => Slot::Val(other.to_value()),
                        },
                        _ => Slot::Val(Self::read_place(fr, pl)?),
                    },
                    Some(Arg::Mut(pl)) => {
                        if pl.proj.is_empty() {
                            // Validation makes this root exclusive for the duration of the call.
                            Self::slot_value(fr, pl.local)?;
                            pending.writeback.push((k, Writeback::Root(pl.local)));
                            std::mem::replace(&mut fr.slots[pl.local.index()], Slot::Uninit)
                        } else {
                            pending.writeback.push((k, Writeback::Place(pl)));
                            Slot::Val(Self::read_place(fr, pl)?)
                        }
                    }
                    None => return internal("missing argument"),
                },
            };
            params.push(slot);
        }
        Ok(())
    }

    /// Finish a call in the caller: release scratch, write back `&mut` referents, release a
    /// lock, store the result.
    pub(crate) fn complete_call(&mut self, fr: &mut Frame<'p>, pending: Pending<'p>, v: Value, mut finals: Vec<Slot<'p>>) -> X<()> {
        self.workspace_bytes -= pending.scratch;
        if let Some(cell) = pending.lock {
            let Some(content) = finals.first_mut().and_then(Slot::take_value) else {
                return internal("a lock body left its content uninitialised");
            };
            self.sched.unlock(cell, content)?;
        }
        for (k, wb) in pending.writeback {
            match wb {
                Writeback::Root(l) => {
                    if finals.get(k).and_then(Slot::value).is_none() {
                        return internal("a &mut referent has no value at return");
                    }
                    fr.slots[l.index()] = std::mem::replace(&mut finals[k], Slot::Uninit);
                }
                Writeback::Place(pl) => {
                    let Some(value) = finals.get_mut(k).and_then(Slot::take_value) else {
                        return internal("a &mut referent has no value at return");
                    };
                    Self::write_place(fr, pl, value)?;
                }
            }
        }
        if let Some(d) = pending.dst {
            fr.slots[d.index()] = Slot::Val(v);
        }
        Ok(())
    }

    fn call(&mut self, fr: &mut Frame<'p>, s: &'p Stmt, dst: Option<LocalId>, callee: &Callee, args: &'p [Arg], ghost_args: &[Spec]) -> X<Step<'p>> {
        let p = self.p;
        let Callee::Fn(fid) = callee;
        let Some(target) = p.fns.get(fid.index()) else { return internal("no such callee") };
        if let Some(i) = target.intrinsic {
            if crate::builtins::is_direct_intrinsic(i) {
                self.intrinsic(fr, dst, i, args)?;
                return Ok(Step::Next);
            }
        }
        // Ghost arguments are specification expressions evaluated at the call.
        let ghost_vals = self.ghost_values(fr, s, ghost_args);
        // Evaluate value arguments and acquire loans in source order.
        let mut params: Vec<Slot<'p>> = Vec::with_capacity(target.params.len());
        let mut pending = Pending { dst, writeback: Vec::new(), scratch: 0, lock: None };
        self.bind_args(fr, target, 0, args, ghost_vals, &mut params, &mut pending)?;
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
        if let Some(i) = target.intrinsic {
            // [0.2] Heap, synchronisation, byte output and host records act on the bound
            // parameter slots and complete at once, or block the task.
            return match self.builtin(fr, s, target, i, &mut params)? {
                crate::builtins::Outcome::Done(v) => {
                    self.complete_call(fr, pending, v, params)?;
                    Ok(Step::Next)
                }
                crate::builtins::Outcome::Switch(v) => {
                    self.complete_call(fr, pending, v, params)?;
                    Ok(Step::Switch)
                }
                crate::builtins::Outcome::Blocked => {
                    if !pending.writeback.is_empty() || pending.scratch != 0 {
                        return internal("a blocking intrinsic with a loan");
                    }
                    self.cur.wake_dst = dst;
                    Ok(Step::Switch)
                }
            };
        }
        // The normal binder and checks above still run for every child.
        // Only the allocation of the child frame is elided.
        if *fid == fr.fid && matches!(fr.slots.first(), Some(Slot::Borrowed(_)))
            && *fr.foldable.get_or_insert_with(|| fold::eligible(p, *fid, target))
        {
            let (Some(dst), [Slot::Borrowed(node), Slot::Val(Value::Int(fuel, IntTy::U64)), ..]) =
                (dst, params.as_slice()) else { return internal("invalid fold arguments") };
            let (node, fuel) = (*node, *fuel);
            if params.len() == 3 {
                // The binder transferred the exclusive output to the child.
                // Every suspended frame writes it back to this same slot.
                fr.slots[2] = std::mem::replace(&mut params[2], Slot::Uninit);
            }
            return Ok(Step::Descend { dst, node, fuel });
        }
        let frame = self.enter(*fid, params, Some(pending))?;
        Ok(Step::Call(Box::new(frame)))
    }

    /// `Spawn` (ch. 03 §6.2): a new task running `callee(args…)`, or `None` when the
    /// allocation oracle refuses it (the moved arguments are then dropped).
    fn spawn(&mut self, fr: &mut Frame<'p>, s: &'p Stmt, dst: LocalId, callee: FnId, args: &[Operand]) -> X<Step<'p>> {
        let p = self.p;
        let Some(target) = p.fns.get(callee.index()) else { return internal("no such spawned function") };
        let mut params = Vec::with_capacity(args.len());
        for o in args {
            params.push(self.operand_slot(fr, o)?);
        }
        if params.len() != target.params.len() {
            return internal("a spawn whose arguments do not match the callee's parameters");
        }
        if self.check {
            let env = Env::new(&params, Some(&params));
            self.check_clauses(&env, &target.requires, &fr.f.name, CheckLoc::Site(s.site), CheckClass::Precondition, 0, &[]);
        }
        let result = if self.allocate() && self.sched.live_tasks() < crate::sched::MAX_LIVE_TASKS {
            let frame = self.enter(callee, params, None)?;
            let id = self.sched.spawn(frame);
            Value::Option(Some(Box::new(Value::Task(id))))
        } else {
            Value::Option(None)
        };
        fr.slots[dst.index()] = Slot::Val(result);
        Ok(Step::Next)
    }

    /// `WithLock` (ch. 03 §6.2): lock the cell at `mutex`, call `callee` with an exclusive
    /// loan of the content followed by `args`, unlock. No switch can happen inside the body
    /// (its effects are within `alloc`), so it is one atomic step; the end is a switch point.
    fn with_lock(&mut self, fr: &mut Frame<'p>, s: &'p Stmt, dst: Option<LocalId>, mutex: &Place, callee: FnId, args: &'p [Arg]) -> X<Step<'p>> {
        let p = self.p;
        let Some(target) = p.fns.get(callee.index()) else { return internal("no such lock callee") };
        let cell = match Self::borrow_place(fr, mutex)? {
            PlaceRef::Whole(Value::Mutex(c)) => *c,
            _ => return internal("a WithLock place that is not a Mutex"),
        };
        let Some(content) = self.sched.lock(cell)? else {
            // Cannot happen without a switch inside a lock body; report it as a deadlock.
            return Err(Abort::Inconclusive(format!("deadlock: mutex cell {cell} is already locked")));
        };
        let mut params = vec![Slot::Val(content)];
        let mut pending = Pending { dst, writeback: Vec::new(), scratch: 0, lock: Some(cell) };
        self.bind_args(fr, target, 1, args, Vec::new(), &mut params, &mut pending)?;
        if self.check {
            let env = Env::new(&params, Some(&params));
            self.check_clauses(&env, &target.requires, &fr.f.name, CheckLoc::Site(s.site), CheckClass::Precondition, 0, &[]);
        }
        let frame = self.enter(callee, params, Some(pending))?;
        Ok(Step::Call(Box::new(frame)))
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

    /// Selected console operations and `os_wipe`, whose arguments are not bound as
    /// parameters (a `print_str` carries its literal).
    fn intrinsic(&mut self, fr: &mut Frame, dst: Option<LocalId>, i: Intrinsic, args: &[Arg]) -> X<()> {
        let bytes: Vec<u8> = match i {
            Intrinsic::Host(HostOp::Wipe) => {
                let [Arg::Mut(place)] = args else { return internal("invalid byte wipe argument") };
                let mut bytes = Self::read_place(fr, place)?;
                let Some(xs) = elements_mut(&mut bytes) else { return internal("expected byte buffer") };
                xs.fill(Value::Int(0, IntTy::U8));
                Self::write_place(fr, place, bytes)?;
                if let Some(d) = dst {
                    fr.slots[d.index()] = Slot::Val(Value::Int(0, IntTy::I64));
                }
                return Ok(());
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
            Intrinsic::PrintInt | Intrinsic::PrintUint | Intrinsic::PrintBigInt | Intrinsic::PrintBigUint | Intrinsic::PrintBool => {
                let v = match args {
                    [Arg::Value(o)] => self.operand(fr, o)?,
                    _ => return internal("a print intrinsic without its argument"),
                };
                match v {
                    Value::Int(x, _) => x.to_string().into_bytes(),
                    Value::Big(x, _) | Value::BigInt(x, _) => x.to_string().into_bytes(),
                    Value::Bool(b) => (if b { "true" } else { "false" }).as_bytes().to_vec(),
                    _ => return internal("a print intrinsic with a bad argument"),
                }
            }
            Intrinsic::Host(_) | Intrinsic::PrintBytes | Intrinsic::EprintBytes | Intrinsic::Heap(_) | Intrinsic::Sync(_) => {
                return internal(format!("intrinsic {i:?} is not a console intrinsic"))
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
                            if let Some(binds) = spec_pattern_binds(&arm.pattern, &v) {
                                let pushed = binds.len();
                                bounds.extend(binds);
                                self.ghost_steps(fr, &arm.steps, bounds)?;
                                bounds.truncate(bounds.len() - pushed);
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
            return Ok(ExampleReport { inputs: Vec::new(), index, name: ex.name.clone(), checks, run: None, stated_outcome_matches: None, difference: None, domain_violations: rec.domain });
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
                        // A slice keeps its length; a `&mut Vec` may change it.
                        if !matches!(strip(p, ty), Ty::Vec(_)) {
                            add(Ok(x.len() == y.len()));
                        }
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
        let entry: Vec<Slot<'p>> = stated.iter().map(|(b, _)| Slot::Ghost(b.clone())).collect();
        let env = Env::new(&entry, Some(&entry));
        for (k, c) in f.requires.iter().enumerate() {
            let n = k as u32 + 2;
            let r = Evaluator::new(p, limits).truth(&env, &c.prop);
            let v = rec.check(id(n), c.span, r, true);
            checks.push(CheckRecord { id: id(n), span: c.span, verdict: v });
        }

        // (3) The conjunction of the `ensures` clauses at the entry tuple and stated outcome:
        // true for `==`, false for `!=`.
        let fin: Vec<Slot<'p>> = stated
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
        let mut difference = None;
        let (run, stated_outcome_matches) = if executable {
            let run = self.run_function(ex.callee, slots, false)?;
            let matches = if ex.positive {
                match &run.outcome {
                    Outcome::Returned(v) => {
                        // Compare the exact values used above. An admitted outcome is a
                        // witness for the contract, not an assertion about this run.
                        let result = outcome.iter().map(|o| (None, o, Some(v)));
                        let refs = stated.iter().enumerate().filter_map(|(i, (_, after))| {
                            Some((Some(i), after.as_ref()?, run.referents.get(i).and_then(Option::as_ref)))
                        });
                        difference = result.chain(refs).find_map(|(parameter, stated, actual)| {
                            let observed = actual.map(Value::to_spec);
                            (observed.as_ref() != Some(stated)).then(|| ExampleDifference {
                                parameter, stated: stated.clone(), observed,
                            })
                        });
                        Some(difference.is_none())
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
        Ok(ExampleReport { inputs, index, name: ex.name.clone(), checks, run, stated_outcome_matches, difference, domain_violations: rec.domain })
    }
}

#[cfg(test)]
impl<'p> Frame<'p> {
    /// A frame with the given slots and no continuation, for unit tests of single
    /// statements.
    pub(crate) fn bare(fid: FnId, f: &'p Func, slots: Vec<Slot<'p>>, entry: Vec<Slot<'p>>) -> Self {
        let nparams = f.params.len();
        Frame { fid, f, slots, entry, entry_measure: None, conts: Vec::new(), pending: None, nparams, foldable: None, lock_switched: false }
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
        let mut fr = Frame::bare(
            FnId(0),
            &f,
            vec![source, snapshot, Slot::Val(data(&[true, false, true])),
                 Slot::Val(data(&[false, false, true])), Slot::Val(data(&[true, false, false])), Slot::Uninit],
            vec![],
        );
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
        let mut fr = Frame::bare(
            FnId(0),
            &f,
            vec![Slot::Val(packet()), Slot::Uninit, Slot::Uninit, Slot::Val(Value::int(0, IntTy::Usize))],
            vec![],
        );
        let copy_let = let_(dst, use_(copy(src)));
        let move_assign = assign(pl(moved), mov(dst));
        let self_assign = assign(pl(src), copy(src));
        for statement in [&copy_let, &move_assign, &self_assign] {
            assert!(matches!(machine.stmt(&mut fr, statement), Ok(Step::Next)));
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
        let mut fr = Frame::bare(FnId(0), &f, vec![root, Slot::Val(Value::int(0, IntTy::Usize))], vec![first.clone()]);
        let cell = pl_index(pl_field(LocalId(0), &[0]), LocalId(1));
        assert!(Machine::write_place(&mut fr, &cell, Value::Bool(false)).is_ok());
        assert_eq!(Machine::read_place(&fr, &cell).ok(), Some(Value::Bool(false)));
        assert_eq!(first.value(), Some(&Value::Struct(TypeId(0), vec![Value::Array(vec![Value::Bool(true)])])));
        assert!(std::ptr::eq(first.value().unwrap(), fr.entry[0].value().unwrap()));
    }

    #[test]
    fn malformed_projections_keep_the_same_read_and_length_errors() {
        let f = FnBuilder::new("main", "test", Ty::Unit).finish(vec![ret_unit()]);
        let mut fr = Frame::bare(
            FnId(0),
            &f,
            vec![
                Slot::Val(Value::Struct(TypeId(0), vec![Value::Array(vec![Value::Bool(true)])])),
                Slot::Val(Value::Bool(false)),
            ],
            vec![],
        );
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

#[cfg(test)]
mod projected_drop_tests {
    use crate::{Interpreter, Outcome, Value};
    use makoto_core::{FnId, IntTy, ParamMode, Program, Rvalue, Ty, TypeId};
    use makoto_validate::build::*;

    fn owned(n: i128) -> Value {
        Value::Box(Box::new(Value::Int(n, IntTy::U8)))
    }

    fn pair(b: &mut ProgramBuilder) -> TypeId {
        let ty = Ty::Box(Box::new(Ty::Int(IntTy::U8)));
        b.add_struct("main", "Pair", &[("left", ty.clone()), ("right", ty)], false)
    }

    #[test]
    fn all_nested_fields_have_the_same_release_effect_as_the_whole_root() {
        let mut b = ProgramBuilder::new("nested_field_drops");
        let inner = pair(&mut b);
        let outer = b.add_struct("main", "Outer", &[
            ("pair", Ty::Struct(inner)), ("tail", Ty::Box(Box::new(Ty::Int(IntTy::U8)))),
        ], false);
        let mut f = FnBuilder::new("main", "consume", Ty::Unit);
        let x = f.param("x", Ty::Struct(outer), ParamMode::Value);
        let flag = f.param("by_field", Ty::Bool, ParamMode::Value);
        let parts = vec![drop_(pl_field(x, &[0, 1])), drop_(pl_field(x, &[1])), drop_(pl_field(x, &[0, 0]))];
        let id = b.add_fn(f.finish(vec![if_(copy(flag), parts, vec![drop_(pl(x))]), ret_unit()]));
        let p = b.finish();
        let v = Value::Struct(outer, vec![Value::Struct(inner, vec![owned(1), owned(2)]), owned(3)]);
        for check in [true, false] {
            let interpreter = Interpreter::new(&p).unwrap().with_contract_checking(check);
            for by_field in [true, false] {
                let args = [v.clone(), Value::Bool(by_field)];
                let run = interpreter.run_function(id, &args, &[], &mut Vec::new()).unwrap();
                assert_eq!(run.outcome, Outcome::Returned(Value::Unit));
                assert!(run.conformance.is_empty(), "{:?}", run.conformance);
                assert_eq!(args[0], v);
            }
        }
    }

    fn replacement(fill: bool, finish: bool) -> (Program, FnId, Vec<Value>) {
        let mut b = ProgramBuilder::new("overwrite_field");
        let ty = pair(&mut b);
        let mut f = FnBuilder::new("main", "replace", Ty::Int(IntTy::U8));
        let input = f.param("input", Ty::Struct(ty), ParamMode::Value);
        let mut args = vec![Value::Struct(ty, vec![owned(10), owned(20)])];
        let extra = fill.then(|| {
            args.push(owned(30));
            f.param("extra", Ty::Box(Box::new(Ty::Int(IntTy::U8))), ParamMode::Value)
        });
        let v = f.local_mut("v", Ty::Struct(ty));
        let survivor = f.temp(Ty::Int(IntTy::U8));
        let left = pl_field(v, &[0]);
        let right = pl_field(v, &[1]);
        let mut body = vec![
            let_(v, use_(mov(input))),
            drop_(left.clone()),
            let_(survivor, Rvalue::Load(pl_deref(right.clone()))),
        ];
        let result = if let Some(extra) = extra {
            body.push(assign(left.clone(), mov(extra)));
            let new = f.temp(Ty::Int(IntTy::U8));
            body.push(let_(new, Rvalue::Load(pl_deref(left))));
            body.push(drop_(right));
            if finish {
                body.push(drop_(pl_field(v, &[0])));
            }
            new
        } else {
            survivor
        };
        body.push(ret(copy(result)));
        let id = b.add_fn(f.finish(body));
        (b.finish(), id, args)
    }

    #[test]
    fn a_field_can_be_replaced_and_dropped_again() {
        let (p, id, args) = replacement(true, true);
        let run = Interpreter::new(&p).unwrap().run_function(id, &args, &[], &mut Vec::new()).unwrap();
        assert_eq!(run.outcome, Outcome::Returned(Value::Int(30, IntTy::U8)));
        assert!(run.conformance.is_empty(), "{:?}", run.conformance);
    }

    #[test]
    fn missing_sibling_or_replacement_drop_still_reported() {
        for fill in [false, true] {
            let (p, id, args) = replacement(fill, false);
            assert!(Interpreter::new(&p).is_err());
            // Exercise the independent dynamic diagnostic on intentionally invalid Core.
            let run = Interpreter::unvalidated(&p).run_function(id, &args, &[], &mut Vec::new()).unwrap();
            assert_eq!(run.outcome, Outcome::Returned(Value::Int(if fill { 30 } else { 20 }, IntTy::U8)));
            assert_eq!(run.conformance.len(), 1);
            assert!(run.conformance[0].reason.contains("missing `Drop`"));
        }
    }
}
