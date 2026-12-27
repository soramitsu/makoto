//! The reference interpreter for Makoto Core (`kotowari/03-core.md` §4,
//! `kotowari/05-toolchain.md` §8).
//!
//! It executes Core exactly as specified: value semantics, frames with uninitialized and
//! moved slots, reference parameters by copy-in/copy-out (equivalent to aliasing under the
//! entry-frame invariant that whole-root exclusion establishes), statements in order, and a
//! fault — `bounds`, `overflow`, `div_zero`, `shift` or `unreachable` — reported with its
//! **originating** identity `<module>::<item>#s<site>.<class>.<n>`, unchanged through every
//! caller. Console reads consume binary bytes. Output operations append byte-exact output.
//!
//! Independently of execution it *checks* contracts dynamically — `requires` at calls,
//! `ensures` and result refinements at returns, loop invariants at every pre-head state,
//! strict decrease of loop and recursion measures, assertions, refinements at coercions —
//! with a specification evaluator over arbitrary-precision integers and sequences. A check
//! yields *holds*, *fails* (a [`CheckRecord`] in [`Run::violations`], distinct from a fault),
//! *unknown* (unbounded quantifier, resource limit; counted and listed, never treated as
//! true) or hits a *domain violation* (listed separately in [`Run::domain_violations`]).
//! Checking never changes execution: a run with contract checking enabled has the same
//! outcome and output as one without.
//!
//! Every run has deterministic step, call-depth, output and evaluation limits; exhausting
//! one is an [`Outcome::ResourceLimit`] (or an unknown check), never a hang or a stack
//! overflow. Runs execute on a dedicated thread with a large stack.

mod builtins;
pub mod candidate;
mod coverage;
mod exec;
mod layout;
mod normalization;
mod sched;
mod spec_eval;
mod value;
mod world;

pub use exec::contract_cases::{CaseStates, CheckedCases};
pub use coverage::ExecutionCoverage;
pub use normalization::{normalize_test, TestReduction};
pub use value::{arith, bitnot, cast};
pub use value::{fits, to_exec, CellId, FaultClass, OpaqueKind, SpecValue, TaskId, TreeInput, Value};
pub use world::World;

use makoto_base::{Diagnostic, Span};
use makoto_core::*;
use std::fmt;
use std::io::{Read, Write};
use std::sync::OnceLock;

/// Deterministic resource limits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    /// Executed statements, including every loop iteration.
    pub max_steps: u64,
    /// Nested calls of package-defined functions.
    pub max_call_depth: u32,
    /// Total simultaneously live call-scoped scratch bytes.
    pub max_workspace_bytes: u64,
    /// Bytes of console output.
    pub max_output_bytes: u64,
    /// Evaluation steps (nodes and quantifier instances) for one check.
    pub max_spec_steps: u64,
    /// Nested spec-function calls within one check.
    pub max_spec_depth: u32,
    /// Records kept in each of the violation, unknown and domain-violation lists of a run;
    /// further records are only counted ([`Run::dropped_records`]).
    pub max_records: usize,
}

impl Default for Limits {
    fn default() -> Self {
        Limits {
            max_steps: 10_000_000,
            max_call_depth: 2_000,
            max_output_bytes: 64 << 20,
            max_workspace_bytes: 2 << 20,
            max_spec_steps: 2_000_000,
            max_spec_depth: 1_000,
            max_records: 1_000,
        }
    }
}

/// Where a check is raised: a statement site, a declaration, or the entry of a function run
/// directly by the harness (not an obligation of the program).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum CheckLoc {
    Site(Site),
    Decl,
    Entry,
}

/// The obligation classes that runtime checks correspond to (`kotowari/04-verification.md`
/// §1.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CheckClass {
    Precondition,
    Postcondition,
    InvariantEntry,
    InvariantPreserved,
    Refinement,
    Assert,
    Lemma,
    Termination,
    Example,
}

impl CheckClass {
    pub fn name(self) -> &'static str {
        match self {
            CheckClass::Precondition => "precondition",
            CheckClass::Postcondition => "postcondition",
            CheckClass::InvariantEntry => "invariant_entry",
            CheckClass::InvariantPreserved => "invariant_preserved",
            CheckClass::Refinement => "refinement",
            CheckClass::Assert => "assert",
            CheckClass::Lemma => "lemma",
            CheckClass::Termination => "termination",
            CheckClass::Example => "example",
        }
    }
}

/// The identity of a runtime check. For `Site` and `Decl` it renders as the identity of the
/// corresponding obligation, `<module>::<item>#s<site>.<class>.<n>` or `…#d.<class>.<n>`;
/// for `Entry` (a precondition checked by the harness when it calls a function directly) as
/// `…#entry.<class>.<n>`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct CheckId {
    pub item: QName,
    pub loc: CheckLoc,
    pub class: CheckClass,
    pub ordinal: u32,
}

impl fmt::Display for CheckId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.loc {
            CheckLoc::Site(s) => write!(f, "{}#s{}.{}.{}", self.item, s.0, self.class.name(), self.ordinal),
            CheckLoc::Decl => write!(f, "{}#d.{}.{}", self.item, self.class.name(), self.ordinal),
            CheckLoc::Entry => write!(f, "{}#entry.{}.{}", self.item, self.class.name(), self.ordinal),
        }
    }
}

/// The verdict of one check.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    Holds,
    Fails,
    /// Not checkable here: unbounded quantifier, unknown ghost value, resource limit.
    Unknown(String),
    /// The checked expression applied an operation outside its domain.
    IllDefined(String),
}

/// One recorded check.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckRecord {
    pub id: CheckId,
    pub span: Span,
    pub verdict: Verdict,
}

/// A specification operation applied outside its domain (`kotowari/02-specification.md` §5)
/// while evaluating a check or a ghost value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DomainViolation {
    /// The item and location whose evaluation reached it.
    pub item: QName,
    pub loc: CheckLoc,
    /// The check being evaluated, if any (a ghost `let` has none).
    pub check: Option<CheckId>,
    /// The offending node.
    pub span: Span,
    pub reason: String,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CheckStats {
    pub held: u64,
    pub failed: u64,
    pub unknown: u64,
    pub ill_defined: u64,
    /// Ghost `if`/`match` statements not entered because their condition was unknown.
    pub unexplored_ghost_branches: u64,
}

/// An executable fault, with the identity of the obligation that rules it out.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Fault {
    /// The item containing the faulting statement (not the outermost caller).
    pub item: QName,
    pub site: Site,
    pub class: FaultClass,
    pub ordinal: u32,
    pub span: Span,
}

impl Fault {
    /// `<module>::<item>#s<site>.<class>.<n>`.
    pub fn id(&self) -> String {
        format!("{}#s{}.{}.{}", self.item, self.site.0, self.class.name(), self.ordinal)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResourceLimit {
    Steps(u64),
    CallDepth(u32),
    Workspace(u64),
    Output(u64),
}

impl fmt::Display for ResourceLimit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ResourceLimit::Steps(n) => write!(f, "resource limit: more than {n} execution steps"),
            ResourceLimit::CallDepth(n) => write!(f, "resource limit: call depth above {n}"),
            ResourceLimit::Workspace(n) => write!(f, "resource limit: more than {n} live scratch bytes"),
            ResourceLimit::Output(n) => write!(f, "resource limit: more than {n} bytes of output"),
        }
    }
}

/// How an execution ended.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    Returned(Value),
    Fault(Fault),
    ResourceLimit(ResourceLimit),
    /// [0.2] The run reached no verdict (ch. 05 §11.8): a deadlock (no runnable task while
    /// the entry task is blocked), an exhausted world sequence, or an intrinsic called outside
    /// its precondition. Never a fault.
    Inconclusive(String),
}

/// [0.2] Allocation failure injection (D-173, ch. 05 §11.3). Allocations are numbered from
/// 0 in execution order across all tasks: every `vec_try_reserve` that must grow the
/// capacity, every `box_try_new` and `shared_try_new`, and every `Spawn`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum AllocFailure {
    /// Every allocation succeeds.
    #[default]
    Never,
    /// Allocation number `n` fails (`--alloc-fail-at n`).
    At(u64),
    /// Allocations fail pseudo-randomly, one in four, from this seed (`--alloc-fail-seed`).
    Seed(u64),
}

/// [0.2] The inputs of an execution beyond its console (ch. 05 §11.3).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct RunOptions {
    /// `--sched-seed`: fixes the order in which tasks run.
    pub sched_seed: u64,
    pub alloc_failure: AllocFailure,
    /// `--world`: the answers of the `time`, `rand` and `env` host operations.
    pub world: World,
}

/// [0.2] A conformance violation (ch. 05 §11.8): the Core program broke a rule that the
/// front end guarantees, such as dropping a linear value or leaving one unconsumed at a
/// `Return`. A toolchain bug, not a property of the source program.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConformanceViolation {
    pub item: QName,
    pub site: Option<Site>,
    pub span: Span,
    pub reason: String,
}

/// The observations of one execution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Run {
    pub outcome: Outcome,
    /// The bytes written by console intrinsics (also written to the caller's sink).
    pub output: Vec<u8>,
    /// [0.2] The bytes written by `eprint_bytes`.
    pub stderr: Vec<u8>,
    /// Checks that failed, in the order they were made.
    pub violations: Vec<CheckRecord>,
    /// Checks whose result was unknown.
    pub unknown: Vec<CheckRecord>,
    pub domain_violations: Vec<DomainViolation>,
    /// [0.2] Conformance violations (linearity and drops), in the order found.
    pub conformance: Vec<ConformanceViolation>,
    pub stats: CheckStats,
    /// Records beyond [`Limits::max_records`], counted but not kept.
    pub dropped_records: u64,
    pub steps: u64,
    /// After a normal return of a directly run function: the final value of each `&mut`
    /// parameter (`None` for the other parameters).
    pub referents: Vec<Option<Value>>,
    /// [0.2] Allocations attempted (the indices `--alloc-fail-at` can name are `0..n`).
    pub allocations: u64,
    /// [0.2] Tasks spawned.
    pub tasks_spawned: u64,
}

impl Run {
    /// No failed check and no domain violation (unknown checks are allowed).
    pub fn contracts_ok(&self) -> bool {
        self.violations.is_empty() && self.domain_violations.is_empty() && self.stats.failed == 0 && self.stats.ill_defined == 0
    }
}

/// A run of the entry point.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EntryRun {
    pub run: Run,
    /// 0 for a unit result, the byte for a `u8` result; `None` unless the entry returned.
    pub exit_status: Option<u8>,
}

/// A redundant self-check of the front end's constant evaluation. Constants raise no
/// obligation (`makoto_core::ConstDef`): the front end rejects a constant that violates its
/// type at compile time, so every entry of `inconsistencies` is a toolchain bug.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ConstantsReport {
    pub inconsistencies: Vec<ConstantInconsistency>,
    /// Constants whose check could not be decided here, with the reason.
    pub undecided: Vec<(QName, String)>,
    /// Refinement predicates evaluated at `Coerce` leaves.
    pub predicates_checked: u64,
}

impl ConstantsReport {
    pub fn ok(&self) -> bool {
        self.inconsistencies.is_empty()
    }
}

/// A constant whose recorded value violates its declared type.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConstantInconsistency {
    pub constant: QName,
    pub span: Span,
    /// Starts with "front end admitted a constant that violates its type".
    pub reason: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TestReport {
    pub func: FnId,
    pub name: QName,
    pub run: Run,
}

impl TestReport {
    /// Returned normally with no failed check, no domain violation and no conformance
    /// violation.
    pub fn passed(&self) -> bool {
        matches!(self.run.outcome, Outcome::Returned(_)) && self.run.contracts_ok() && self.run.conformance.is_empty()
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TestsReport {
    pub constants: ConstantsReport,
    pub tests: Vec<TestReport>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExampleDifference {
    /// `None` for the return value, otherwise the index of a mutable parameter.
    pub parameter: Option<usize>,
    pub stated: SpecValue,
    pub observed: Option<SpecValue>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExampleReport {
    /// Evaluated entry arguments in parameter order, including ghost values.
    /// Empty when evaluation of the example failed before execution.
    pub inputs: Vec<SpecValue>,
    pub index: usize,
    pub name: QName,
    /// The `example` obligations evaluated on the stated values, in order
    /// (`kotowari/04-verification.md` §2.10): (1) well-formedness of the entry tuple and the
    /// stated outcome, (2) each `requires` clause, (3) the conjunction of the `ensures`
    /// clauses — expected true for `==`, false for `!=`.
    pub checks: Vec<CheckRecord>,
    /// The callee run on the example's arguments in fresh storage, its own checks (the
    /// actual outcome against the contract at its returns) included. `None` when the
    /// arguments are not executable values of the parameter types.
    pub run: Option<Run>,
    /// For a positive example: whether the actual outcome (result and final `&mut`
    /// referents) equals the stated one. The contract may admit several outcomes, so a
    /// difference is not a failure.
    pub stated_outcome_matches: Option<bool>,
    /// First difference on a normal return, for reporting without evaluating the example again.
    pub difference: Option<ExampleDifference>,
    pub domain_violations: Vec<DomainViolation>,
}

impl ExampleReport {
    /// Every example check holds, and the callee returned normally with no failed check.
    pub fn passed(&self) -> bool {
        self.checks.iter().all(|c| c.verdict == Verdict::Holds)
            && self.domain_violations.is_empty()
            && self.run.as_ref().is_some_and(|r| matches!(r.outcome, Outcome::Returned(_)) && r.contracts_ok() && r.conformance.is_empty())
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExamplesReport {
    pub constants: ConstantsReport,
    pub examples: Vec<ExampleReport>,
}

/// Misuse of the interpreter (never a property of the interpreted program's execution).
#[derive(Debug)]
pub enum Error {
    /// The program is not well-formed Core.
    IllFormed(Vec<Diagnostic>),
    NoEntry,
    NoSuchFunction(FnId),
    /// The arguments do not fit the parameters.
    BadArguments(String),
    /// A console input or output operation failed.
    Io(std::io::Error),
    /// A bug in the interpreter, or the interpreter thread could not be started.
    Internal(String),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::IllFormed(ds) => {
                write!(f, "the program is not well-formed Core ({} diagnostics)", ds.len())?;
                for d in ds.iter().take(5) {
                    write!(f, "\n  {}: {}", d.code, d.message)?;
                }
                Ok(())
            }
            Error::NoEntry => write!(f, "the program has no entry point"),
            Error::NoSuchFunction(id) => write!(f, "no function #{}", id.0),
            Error::BadArguments(m) => write!(f, "bad arguments: {m}"),
            Error::Io(e) => write!(f, "console I/O: {e}"),
            Error::Internal(m) => write!(f, "internal interpreter error: {m}"),
        }
    }
}

impl std::error::Error for Error {}

/// The interpreter for one validated program.
pub struct Interpreter<'p> {
    program: &'p Program,
    limits: Limits,
    explicit_call_depth: bool,
    check_contracts: bool,
    constants: OnceLock<ConstantsReport>,
    coverage: Option<ExecutionCoverage>,
    options: RunOptions,
}

/// The statement machine uses heap frames. Recursive specification evaluation
/// still uses the Rust stack and is guarded by the spec depth limit.
const STACK_BYTES: usize = 1 << 30;

fn on_big_stack<T: Send>(f: impl FnOnce() -> T + Send) -> Result<T, Error> {
    std::thread::scope(|s| {
        let handle = std::thread::Builder::new()
            .name("makoto-interp".into())
            .stack_size(STACK_BYTES)
            .spawn_scoped(s, f)
            .map_err(|e| Error::Internal(format!("cannot start the interpreter thread: {e}")))?;
        handle.join().map_err(|panic| {
            let msg = panic
                .downcast_ref::<String>()
                .cloned()
                .or_else(|| panic.downcast_ref::<&str>().map(|s| s.to_string()))
                .unwrap_or_else(|| "unknown panic".into());
            Error::Internal(format!("the interpreter panicked: {msg}"))
        })
    })
}

impl<'p> Interpreter<'p> {
    /// Validates the program (`makoto_validate::validate_partial`: the entry point may be
    /// absent when only functions, tests or examples are run).
    pub fn new(program: &'p Program) -> Result<Self, Error> {
        makoto_validate::validate_partial(program).map_err(Error::IllFormed)?;
        Ok(Self::unvalidated(program))
    }

    /// An interpreter for a program that has not been validated here. Executing Core that is
    /// not well formed can end in [`Error::Internal`].
    pub(crate) fn unvalidated(program: &'p Program) -> Self {
        Interpreter {
            program,
            limits: Limits::default(),
            explicit_call_depth: false,
            check_contracts: true,
            constants: OnceLock::new(),
            coverage: None,
            options: RunOptions::default(),
        }
    }

    /// [0.2] The scheduler seed, allocation failure injection and world of every run.
    pub fn with_run_options(mut self, options: RunOptions) -> Self {
        self.options = options;
        self
    }

    /// [0.2] `--sched-seed S`.
    pub fn with_sched_seed(mut self, seed: u64) -> Self {
        self.options.sched_seed = seed;
        self
    }

    /// [0.2] `--alloc-fail-at N` / `--alloc-fail-seed S`.
    pub fn with_alloc_failure(mut self, failure: AllocFailure) -> Self {
        self.options.alloc_failure = failure;
        self
    }

    /// [0.2] `--world FILE`, parsed with [`World::from_json`].
    pub fn with_world(mut self, world: World) -> Self {
        self.options.world = world;
        self
    }

    /// Explicit depth limits count every logical call, including borrowed
    /// child folds. Without this override, direct child folds reuse the
    /// current frame and are bounded by the input tree and step budget.
    pub fn with_limits(mut self, limits: Limits) -> Self {
        self.explicit_call_depth = true;
        if self.limits != limits {
            // A refinement check can be undecided under one budget and finish under another.
            self.constants.take();
            self.limits = limits;
        }
        self
    }

    /// Enable (default) or disable dynamic contract checking. Execution is the same either
    /// way.
    pub fn with_contract_checking(mut self, on: bool) -> Self {
        self.check_contracts = on;
        self
    }

    pub fn program(&self) -> &'p Program {
        self.program
    }

    /// Start recording reached executable source spans across subsequent runs.
    pub fn with_coverage(mut self) -> Self {
        self.coverage = Some(ExecutionCoverage::new(self.program));
        self
    }

    /// The accumulated span coverage, when recording was enabled.
    pub fn coverage(&self) -> Option<&ExecutionCoverage> {
        self.coverage.as_ref()
    }

    fn machine(&self) -> exec::Machine<'_> {
        let mut machine = exec::Machine::with_options(self.program, self.limits, self.check_contracts, self.coverage(), &self.options);
        machine.explicit_call_depth = self.explicit_call_depth;
        machine
    }

    /// Execute the entry point with empty input and write its completed output to `sink`.
    /// Use [`Self::run_entry_with_io`] for a live stream and incremental output.
    pub fn run_entry(&self, sink: &mut dyn Write) -> Result<EntryRun, Error> {
        let entry = self.program.entry.ok_or(Error::NoEntry)?;
        let run = on_big_stack(move || self.machine().run_function(entry, Vec::new(), false))??;
        sink.write_all(&run.output).map_err(Error::Io)?;
        Ok(Self::entry_result(run))
    }

    /// Run with a live binary source. Each read requests one byte. Output streams to
    /// the caller as it is produced, flushes at each newline operation and remains
    /// available in the bounded run transcript. A host I/O error aborts the run.
    pub fn run_entry_with_io(
        &self,
        input: &mut (dyn Read + Send),
        output: &mut (dyn Write + Send),
    ) -> Result<EntryRun, Error> {
        let entry = self.program.entry.ok_or(Error::NoEntry)?;
        let run = on_big_stack(move || self.machine().with_io(input, output).run_function(entry, Vec::new(), false))??;
        Ok(Self::entry_result(run))
    }

    /// [`Self::run_entry_with_io`] with a live error stream for `eprint_bytes`.
    pub fn run_entry_with_streams(
        &self,
        input: &mut (dyn Read + Send),
        output: &mut (dyn Write + Send),
        error: &mut (dyn Write + Send),
    ) -> Result<EntryRun, Error> {
        let entry = self.program.entry.ok_or(Error::NoEntry)?;
        let run = on_big_stack(move || {
            self.machine().with_io(input, output).with_error_stream(error).run_function(entry, Vec::new(), false)
        })??;
        Ok(Self::entry_result(run))
    }

    fn entry_result(run: Run) -> EntryRun {
        let exit_status = match &run.outcome {
            Outcome::Returned(Value::Unit) => Some(0),
            Outcome::Returned(Value::Int(b, IntTy::U8)) => Some(*b as u8),
            _ => None,
        };
        EntryRun { run, exit_status }
    }

    /// Execute function `f` on `args` (one per non-ghost parameter, in order; for a reference
    /// parameter the referent's initial value, for a slice parameter an array) and
    /// `ghost_args` (one per ghost parameter). Its `requires` clauses are checked at entry
    /// with identities `…#entry.<class>.<n>`.
    pub fn run_function(&self, f: FnId, args: &[Value], ghost_args: &[SpecValue], sink: &mut dyn Write) -> Result<Run, Error> {
        let slots = exec::bind_arguments(self.program, f, args, ghost_args)?;
        let run = on_big_stack(move || self.machine().run_function(f, slots, true))??;
        sink.write_all(&run.output).map_err(Error::Io)?;
        Ok(run)
    }

    /// [`Self::run_function`] for many inputs `(args, ghost_args)` on one interpreter thread,
    /// each in fresh storage. Output is not written anywhere but kept in each [`Run`].
    pub fn run_function_batch(&self, f: FnId, inputs: &[(Vec<Value>, Vec<SpecValue>)]) -> Result<Vec<Run>, Error> {
        let mut bound = Vec::with_capacity(inputs.len());
        for (args, ghost) in inputs {
            bound.push(exec::bind_arguments(self.program, f, args, ghost)?);
        }
        on_big_stack(move || {
            bound
                .into_iter()
                .map(|slots| self.machine().run_function(f, slots, true))
                .collect::<Result<Vec<Run>, Error>>()
        })?
    }

    /// Drive a function with adaptive inputs on one interpreter thread. Each
    /// call has fresh machine state and the same entry checks as run_function.
    /// The driver can inspect a result before choosing the next arguments.
    pub fn with_function_runner<T: Send>(
        &self,
        f: FnId,
        driver: impl FnOnce(&dyn Fn(&[Value]) -> Result<Run, Error>) -> T + Send,
    ) -> Result<T, Error> {
        on_big_stack(move || {
            driver(&|args| {
                let slots = exec::bind_arguments(self.program, f, args, &[])?;
                self.machine().run_function(f, slots, true)
            })
        })
    }

    /// Like [`Self::with_function_runner`], with opt-in feedback for adaptive
    /// probes. Each call also returns the operand ordering (left versus right)
    /// of the first 32 executed `==` or `!=` operations on machine integers up
    /// to 64 bits. This can reveal branching behavior beyond the return value.
    pub fn with_comparison_runner<T: Send>(
        &self,
        f: FnId,
        driver: impl FnOnce(&dyn Fn(&[Value]) -> Result<(Run, Vec<std::cmp::Ordering>), Error>) -> T + Send,
    ) -> Result<T, Error> {
        on_big_stack(move || {
            driver(&|args| {
                let slots = exec::bind_arguments(self.program, f, args, &[])?;
                let mut orders = Vec::new();
                let mut machine = self.machine();
                machine.comparisons = Some(&mut orders);
                let run = machine.run_function(f, slots, true)?;
                Ok((run, orders))
            })
        })
    }

    /// Explore allocation outcomes on a single interpreter thread. Each
    /// run starts a fresh machine. The sorted zero-based indices override
    /// the configured allocator. All other oracle queries succeed.
    pub fn with_allocation_runner<T: Send>(
        &self,
        driver: impl FnOnce(&dyn Fn(FnId, &[Value], &[u64]) -> Result<Run, Error>) -> T + Send,
    ) -> Result<T, Error> {
        on_big_stack(move || {
            driver(&|id, args, failures| {
                if !failures.is_sorted() {
                    return Err(Error::Internal("allocation failure indices must be sorted".into()));
                }
                let slots = exec::bind_arguments(self.program, id, args, &[])?;
                let mut machine = self.machine();
                machine.failure_positions = Some(failures);
                machine.run_function(id, slots, true)
            })
        })
    }

    /// Re-check every constant's value against its declared type. The report is cached until
    /// the limits change. A failure indicates an internal inconsistency of the toolchain.
    pub fn check_constants(&self) -> Result<ConstantsReport, Error> {
        if let Some(r) = self.constants.get() {
            return Ok(r.clone());
        }
        let p = self.program;
        let limits = self.limits;
        let report = on_big_stack(move || exec::check_constants(p, limits))?;
        Ok(self.constants.get_or_init(|| report).clone())
    }

    /// Run every `#[test]` function, in program order, after checking the constants.
    pub fn run_tests(&self, sink: &mut dyn Write) -> Result<TestsReport, Error> {
        let constants = self.check_constants()?;
        let mut tests = Vec::new();
        for (i, f) in self.program.fns.iter().enumerate() {
            if !f.test {
                continue;
            }
            let id = FnId(i as u32);
            let run = on_big_stack(move || self.machine().run_function(id, Vec::new(), false))??;
            sink.write_all(&run.output).map_err(Error::Io)?;
            tests.push(TestReport { func: id, name: f.name.clone(), run });
        }
        Ok(TestsReport { constants, tests })
    }

    /// Check every `example` (`kotowari/02-specification.md` §10.2, `kotowari/05-toolchain.md`
    /// §8), after checking the constants.
    pub fn run_examples(&self, sink: &mut dyn Write) -> Result<ExamplesReport, Error> {
        let constants = self.check_constants()?;
        let mut examples = Vec::new();
        for i in 0..self.program.examples.len() {
            let report = on_big_stack(move || self.machine().run_example(i))??;
            if let Some(run) = &report.run {
                sink.write_all(&run.output).map_err(Error::Io)?;
            }
            examples.push(report);
        }
        Ok(ExamplesReport { constants, examples })
    }
}

#[cfg(test)]
mod execution_tests;
#[cfg(test)]
mod tests_02;
