//! Per-root records of work a build actually attempted. History is advisory. It never
//! supplies inputs to the compiler, the witness checker, or release verification.
use crate::approval::Operation;
use crate::commands::{Ctx, FAILURE, SUCCESS, USAGE};
use crate::package::graph::Graph;
use crate::package::plan::{HostInputs, NativeTools, PlanInputs, PlanRecord};
use crate::package::Package;
use crate::proof_profile::Profile;
use crate::report::{Format, Reporter};
use crate::witness_cache::{CacheStatus, WitnessRun};
use makoto_base::{digest, Diagnostic, Digest, DigestKind, SourceMap, Span};
use serde::{Deserialize, Serialize};
use serde_json::json;
use std::collections::BTreeMap;
#[cfg(test)]
use std::fs;
use std::io;
use std::path::{Path, PathBuf};

const FILE: &str = "build-history-v1.json";
mod storage;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub(crate) enum Step {
    Check,
    Goals,
    Search,
    Replay,
    Native,
    Policy,
    Publish,
}

impl Step {
    const ALL: [Step; 7] = [
        Self::Check,
        Self::Goals,
        Self::Search,
        Self::Replay,
        Self::Native,
        Self::Policy,
        Self::Publish,
    ];

    pub(crate) fn name(self) -> &'static str {
        match self {
            Self::Check => "check",
            Self::Goals => "goals",
            Self::Search => "search",
            Self::Replay => "replay",
            Self::Native => "native",
            Self::Policy => "policy",
            Self::Publish => "publish",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
enum Mode {
    Build,
    Release,
}

impl Mode {
    fn name(self) -> &'static str {
        match self {
            Mode::Build => "build",
            Mode::Release => "release",
        }
    }
}

#[derive(Default, Serialize, Deserialize)]
struct Inputs {
    // Some means we saw the whole snapshot and can distinguish deletion from partial execution.
    files: Option<BTreeMap<String, Digest>>,
    values: BTreeMap<String, (Step, Option<Digest>)>,
}

#[derive(Default, Serialize, Deserialize)]
struct Baseline {
    inputs: Inputs,
    store: Option<PathBuf>,
    available: BTreeMap<String, Digest>,
    /// The complete plan of this successful build, so that `--expect-plan` can name what
    /// changed since the approved plan ran here.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    plan: Option<PlanRecord>,
}

#[derive(Debug, Serialize, Deserialize)]
struct Change {
    input: String,
    old: Option<Digest>,
    new: Option<Digest>,
    first_affected_step: Step,
}

impl Inputs {
    fn changes(&self, previous: &Inputs) -> Vec<Change> {
        let mut changes = Vec::new();
        if let (Some(old), Some(new)) = (&previous.files, &self.files) {
            crate::package::plan::visit_inputs(old, new, |name, before, after| {
                if before != after {
                    changes.push(Change {
                        input: name.to_owned(),
                        old: before.copied(),
                        new: after.copied(),
                        first_affected_step: if name.starts_with("proofs/")
                            || name.contains("/proofs/")
                        {
                            Step::Search
                        } else {
                            Step::Check
                        },
                    });
                }
            });
        }
        // Only compare runtime inputs observed in this attempt. For example, a package
        // that failed to parse never selected a system linker.
        for (name, (step, new)) in &self.values {
            let old = previous.values.get(name).and_then(|(_, d)| *d);
            if old != *new {
                changes.push(Change {
                    input: name.clone(),
                    old,
                    new: *new,
                    first_affected_step: *step,
                });
            }
        }
        changes.sort_by(|a, b| {
            (a.first_affected_step, &a.input).cmp(&(b.first_affected_step, &b.input))
        });
        changes
    }
}

#[derive(Default, Serialize, Deserialize)]
struct ProofWork {
    searches: usize,
    replays: usize,
    hits: usize,
    misses: usize,
    rejected: usize,
    disabled: usize,
    unavailable: usize,
    evicted: Vec<String>,
}

struct Observation {
    key: Digest,
    missing: bool,
    available: bool,
}

pub(crate) struct Execution {
    root: String,
    mode: Mode,
    plan: Option<Digest>,
    record: Option<PlanRecord>,
    host_needs: makoto_cgen::HostNeeds,
    replaced: Vec<String>,
    steps: Vec<Step>,
    inputs: Inputs,
    lean_attempted: bool,
    work: Option<ProofWork>,
    store: Option<PathBuf>,
    observations: BTreeMap<String, Observation>,
}

#[derive(Serialize, Deserialize)]
struct Attempt {
    root: String,
    mode: Mode,
    exit_code: i32,
    plan: Option<Digest>,
    /// `NAME=DIRECTORY` for each local replacement. A replaced attempt is explained like
    /// any other but never becomes a comparison baseline.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    replaced: Vec<String>,
    steps: Vec<Step>,
    compared: bool,
    changes: Vec<Change>,
    lean_attempted: bool,
    work: Option<ProofWork>,
}

#[derive(Default, Serialize, Deserialize)]
struct History {
    // An unsuccessful attempt remains explainable without displacing the last successful
    // comparison point. Build and release have different inputs and baselines.
    baselines: BTreeMap<Mode, Baseline>,
    latest: Option<Attempt>,
}

impl Execution {
    fn new(root: &Path, release: bool) -> Self {
        Self {
            root: root
                .file_name()
                .unwrap_or_default()
                .to_string_lossy()
                .into_owned(),
            mode: if release { Mode::Release } else { Mode::Build },
            plan: None,
            record: None,
            host_needs: makoto_cgen::HostNeeds::default(),
            replaced: Vec::new(),
            steps: vec![Step::Check],
            inputs: Inputs::default(),
            lean_attempted: false,
            work: None,
            store: None,
            observations: BTreeMap::new(),
        }
    }

    pub(crate) fn record<T>(
        ctx: &Ctx,
        release: bool,
        build: impl FnOnce(&mut Self) -> Result<T, i32>,
    ) -> Result<T, i32> {
        let mut execution = Self::new(&ctx.root, release);
        let result = build(&mut execution);
        let exit_code = result.as_ref().err().copied().unwrap_or(SUCCESS);
        let mut event = json!({
            "root": execution.root, "operation": execution.mode, "plan_digest": execution.plan,
            "exit_code": exit_code, "recorded": false, "replaced": execution.replaced,
        });
        if ctx.root.is_dir() {
            match persist(
                &ctx.root,
                execution,
                exit_code,
                ctx.reporter,
            ) {
                Ok(()) => event["recorded"] = true.into(),
                Err(e) => ctx.reporter.diagnostic(
                    &Diagnostic::warning(
                        crate::codes::IO,
                        Span::DUMMY,
                        format!("could not record build history: {e}"),
                    ),
                    &SourceMap::new(),
                ),
            }
        }
        ctx.reporter.record("build-history", event);
        result
    }

    pub(crate) fn build(ctx: &Ctx, run: impl FnOnce(&mut Self) -> i32) -> i32 {
        Self::record(ctx, false, |h| match run(h) {
            SUCCESS => Ok(()),
            code => Err(code),
        })
        .err()
        .unwrap_or(SUCCESS)
    }

    pub(crate) fn enter(&mut self, step: Step) {
        if self.steps.last() != Some(&step) {
            self.steps.push(step);
        }
    }

    fn input(&mut self, name: &str, step: Step, value: Digest) {
        self.inputs
            .values
            .insert(name.to_owned(), (step, Some(value)));
    }

    /// Record the inputs of the graph the compiler is about to consume, including when the
    /// plan gate or the front end subsequently refuses it.
    fn observe(&mut self, graph: &Graph, inputs: &PlanInputs, op: Operation) {
        self.root = graph.root.clone();
        self.replaced = graph
            .replaced
            .iter()
            .map(|r| format!("{}={}", r.package, r.directory.display()))
            .collect();
        let record = inputs.record(op.release, op.profile, op.locked);
        self.plan = Some(record.digest());
        self.record = Some(record);
        self.host_needs = inputs.host_needs();
        self.input(
            "Makoto toolchain",
            Step::Check,
            crate::identity::build_digest(),
        );
        let profile = op.profile.unwrap_or(inputs.profile).as_str();
        self.input(
            "proof profile",
            Step::Goals,
            digest(DigestKind::Tool, profile.as_bytes()),
        );
        // Unlocked builds write a lock. Its output must not invalidate the next run.
        self.input(
            "locked mode",
            Step::Goals,
            digest(DigestKind::Source, &[u8::from(op.locked)]),
        );
        if op.locked {
            self.inputs
                .values
                .insert("Kamotsu.lock".into(), (Step::Goals, inputs.lock));
        }
    }

    /// Load the root for this build or release with the replacements and plan approval of
    /// `ctx.request`. The plan gate inspects the same discovered graph whose inputs this
    /// execution records, before the compiler consumes it.
    pub(crate) fn load(
        &mut self,
        ctx: &Ctx,
        requested: Option<Profile>,
        locked: bool,
    ) -> Option<Package> {
        let op = match self.mode {
            Mode::Release => Operation::release(requested, locked),
            Mode::Build => Operation::build(),
        };
        if self.mode == Mode::Release && !ctx.request.replace.is_empty() {
            // The command line refuses this first; a release is never built from a
            // replaced graph.
            ctx.reporter.diagnostic(
                &Diagnostic::error(
                    crate::codes::REPLACEMENT,
                    Span::DUMMY,
                    "--replace cannot be used with a release: a replaced plan is never published or locked",
                ),
                &SourceMap::new(),
            );
            return None;
        }
        let mut reached = false;
        let result = crate::package::load_planned(&ctx.root, &ctx.request.replace, |graph| {
            reached = true;
            let inputs = PlanInputs::from_graph(graph);
            self.observe(graph, &inputs, op);
            let approved = ctx.request.expect.as_ref().map(|_| crate::approval::gate(ctx, op, &inputs));
            // Retain the complete snapshot even when the plan gate refused it.
            self.inputs.files = Some(inputs.files);
            match approved {
                Some(Ok(record)) => self.record = Some(record),
                Some(Err(())) => {
                    // Refused before the front end: no step of this attempt ran.
                    self.steps.clear();
                    return Err(());
                }
                None => {}
            }
            Ok(())
        });
        ctx.report_planned(result, reached)
    }

    pub(crate) fn lean_attempt(&mut self) {
        self.lean_attempted = true;
    }

    pub(crate) fn base(&mut self, digest: Digest) {
        self.input("regenerated proof base", Step::Search, digest);
    }

    pub(crate) fn recipe(&mut self, recipe: &makoto_cgen::Recipe) {
        if let Some(mut record) = self.record.take() {
            // An approved plan already bound the host libraries and the host runtime's
            // headers of a checked build. A run without approval records them, so that
            // its history names the same identity `plan` prints for the build.
            let mut native = NativeTools::measured(recipe);
            if let Some(approved) = record.native.take() {
                native.host_libraries = approved.host_libraries;
                native.host_runtime = approved.host_runtime;
            }
            let mut complete = true;
            if native.host_runtime.is_none() && record.links_host_libraries() && !self.host_needs.is_empty() {
                match crate::native::planned_libraries(record.release(), record.bound_needs(self.host_needs)).and_then(|measured| HostInputs::measured(&measured)) {
                    Ok(host) => native.bind_host(host),
                    // The sources name a library that cannot be measured here, and the
                    // program built without it. A record that omits what the sources
                    // require is not the plan of this build, so the run keeps no record.
                    Err(_) => complete = false,
                }
            }
            if complete {
                record.native = Some(native);
                self.record = Some(record);
            }
        }
        self.input("native recipe", Step::Native, recipe.digest());
        let tools = recipe.tools();
        self.input("compiler", Step::Native, tools.cc.digest);
        self.input("linker", Step::Native, tools.linker.digest);
        self.input("SDK", Step::Native, tools.sdk.digest);
        self.input("native import inspector", Step::Native, tools.inspector);
    }

    pub(crate) fn generated_c(&mut self, digest: Digest) {
        self.input("generated C", Step::Native, digest);
    }

    pub(crate) fn witnesses(&mut self, run: &WitnessRun) {
        self.store = run.directory.clone();
        let work = self.work.get_or_insert_with(ProofWork::default);
        for (id, goal) in &run.goals {
            work.searches += usize::from(goal.searched);
            work.replays += goal.replays;
            match goal.status {
                CacheStatus::Hit => work.hits += 1,
                CacheStatus::Miss => work.misses += 1,
                CacheStatus::Rejected => work.rejected += 1,
                CacheStatus::Disabled => work.disabled += 1,
                CacheStatus::Unavailable => work.unavailable += 1,
            }
            self.observations.insert(
                id.clone(),
                Observation {
                    key: goal.key,
                    available: goal.stored || matches!(goal.status, CacheStatus::Hit),
                    missing: matches!(goal.status, CacheStatus::Miss),
                },
            );
        }
    }

    fn finish(mut self, history: &mut History, exit_code: i32) {
        let previous = history.baselines.get(&self.mode);
        let changes = previous
            .map(|p| self.inputs.changes(&p.inputs))
            .unwrap_or_default();
        if let (Some(work), Some(previous)) = (&mut self.work, previous) {
            if self.store.is_some() && self.store == previous.store {
                work.evicted = self
                    .observations
                    .iter()
                    .filter_map(|(id, latest)| {
                        (latest.missing && previous.available.get(id) == Some(&latest.key))
                            .then(|| id.clone())
                    })
                    .collect();
            }
        }
        let replaced = !self.replaced.is_empty();
        history.latest = Some(Attempt {
            root: self.root,
            mode: self.mode,
            exit_code,
            plan: self.plan,
            replaced: self.replaced,
            steps: self.steps,
            compared: previous.is_some(),
            changes,
            lean_attempted: self.lean_attempted,
            work: self.work,
        });
        // A replaced run used sources no lock or manifest selects. The next ordinary build
        // still compares with the last ordinary success of its kind.
        if exit_code == SUCCESS && !replaced {
            let available = self
                .observations
                .into_iter()
                .filter(|(_, v)| v.available)
                .map(|(id, v)| (id, v.key))
                .collect();
            history.baselines.insert(
                self.mode,
                Baseline {
                    inputs: self.inputs,
                    store: self.store,
                    available,
                    plan: self.record,
                },
            );
        }
    }
}

fn read(root: &Path) -> io::Result<History> {
    storage::Store::open(root, false)?.read()
}

fn persist(
    root: &Path,
    execution: Execution,
    exit_code: i32,
    reporter: &Reporter,
) -> io::Result<()> {
    let store = storage::Store::open(root, true)?;
    // A short per-root lock covers the baseline comparison and atomic publication.
    // Build execution and readers do not hold this lock.
    let _lock = store.lock()?;
    let mut history = match store.read() {
        Ok(h) => h,
        Err(e) if e.kind() == io::ErrorKind::NotFound => History::default(),
        Err(e) if e.kind() == io::ErrorKind::InvalidData => {
            reporter.diagnostic(
                &Diagnostic::warning(
                    crate::codes::IO,
                    Span::DUMMY,
                    format!(
                        "starting a new build history because {} is unreadable: {e}",
                        crate::target_dir(root).join("kamotsu").join(FILE).display()
                    ),
                ),
                &SourceMap::new(),
            );
            History::default()
        }
        Err(e) => return Err(e),
    };
    execution.finish(&mut history, exit_code);
    store.write(&history)
}

impl Attempt {
    fn status(&self, step: Step) -> &'static str {
        if !self.steps.contains(&step) {
            return "not-run";
        }
        if matches!(step, Step::Search | Step::Replay) {
            if self.lean_attempted {
                // A Lean attempt can cover the subset left by native production. The
                // native counters do not measure Lean's searches and replays.
                return "attempted";
            }
            if let Some(work) = &self.work {
                let count = if step == Step::Search {
                    work.searches
                } else {
                    work.replays
                };
                if count == 0 {
                    return "skipped";
                }
            }
        }
        if self.exit_code != SUCCESS && self.steps.last() == Some(&step) {
            "failed"
        } else {
            "completed"
        }
    }

    fn reasons(&self, step: Step, changes: &[&Change]) -> Vec<String> {
        if !self.steps.contains(&step) {
            return vec![format!(
                "The recorded {} did not reach this step.",
                self.mode.name()
            )];
        }
        let mut reasons = Vec::new();
        if !self.replaced.is_empty() {
            reasons.push(format!(
                "This {} used local replacements ({}). Replaced attempts are compared with the last ordinary success but never become a baseline.",
                self.mode.name(),
                self.replaced.join(", ")
            ));
        }
        if !self.compared {
            reasons.push(format!(
                "This root has no earlier successful {} to compare.",
                self.mode.name()
            ));
        } else if self.plan.is_none() {
            reasons.push(
                "Package discovery stopped before it produced a complete input snapshot.".into(),
            );
        } else if changes.is_empty() {
            reasons.push("The observed inputs for this step match the previous successful build of this kind.".into());
        }
        if matches!(step, Step::Search | Step::Replay) {
            if self.lean_attempted {
                reasons.push(
                    "The Lean producer was invoked. Per-witness counts cover the native checker."
                        .into(),
                );
            }
            if let Some(w) = &self.work {
                reasons.push(format!("Native proof work ran {} searches and {} witness replays. Cache lookups supplied {} accepted witnesses.", w.searches, w.replays, w.hits));
                if !w.evicted.is_empty() {
                    reasons.push(format!("The cache was missing {} previously available witnesses for the same keys (evicted).", w.evicted.len()));
                }
                if w.rejected > 0 {
                    reasons.push(format!(
                        "{} cached witness candidates were rejected before reuse.",
                        w.rejected
                    ));
                }
                if w.disabled > 0 || w.unavailable > 0 {
                    reasons.push(format!(
                        "Cache lookups were disabled for {} obligations and unavailable for {}.",
                        w.disabled, w.unavailable
                    ));
                }
            }
        }
        if step == Step::Replay {
            reasons.push(
                "Proof admission requires replay of each witness, including a cache hit.".into(),
            );
        }
        if step == Step::Native && self.mode == Mode::Release {
            reasons.push("Every release reproduces the artifact and compares the bytes.".into());
        }
        reasons
    }
}

/// Explain the selected step of the last build attempt from its recorded execution.
pub fn why(ctx: &Ctx, name: &str) -> i32 {
    let Some(step) = Step::ALL.into_iter().find(|s| s.name() == name) else {
        ctx.reporter.diagnostic(&Diagnostic::error(crate::codes::USAGE, Span::DUMMY, format!("unknown rebuild step `{name}`. Choose check, goals, search, replay, native, policy or publish")), &SourceMap::new());
        return USAGE;
    };
    let path = ctx.target().join("kamotsu").join(FILE);
    let attempt = match read(&ctx.root) {
        Ok(History {
            latest: Some(attempt),
            ..
        }) => attempt,
        Ok(_) => return missing(ctx),
        Err(e) if e.kind() == io::ErrorKind::NotFound => return missing(ctx),
        Err(e) => {
            ctx.reporter.diagnostic(
                &Diagnostic::error(
                    crate::codes::IO,
                    Span::DUMMY,
                    format!("cannot read build history {}: {e}", path.display()),
                ),
                &SourceMap::new(),
            );
            return FAILURE;
        }
    };
    // Source policy precedes native code generation in an ordinary build and follows
    // artifact reproduction during a release. Use the recorded order for this attempt.
    let reached = attempt.steps.iter().position(|s| *s == step);
    let changes: Vec<_> = attempt
        .changes
        .iter()
        .filter(|c| match reached {
            Some(index) => attempt.steps[..=index].contains(&c.first_affected_step),
            None => c.first_affected_step <= step,
        })
        .collect();
    let first = changes.first().map(|c| c.first_affected_step);
    let status = attempt.status(step);
    let reasons = attempt.reasons(step, &changes);
    match ctx.reporter.format() {
        Format::Human => {
            ctx.reporter.text(format!(
                "{} {} · {} · {status} (build exit {})\n",
                attempt.root,
                attempt.mode.name(),
                step.name(),
                attempt.exit_code
            ));
            for change in &changes {
                let value =
                    |d: Option<Digest>| d.map(|x| x.to_string()).unwrap_or_else(|| "absent".into());
                ctx.reporter.text(format!(
                    "  {}  {} → {}  (first affects {})\n",
                    change.input,
                    value(change.old),
                    value(change.new),
                    change.first_affected_step.name()
                ));
            }
            for reason in reasons {
                ctx.reporter.text(format!("  {reason}\n"));
            }
        }
        Format::Json => ctx.reporter.record(
            "rebuild",
            json!({
                "root": attempt.root, "operation": attempt.mode, "exit_code": attempt.exit_code,
                "step": step, "step_status": status, "plan_digest": attempt.plan, "replaced": attempt.replaced,
                "first_affected_step": first, "changes": changes, "has_baseline": attempt.compared,
                "required_replay": step == Step::Replay && attempt.steps.contains(&step) && attempt.work.as_ref().is_some_and(|w| w.replays > 0),
            "lean_attempted": attempt.lean_attempted,
                "native_proof_work": attempt.work, "reasons": reasons,
            }),
        ),
    }
    SUCCESS
}

/// The plan of a successful ordinary build or release of this root whose approval digest
/// is `approved`, if the history still records it. A record names a Lean kernel only when
/// that run compared an approved plan, so a Lean root's history matches only then.
pub(crate) fn approved_plan(ctx: &Ctx, approved: Digest) -> Option<PlanRecord> {
    let history = read(&ctx.root).ok()?;
    history
        .baselines
        .into_values()
        .find_map(|baseline| baseline.plan.filter(|plan| plan.approval_digest() == approved))
}

fn missing(ctx: &Ctx) -> i32 {
    ctx.reporter.diagnostic(
        &Diagnostic::error(
            crate::codes::IO,
            Span::DUMMY,
            format!(
                "no build history for {}; run `kamotsu build` for this root first",
                ctx.root.display()
            ),
        ),
        &SourceMap::new(),
    );
    FAILURE
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn merged_file_changes_preserve_step_order_and_both_digests() {
        let a = digest(DigestKind::Source, b"first");
        let b = digest(DigestKind::Source, b"second");
        let inputs = |files: &[(&str, Digest)]| Inputs {
            files: Some(files.iter().map(|(k, v)| (k.to_string(), *v)).collect()),
            ..Default::default()
        };
        let old = inputs(&[("b", a), ("c", b), ("deps/x/proofs/p", a), ("f", b)]);
        let new = inputs(&[("a", b), ("b", b), ("f", b), ("g", a)]);
        let changes = new.changes(&old);
        let rows: Vec<_> = changes.iter()
            .map(|c| (c.input.as_str(), c.old, c.new, c.first_affected_step))
            .collect();
        assert_eq!(rows, [
            ("a", None, Some(b), Step::Check),
            ("b", Some(a), Some(b), Step::Check),
            ("c", Some(b), None, Step::Check),
            ("g", None, Some(a), Step::Check),
            ("deps/x/proofs/p", Some(a), None, Step::Search),
        ]);
        assert!(new.changes(&new).is_empty());
        assert!(new.changes(&Inputs::default()).is_empty());
    }

    #[test]
    fn concurrent_finishes_retain_both_baselines_and_recover_damaged_history() {
        let root = std::env::temp_dir().join(format!("kamotsu-history-{}", std::process::id()));
        fs::create_dir_all(&root).unwrap();
        let start = std::sync::Barrier::new(2);
        std::thread::scope(|threads| {
            for release in [true, false] {
                let root = &root;
                let start = &start;
                threads.spawn(move || {
                    let attempt = Execution::new(root, release);
                    start.wait();
                    persist(root, attempt, SUCCESS, &Reporter::silent()).unwrap();
                });
            }
        });
        let path = crate::target_dir(&root).join("kamotsu").join(FILE);
        assert_eq!(read(&root).unwrap().baselines.len(), 2);
        fs::write(&path, b"interrupted record").unwrap();
        persist(
            &root,
            Execution::new(&root, true),
            FAILURE,
            &Reporter::silent(),
        )
        .unwrap();
        let history = read(&root).unwrap();
        assert!(history.baselines.is_empty());
        assert_eq!(history.latest.unwrap().exit_code, FAILURE);
        fs::remove_dir_all(root).unwrap();
    }
}
