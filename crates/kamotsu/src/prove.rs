//! Obligations, goals, the replay base, evidence production and replay
//! (`kotowari/04-verification.md` §1, §4–§7, appendix A2 §7).
//!
//! ```text
//! Core ──Ukehi──▶ obligations, Defs/Goals text, goal digests       (trusted generation)
//!      ──Saniwa─▶ replay base (generated modules elaborated, audited)
//! scripts / portfolio ──producer (sandboxed, untrusted)──▶ evidence
//! evidence ──Saniwa replay──▶ accepted(axioms) | rejected | inconclusive
//! ```
//!
//! Production may be skipped by the advisory evidence cache under `target/kamotsu/evidence/`;
//! replay never is: every status this module reports comes from a fresh Saniwa replay.

use crate::codes;
use crate::package::Package;
use makoto_base::{digest, to_canonical, Diagnostic, Diagnostics, Digest, DigestKind, Span};
use ofuda::ProofRef;
use serde_json::json;
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use ukehi::{LeanBundle, Obligation, Obligations, OpenReason, ProofStore, ScriptState};

/// Ukehi's output for a package: the ordered obligation list with the ledger, the generated
/// Lean text with digests, and the package's proof scripts checked against the list.
#[derive(Clone, Debug)]
pub struct Generated {
    pub(crate) closed_tests: Option<std::sync::Arc<crate::native_proof::ClosedTests>>,
    pub obligations: Obligations,
    pub bundle: LeanBundle,
    pub store: ProofStore,
    /// The package's spec functions as the generated definitions name them, with their
    /// source spans: what a rejected definition is reported against ([`build_base`]).
    pub spec_fns: Vec<SpecFnSite>,
}

/// A spec function of the package and its generated name (A1 §2).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpecFnSite {
    /// `MakotoPkg.m_<module>.sf_<name>`.
    pub lean: String,
    /// `<module>::<name>`.
    pub source: String,
    pub span: Span,
    pub recursive: bool,
}

impl From<&makoto_core::SpecFn> for SpecFnSite {
    fn from(sf: &makoto_core::SpecFn) -> Self {
        Self {
            lean: format!("MakotoPkg.m_{}.sf_{}", sf.name.module, ukehi::names::spec_spelling(&sf.name.name)),
            source: sf.name.to_string(),
            span: sf.span,
            recursive: sf.recursive,
        }
    }
}

impl Generated {
    pub fn goal_ids(&self) -> Vec<String> {
        self.bundle.goal_names.iter().map(|g| g.id.clone()).collect()
    }

    /// The base digest (A1 §9) for a kernel build, computed from Ukehi's goal list.
    pub fn base_digest(&self, kernel: &Digest) -> Digest {
        ukehi::base_digest(
            kernel,
            &crate::identity::support(),
            &self.bundle.prelude_digest,
            &self.bundle.definitions_digest,
            &self.bundle.goal_digests(),
        )
    }
}

/// Enumerate obligations, emit the trusted definitions and goals, and index the proof
/// scripts (duplicates, orphans and misfiled entries are errors).
pub fn generate(pkg: &Package) -> Result<Generated, Diagnostics> {
    let mut generated = generate_modular_goals(pkg)?;
    load_scripts(pkg, &mut generated, false)?;
    Ok(generated)
}

fn to_diagnostics(items: Vec<Diagnostic>) -> Diagnostics {
    let mut diagnostics = Diagnostics::new();
    for diagnostic in items {
        diagnostics.push(diagnostic);
    }
    diagnostics
}

/// Regenerate proof goals independently of any handwritten producer input.
pub fn generate_goals(pkg: &Package) -> Result<Generated, Diagnostics> {
    let mut g = generate_modular_goals(pkg)?;
    if crate::proof_profile::Profile::closed_tests(&pkg.snapshot, &pkg.manifest) {
        crate::native_proof::ClosedTests::bind(&mut g, pkg.program())?;
    }
    Ok(g)
}

/// The original modular propositions, also used by the Lean backend.
pub fn generate_modular_goals(pkg: &Package) -> Result<Generated, Diagnostics> {
    let program = pkg.program();
    let obligations = ukehi::enumerate_with(program, pkg.rules()).map_err(to_diagnostics)?;
    let bundle = ukehi::emit_with_jobs(program, &obligations, default_jobs()).map_err(to_diagnostics)?;
    if bundle.goal_names.len() != obligations.list.len()
        || bundle.goal_names.iter().zip(&obligations.list).any(|(g, o)| g.id != o.id)
    {
        let mut d = Diagnostics::new();
        d.push(Diagnostic::error(codes::INTERNAL_MISMATCH, Span::DUMMY, "Ukehi's goal list does not follow its obligation list"));
        return Err(d);
    }
    let spec_fns = program.spec_fns.iter().map(SpecFnSite::from).collect();
    Ok(Generated { closed_tests: None, obligations, bundle, store: ProofStore::default(), spec_fns })
}

/// Ordinary compilation may use scripts left over from an earlier revision as search hints.
/// An obsolete entry has no goal in this program. Explicit proof maintenance still diagnoses it.
pub(crate) fn load_scripts(pkg: &Package, generated: &mut Generated, ignore_orphans: bool) -> Result<(), Diagnostics> {
    let mut errors = Vec::new();
    let mut files = Vec::new();
    for (path, text) in pkg.scripts() {
        match ukehi::parse_proof_file(&path, &text) {
            Ok(mut file) => {
                if ignore_orphans {
                    file.entries.retain(|entry| generated.obligations.get(&entry.id).is_some());
                }
                files.push(file);
            }
            Err(diagnostics) => errors.extend(diagnostics),
        }
    }
    if !errors.is_empty() {
        return Err(to_diagnostics(errors));
    }
    generated.store = ProofStore::new(files, &generated.obligations).map_err(to_diagnostics)?;
    Ok(())
}

/// What will be attempted for one obligation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Plan {
    pub id: String,
    /// The script handed to the producer (normalized).
    pub script: String,
    /// What the lock records if it is accepted.
    pub proof: ProofRef,
    /// `(recorded, current)` for a stale stored script.
    pub stale: Option<(Digest, Digest)>,
    /// The path of the script file, for a stored script.
    pub file: Option<String>,
}

/// The plan for every obligation, in goal order: the stored script if there is one (stale or
/// not), else the default script of its hint, which is the baseline portfolio.
pub fn plan(pkg: &Package, g: &Generated) -> Vec<Plan> {
    g.obligations
        .list
        .iter()
        .map(|o| match g.store.lookup(&o.id) {
            Some(e) => {
                let stale = match g.store.state(&o.id, &g.bundle) {
                    Some(ScriptState::Stale { recorded, current }) => Some((recorded, current)),
                    _ => None,
                };
                let file = g.store.files.iter().find(|f| f.entries.iter().any(|x| x.id == o.id)).map(|f| f.path.clone());
                Plan { id: o.id.clone(), script: e.script.clone(), proof: ProofRef::Script(e.script_digest), stale, file }
            }
            None => Plan {
                id: o.id.clone(),
                script: ukehi::default_script(pkg.program(), o),
                proof: ProofRef::Portfolio(crate::identity::PORTFOLIO.to_string()),
                stale: None,
                file: None,
            },
        })
        .collect()
}

/// A replay base whose directory is removed when it is dropped.
pub struct BaseDir(pub saniwa::Base);

impl Drop for BaseDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(self.0.directory());
    }
}

impl std::ops::Deref for BaseDir {
    type Target = saniwa::Base;
    fn deref(&self) -> &saniwa::Base {
        &self.0
    }
}

/// Have Saniwa elaborate the generated modules into a replay base (in `workdir`), and check
/// that the base digest it computed is the one computed from Ukehi's goal list. The base
/// is used only through the returned value: Saniwa issues no receipt for it and keeps no
/// copy, so a run that stops early, or whose check here fails, leaves no receipt of its
/// own. A receipt that another build issued for the same manifest still opens the
/// working directory a killed run leaves behind.
pub fn build_base(workdir: &Path, g: &Generated, kernel: &Digest) -> Result<BaseDir, Diagnostics> {
    elaborate(workdir, g, kernel, saniwa::Base::build_generated_live)
}

/// Reuse authenticated elaboration across proof edits. Every proof still undergoes replay.
pub fn build_proof_base(workdir: &Path, g: &Generated, kernel: &Digest) -> Result<BaseDir, Diagnostics> {
    elaborate(workdir, g, kernel, saniwa::Base::build_generated_cached)
}

fn elaborate(
    workdir: &Path,
    g: &Generated,
    kernel: &Digest,
    build: fn(&Path, &str, saniwa::GeneratedGoals<'_>) -> Result<saniwa::Base, Diagnostics>,
) -> Result<BaseDir, Diagnostics> {
    std::fs::create_dir_all(workdir).map_err(|e| one(codes::IO, format!("cannot create `{}`: {e}", workdir.display())))?;
    let ids = g.goal_ids();
    let base = build(workdir, &g.bundle.defs, saniwa::GeneratedGoals { text: &g.bundle.goals, ids: &ids }).map_err(|ds| {
        let mut out = Diagnostics::new();
        ds.into_vec().into_iter().for_each(|d| out.push(explain_rejected_module(g, d)));
        out
    })?;
    let base = BaseDir(base);
    let expected = g.base_digest(kernel);
    if base.digest() != expected {
        return Err(one(
            codes::INTERNAL_MISMATCH,
            format!("Saniwa built base {} but Ukehi's goal list gives base {expected}", base.digest()),
        ));
    }
    if base.definitions_digest() != g.bundle.definitions_digest {
        return Err(one(codes::INTERNAL_MISMATCH, "Saniwa and Ukehi disagree on the definitions digest"));
    }
    Ok(base)
}

/// The fixed termination procedure of the pinned termination-support module (ch. 04 §3.2
/// item 6); its failure message names it.
const TERMINATION_TACTIC: &str = "makoto_decreasing";

/// Saniwa reports a generated module that failed trusted elaboration (`W0003`) with the
/// frontend's messages as notes, `MakotoPkg/<Module>.lean:<line>:<column>: <severity>:
/// <text>`, in terms of generated names. Say which source items they are about: the spec
/// function (or carrier) whose generated definition contains the message, or the obligation
/// whose goal does — and, when the fixed termination procedure rejected a recursive spec
/// function, say so and point at the function. Other diagnostics pass through unchanged.
pub fn explain_rejected_module(g: &Generated, mut d: Diagnostic) -> Diagnostic {
    if d.code != "W0003" {
        return d;
    }
    let (module, text) = if d.message.contains("MakotoPkg.Defs ") {
        ("Defs", &g.bundle.defs)
    } else if d.message.contains("MakotoPkg.Goals ") {
        ("Goals", &g.bundle.goals)
    } else {
        return d;
    };
    let prefix = format!("MakotoPkg/{module}.lean:");
    let mut explained: Vec<String> = Vec::new();
    let mut spans: Vec<Span> = Vec::new();
    for note in &d.notes {
        let Some(line) = note.strip_prefix(&prefix).and_then(|r| r.split(':').next()).and_then(|l| l.parse::<usize>().ok()) else { continue };
        let Some(decl) = declaration_at(text, line) else { continue };
        let note = if module == "Goals" {
            let Some(goal) = decl.strip_prefix("MakotoPkg.Goals.G").and_then(|n| n.parse::<usize>().ok()).and_then(|n| n.checked_sub(1)).and_then(|k| g.bundle.goal_names.get(k)) else { continue };
            let span = g.obligations.list.iter().find(|o| o.id == goal.id).map(|o| o.span);
            spans.extend(span);
            format!("Lean's message at {module}.lean line {line} is about the goal of obligation `{}` (`{decl}`)", goal.id)
        } else if let Some(sf) = g.spec_fns.iter().find(|s| s.lean == decl) {
            spans.push(sf.span);
            let termination = sf.recursive && note.contains(TERMINATION_TACTIC);
            if termination {
                let ids: Vec<&str> = g.obligations.list.iter().filter(|o| o.item == sf.source && o.class.as_str() == "termination").map(|o| o.id.as_str()).collect();
                let mut n = format!(
                    "the definition of the recursive spec function `{}` was rejected at admission: the fixed termination procedure (`{TERMINATION_TACTIC}`) could not establish the raw decrease of its measure for a recursive call (generated definition `{decl}`)",
                    sf.source
                );
                if !ids.is_empty() {
                    n.push_str(&format!("; the recursive calls are stated in source terms by its `termination` obligations {}", ids.iter().map(|i| format!("`{i}`")).collect::<Vec<_>>().join(", ")));
                }
                n
            } else {
                format!("Lean's message at {module}.lean line {line} is about the generated definition of spec function `{}` (`{decl}`)", sf.source)
            }
        } else if let Some((_, source)) = g.bundle.names.globals.iter().find(|(lean, _)| *lean == decl) {
            format!("Lean's message at {module}.lean line {line} is about the generated definition of `{source}` (`{decl}`)")
        } else {
            continue;
        };
        if !explained.contains(&note) {
            explained.push(note);
        }
    }
    // Point at the source item when the messages are about exactly one.
    if let Some(first) = spans.first().copied() {
        if spans.iter().all(|s| *s == first) && d.span == Span::DUMMY {
            d.span = first;
        }
    }
    explained.append(&mut d.notes);
    d.notes = explained;
    d
}

/// The full name of the generated declaration whose block in `text` (a generated module, in
/// the fixed layout of appendix A1 §1: blocks separated by one empty line, each starting
/// with its command) contains 1-based `line`.
pub fn declaration_at(text: &str, line: usize) -> Option<String> {
    let namespace = if text.contains("\nnamespace MakotoPkg.Goals\n") { "MakotoPkg.Goals" } else { "MakotoPkg" };
    let mut current = None;
    for l in text.lines().take(line) {
        if l.is_empty() {
            current = None;
            continue;
        }
        let head = ["def ", "structure ", "inductive "].iter().find_map(|kw| l.strip_prefix(kw));
        if let Some(name) = head.and_then(|rest| rest.split([' ', ':', '(']).next()).filter(|n| !n.is_empty()) {
            current = Some(format!("{namespace}.{name}"));
        }
    }
    current
}

pub(crate) fn one(code: &str, msg: impl Into<String>) -> Diagnostics {
    let mut d = Diagnostics::new();
    d.push(Diagnostic::error(code, Span::DUMMY, msg));
    d
}

/// The result of attempting one obligation.
#[derive(Clone, Debug)]
pub enum Outcome {
    /// Saniwa replayed the evidence and accepted it with exactly these axioms.
    Accepted { evidence: Vec<u8>, digest: Digest, axioms: BTreeSet<String>, cached: bool },
    /// No accepted evidence.
    Open { reason: OpenReason, diagnostic: Diagnostic },
}

impl Outcome {
    pub fn accepted(&self) -> bool {
        matches!(self, Outcome::Accepted { .. })
    }
}

/// Options of [`attempt_all`].
#[derive(Clone, Debug)]
pub struct ProveOptions {
    /// The advisory evidence cache directory, if used.
    pub cache: Option<PathBuf>,
    /// Producer processes run at the same time.
    pub jobs: usize,
    /// Replay freshly produced evidence again, from the bytes that are kept (and bundled by a
    /// release). `true` by default and always in a release. `kamotsu prove` sets it `false`:
    /// it takes the verdict of the replay `saniwa::produce` ran on those same bytes before
    /// returning them, instead of replaying every goal a second time. Cached evidence is
    /// replayed either way.
    pub replay_produced: bool,
}

impl ProveOptions {
    /// The default: the cache under `<package>/target/kamotsu/evidence` — or the directory
    /// named by `KAMOTSU_EVIDENCE_CACHE`, or no cache when that is `off` — and `KAMOTSU_JOBS`
    /// (default: up to 4) parallel producers. The cache is advisory: it can only skip
    /// production; every status still comes from a fresh replay.
    pub fn for_package(root: &Path) -> ProveOptions {
        Self::for_profile(root, crate::proof_profile::Profile::Lean)
    }

    /// Native witnesses are shared across independent roots and checkouts by default.
    pub(crate) fn for_profile(root: &Path, profile: crate::proof_profile::Profile) -> ProveOptions {
        ProveOptions { cache: cache_setting(root, profile).0, jobs: default_jobs(), replay_produced: true }
    }
}

/// The evidence cache root for `profile` and the setting that selected it. Host settings
/// never enter a plan digest, a lock or a verdict.
pub(crate) fn cache_setting(root: &Path, profile: crate::proof_profile::Profile) -> (Option<PathBuf>, &'static str) {
    match std::env::var_os("KAMOTSU_EVIDENCE_CACHE") {
        Some(v) if v == "off" => (None, "KAMOTSU_EVIDENCE_CACHE=off"),
        Some(v) if !v.is_empty() => (Some(PathBuf::from(v)), "KAMOTSU_EVIDENCE_CACHE"),
        _ if profile == crate::proof_profile::Profile::Linear => crate::witness_cache::default_root_setting(),
        _ => (Some(root.join("target/kamotsu/evidence")), "default under the package target"),
    }
}

pub fn default_jobs() -> usize {
    jobs_setting().0
}

/// The number of parallel producers and the setting that selected it.
pub(crate) fn jobs_setting() -> (usize, &'static str) {
    match std::env::var("KAMOTSU_JOBS").ok().and_then(|v| v.parse::<usize>().ok()).filter(|n| *n > 0) {
        Some(jobs) => (jobs, "KAMOTSU_JOBS"),
        None => (
            std::thread::available_parallelism().map(usize::from).unwrap_or(1).clamp(1, 4),
            if std::env::var_os("KAMOTSU_JOBS").is_some() {
                "default: available parallelism, at most 4 (KAMOTSU_JOBS is not a positive integer)"
            } else {
                "default: available parallelism, at most 4"
            },
        ),
    }
}

fn cache_key(base: &Digest, id: &str, script: &str) -> Digest {
    // A native backend edit does not change a proof term. Bind the search
    // inputs here and let fresh replay decide every cache hit. The lock and
    // release certificate still pin the complete toolchain build.
    static LIBRARY: std::sync::LazyLock<String> =
        std::sync::LazyLock::new(|| crate::identity::proof_library_digest().to_string());
    let v = json!({
        "proof_library": LIBRARY.as_str(),
        "portfolio": crate::identity::PORTFOLIO,
        "base": base.to_string(),
        "goal": id,
        "script": ukehi::script_digest(script).to_string(),
    });
    digest(DigestKind::Tool, to_canonical(&v).unwrap_or_default().as_bytes())
}

/// Produce or fetch evidence for one plan and replay it.
pub fn attempt(base: &saniwa::Base, plan: &Plan, cache: Option<&Path>, replay_produced: bool) -> Outcome {
    attempt_group(base, &[plan], cache, replay_produced).remove(0)
}

fn production_failure(e: saniwa::ProduceError) -> Outcome {
    let d = e.diagnostic().clone();
    let reason = match d.code.as_str() {
        "W0006" => OpenReason::NoEvidence,
        "W0007" => OpenReason::Rejected,
        // A watchdog, unavailable sandbox or interrupted replay says nothing about the goal.
        _ => OpenReason::Inconclusive,
    };
    let diagnostic = if d.code == "W0005" {
        Diagnostic::error(codes::SANDBOX_UNAVAILABLE, Span::DUMMY, format!("the producer sandbox could not start: {}", d.message))
            .with_note("no proof script was elaborated; run kamotsu from a shell that is not itself sandboxed")
    } else {
        d
    };
    Outcome::Open { reason, diagnostic }
}

// Cached bytes always require fresh replay. Release builds additionally replay
// every new object from the exact encoded bytes they are about to bundle.
fn attempt_group(base: &saniwa::Base, plans: &[&Plan], cache: Option<&Path>, replay_produced: bool) -> Vec<Outcome> {
    let keys: Vec<_> = plans.iter().map(|p| cache_key(&base.digest(), &p.id, &p.script)).collect();
    let mut results = vec![None; plans.len()];
    let mut pending = Vec::new();
    let mut misses = Vec::new();
    for (i, key) in keys.iter().enumerate() {
        match cache.and_then(|dir| saniwa::evidence_bytes(&dir.join(key.to_hex())).ok()) {
            Some(bytes) => pending.push((i, bytes, true)),
            None => misses.push(i),
        }
    }
    let jobs: Vec<_> = misses.iter().map(|&i| (plans[i].id.as_str(), plans[i].script.as_str())).collect();
    for (i, produced) in misses.into_iter().zip(saniwa::produce_many(base, &jobs)) {
        let outcome = match produced {
            Err(e) => production_failure(e),
            Ok(p) => match p.evidence.encode() {
                Err(diagnostic) => Outcome::Open { reason: OpenReason::NoEvidence, diagnostic },
                Ok(bytes) if replay_produced => {
                    pending.push((i, bytes, false));
                    continue;
                }
                Ok(bytes) => outcome(bytes, false, saniwa::Verdict::Accepted { axioms: p.axioms }),
            },
        };
        results[i] = Some(outcome);
    }
    let selected: Vec<_> = pending.iter().map(|(i, bytes, _)| (plans[*i].id.as_str(), bytes.as_slice())).collect();
    let verdicts = saniwa::check_many(base, &selected);
    for ((i, bytes, cached), verdict) in pending.into_iter().zip(verdicts) {
        results[i] = Some(outcome(bytes, cached, verdict));
    }
    results.into_iter().zip(keys).map(|(result, key)| {
        let result = result.unwrap_or_else(missing_verdict);
        if let (Outcome::Accepted { evidence, cached: false, .. }, Some(dir)) = (&result, cache) {
            store(dir, &key, evidence);
        }
        result
    }).collect()
}

fn missing_verdict() -> Outcome {
    Outcome::Open {
        reason: OpenReason::Inconclusive,
        diagnostic: Diagnostic::error(codes::VERIFY_REPLAY, Span::DUMMY, "worker did not supply a verdict for this goal"),
    }
}

/// Replay evidence bytes for goal `id` with Saniwa: no production, no search.
pub fn replay(base: &saniwa::Base, id: &str, bytes: &[u8]) -> Outcome {
    outcome(bytes.to_vec(), false, saniwa::check_bytes(base, id, bytes))
}

fn outcome(bytes: Vec<u8>, cached: bool, verdict: saniwa::Verdict) -> Outcome {
    match verdict {
        saniwa::Verdict::Accepted { axioms } => Outcome::Accepted {
            digest: digest(DigestKind::Evidence, &bytes),
            evidence: bytes,
            axioms: axioms.into_iter().collect(),
            cached,
        },
        saniwa::Verdict::Rejected { reason } => Outcome::Open { reason: OpenReason::Rejected, diagnostic: reason },
        saniwa::Verdict::Inconclusive { reason } => Outcome::Open { reason: OpenReason::Inconclusive, diagnostic: reason },
    }
}

fn store(dir: &Path, key: &Digest, bytes: &[u8]) {
    if std::fs::create_dir_all(dir).is_err() {
        return;
    }
    let tmp = dir.join(format!(".{}.{}", key.to_hex(), std::process::id()));
    if std::fs::write(&tmp, bytes).is_ok() {
        let _ = std::fs::rename(&tmp, dir.join(key.to_hex()));
    }
    let _ = std::fs::remove_file(&tmp);
}

/// Run `work(i)` for every selected index on `jobs` threads; results in index order.
pub fn parallel<T: Send>(n: usize, jobs: usize, selected: &(dyn Fn(usize) -> bool + Sync), work: &(dyn Fn(usize) -> T + Sync)) -> Vec<Option<T>> {
    let next = AtomicUsize::new(0);
    let results: Mutex<Vec<Option<T>>> = Mutex::new((0..n).map(|_| None).collect());
    std::thread::scope(|s| {
        for _ in 0..jobs.max(1).min(n.max(1)) {
            // The linked std::uint proofs can exceed the default worker
            // stack in unoptimized builds. Preserve explicit host settings.
            let mut worker = std::thread::Builder::new();
            if cfg!(debug_assertions) && std::env::var_os("RUST_MIN_STACK").is_none() {
                worker = worker.stack_size(16 * 1024 * 1024);
            }
            worker.spawn_scoped(s, || loop {
                let i = next.fetch_add(1, Ordering::SeqCst);
                if i >= n {
                    break;
                }
                if !selected(i) {
                    continue;
                }
                let r = work(i);
                if let Ok(mut v) = results.lock() {
                    v[i] = Some(r);
                }
            }).expect("failed to start a proof worker");
        }
    });
    results.into_inner().unwrap_or_default()
}

// Preserve the verifier's selection and ordering even for sparse --item runs.
fn groups(
    n: usize,
    jobs: usize,
    selected: impl Fn(usize) -> bool,
    work: impl Fn(&[usize]) -> Vec<Outcome> + Sync,
) -> Vec<Option<Outcome>> {
    let indices: Vec<_> = (0..n).filter(|&i| selected(i)).collect();
    let width = indices.len().div_ceil(jobs.max(1)).clamp(1, saniwa::BATCH_SIZE);
    let chunks: Vec<_> = indices.chunks(width).collect();
    let completed = parallel(chunks.len(), jobs, &|_| true, &|i| work(chunks[i]));
    let mut results = vec![None; n];
    for (indices, group) in chunks.into_iter().zip(completed) {
        let mut items = group.into_iter().flatten();
        for &i in indices {
            results[i] = Some(items.next().unwrap_or_else(missing_verdict));
        }
    }
    results
}

/// Attempt every selected plan. Report each verdict when its worker group finishes.
pub fn attempt_all(
    base: &saniwa::Base,
    plans: &[Plan],
    selected: &(dyn Fn(&Plan) -> bool + Sync),
    options: &ProveOptions,
    progress: &(dyn Fn(&Plan, &Outcome) + Sync),
) -> Vec<Option<Outcome>> {
    groups(plans.len(), options.jobs, |i| selected(&plans[i]), |indices| {
        let plans: Vec<_> = indices.iter().map(|&i| &plans[i]).collect();
        let outcomes = attempt_group(base, &plans, options.cache.as_deref(), options.replay_produced);
        for (plan, outcome) in plans.iter().zip(&outcomes) {
            progress(plan, outcome);
        }
        outcomes
    })
}

/// Independently replay the verifier-selected objects, using only its regenerated goal identities.
pub fn replay_all(base: &saniwa::Base, ids: &[String], selected: &[Option<Vec<u8>>], jobs: usize) -> Vec<Option<Outcome>> {
    let objects: Vec<_> = selected.iter().map(Option::as_deref).collect();
    replay_selected(base, ids, &objects, jobs)
}

/// The verifier can borrow the same bundle object for multiple goal slots.
pub(crate) fn replay_selected(base: &saniwa::Base, ids: &[String], selected: &[Option<&[u8]>], jobs: usize) -> Vec<Option<Outcome>> {
    if ids.len() != selected.len() {
        return vec![Some(missing_verdict()); ids.len()];
    }
    groups(ids.len(), jobs, |i| selected[i].is_some(), |indices| {
        let requests: Vec<_> = indices.iter().map(|&i| (ids[i].as_str(), selected[i].unwrap_or_default())).collect();
        let verdicts = saniwa::check_many(base, &requests);
        requests.into_iter().zip(verdicts).map(|((_, bytes), verdict)| outcome(bytes.to_vec(), false, verdict)).collect()
    })
}

/// Whether an outcome is `open` for reason `inconclusive` (ch. 04 §1.2): the host ran out —
/// a producer stopped by the watchdog, no sandbox, a replay that could not finish. That says
/// nothing about the goal: it is never recorded as a failed proof, and a refusal for that
/// reason alone exits with status 3.
pub fn inconclusive(outcome: Option<&Outcome>) -> bool {
    matches!(outcome, Some(Outcome::Open { reason: OpenReason::Inconclusive, .. }))
}

/// The status an outcome gives an obligation (ch. 04 §1.2).
pub fn status(o: &Obligation, outcome: Option<&Outcome>) -> ofuda::ofuda::Status {
    use ofuda::ofuda::Status;
    match outcome {
        Some(Outcome::Accepted { .. }) if o.depends_on.is_empty() => Status::Proved,
        Some(Outcome::Accepted { .. }) => Status::Assumed,
        _ => Status::Open,
    }
}

/// The diagnostic for an obligation that is not `proved`.
pub fn open_diagnostic(pkg: &Package, o: &Obligation, outcome: Option<&Outcome>) -> Diagnostic {
    match outcome {
        Some(Outcome::Accepted { .. }) => Diagnostic::error(
            codes::ASSUMED_OBLIGATION,
            o.span,
            format!("obligation `{}` ({}) is assumed: it is conditional on the assumption ledger", o.id, o.class.as_str()),
        )
        .with_note(format!("conditional on: {}", o.depends_on.join(", "))),
        Some(Outcome::Open { reason, diagnostic }) => {
            let mut d = Diagnostic::error(
                codes::OPEN_OBLIGATION,
                o.span,
                format!("open obligation `{}` ({}): {}", o.id, o.class.as_str(), o.description),
            )
            .with_note(format!("reason: {} — {} [{}]", reason.as_str(), diagnostic.message, diagnostic.code));
            if *reason == OpenReason::Inconclusive {
                d = d.with_note(
                    "inconclusive: the attempt did not finish on this host; that says nothing about the goal and is not recorded as a failed proof. Try again, e.g. with fewer parallel producers (KAMOTSU_JOBS) or on a less loaded host",
                );
            }
            for n in diagnostic.notes.iter().take(3) {
                d = d.with_note(format!("residue of the last attempt (untrusted):\n{n}"));
            }
            if pkg.location(o.span).is_none() {
                d = d.with_note(format!("in `{}`", o.item));
            }
            d
        }
        None => Diagnostic::error(
            codes::OPEN_OBLIGATION,
            o.span,
            format!("open obligation `{}` ({}): {}", o.id, o.class.as_str(), o.description),
        )
        .with_note("reason: no_evidence — not attempted"),
    }
}

/// `ukehi::Verdict` records for the proof report.
pub fn verdicts(g: &Generated, outcomes: &[Option<Outcome>]) -> Vec<(String, ukehi::Verdict)> {
    g.obligations
        .list
        .iter()
        .zip(outcomes)
        .map(|(o, r)| {
            let v = match r {
                Some(Outcome::Accepted { digest, axioms, .. }) => ukehi::Verdict::Accepted { evidence: *digest, axioms: axioms.iter().cloned().collect() },
                Some(Outcome::Open { reason, .. }) => ukehi::Verdict::Open(*reason),
                None => ukehi::Verdict::Open(OpenReason::NoEvidence),
            };
            (o.id.clone(), v)
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn evidence_lookup_separates_replay_bases_goals_and_scripts() {
        let base = digest(DigestKind::Tool, b"first");
        let other = digest(DigestKind::Tool, b"second");
        let key = cache_key(&base, "a", "omega");
        assert_eq!(key, cache_key(&base, "a", "omega"));
        assert_ne!(key, cache_key(&other, "a", "omega"));
        assert_ne!(key, cache_key(&base, "b", "omega"));
        assert_ne!(key, cache_key(&base, "a", "grind"));
    }

    #[test]
    fn a_line_of_a_generated_module_belongs_to_the_block_that_contains_it() {
        let defs = "import Makoto.Prelude\nimport Makoto.Proof.Termination\n\nnamespace MakotoPkg\nnoncomputable section\n\nstructure m_main.T_P where\n  f_x : Int\nderiving DecidableEq\n\ndef m_main.sf_climb (x0_x : Int) : Int :=\n  (0 : Int)\ntermination_by (x0_x + (1 : Int)).toNat\ndecreasing_by makoto_decreasing\n\nend\nend MakotoPkg\n";
        let at = |line| declaration_at(defs, line);
        assert_eq!(at(1), None);
        assert_eq!(at(5), None);
        assert_eq!(at(6), None);
        assert_eq!(at(7).as_deref(), Some("MakotoPkg.m_main.T_P"));
        assert_eq!(at(9).as_deref(), Some("MakotoPkg.m_main.T_P"));
        assert_eq!(at(10), None);
        assert_eq!(at(11).as_deref(), Some("MakotoPkg.m_main.sf_climb"));
        assert_eq!(at(14).as_deref(), Some("MakotoPkg.m_main.sf_climb"));
        assert_eq!(at(15), None);
        assert_eq!(at(17), None);
        let goals = "import MakotoPkg.Defs\n\nnamespace MakotoPkg.Goals\n\ndef G1 : Prop :=\n  True\n\ndef G2 : Prop :=\n  False\n\nend MakotoPkg.Goals\n";
        assert_eq!(declaration_at(goals, 6).as_deref(), Some("MakotoPkg.Goals.G1"));
        assert_eq!(declaration_at(goals, 9).as_deref(), Some("MakotoPkg.Goals.G2"));
        assert_eq!(declaration_at(goals, 11), None);
    }
}

#[cfg(test)]
mod diagnostic_tests;
