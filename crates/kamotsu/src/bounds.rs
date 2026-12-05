//! `kamotsu test --bounds` (`kotowari/05-toolchain.md` §2.4): check and test the root at the
//! floor of each of its direct registry ranges, one range at a time and then all together.
//!
//! The root's closure is frozen once ([`crate::package::frozen`]). Each case solves afresh
//! against the reviewed index of the active selection with the floors as exact operator
//! pins ([`crate::sources::bounds`]), writes the canonical lock under
//! `target/kamotsu/bounds/v1/<run>/`, compiles the graph reconstructed from exactly that
//! lock and the frozen editable buffers, admits it with ordinary `compiler::check`, and runs
//! the interpreted tests and examples. Neither active lock is written.

use crate::codes;
use crate::commands::{test, Ctx, FAILURE, INFRASTRUCTURE, SUCCESS, USAGE};
use crate::package::frozen::{self, Frozen};
use crate::package::graph::Graph;
use crate::package::LoadError;
use crate::sources::{self, bounds::Selection, SourceLock};
use makoto_base::{digest, to_canonical, Diagnostic, Diagnostics, Digest, DigestKind, SourceMap, Span};
use ofuda::VersionRange;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::io::Write;
use std::path::{Path, PathBuf};

/// The domain tag of a bounds run identity.
const RUN_TAG: &str = "makoto.bounds-run.v1";

/// The options of `kamotsu test --bounds`.
#[derive(Clone, Debug, Default)]
pub struct Options {
    /// `--index FILE`: the reviewed index of the active selection.
    pub index: Option<PathBuf>,
    /// `--expect-index DIGEST`.
    pub expect_index: Option<Digest>,
    /// Every `--pin NAME=VERSION`, applied to every case.
    pub pins: BTreeMap<String, String>,
}

/// One case: a single floor (`one`, with its package) or all of them (`joint`).
struct Case<'a> {
    package: Option<&'a str>,
    forced: Vec<&'a str>,
}

impl Case<'_> {
    fn label(&self) -> String {
        match self.package {
            Some(name) => format!("one/{name}"),
            None => "joint".into(),
        }
    }
}

/// A direct registry range of the root and the floor it forces, or why it has none.
struct Floor {
    range: String,
    version: Option<String>,
    unusable: Option<String>,
}

/// The outcome of one case for its record and the exit status.
struct Outcome {
    lock: Option<Digest>,
    path: Option<PathBuf>,
    stage: &'static str,
    status: i32,
    reason: Option<String>,
}

impl Outcome {
    fn failed(stage: &'static str, status: i32, reason: String) -> Self {
        Outcome { lock: None, path: None, stage, status, reason: Some(reason) }
    }
}

/// Run every case and report a `bounds_case` record each, then the `bounds` record. The
/// exit status is 0 when every case passes, 3 when every failure is infrastructure, else 1.
pub fn run(ctx: &Ctx, options: &Options) -> i32 {
    let r = ctx.reporter;
    let control = &ctx.root;
    let frozen = match frozen::freeze(control, None) {
        Ok(frozen) => frozen,
        Err(diagnostics) => {
            r.diagnostics(&diagnostics, &SourceMap::new());
            return crate::commands::exit_for(&diagnostics);
        }
    };
    let root = &frozen.graph.nodes[&frozen.graph.root];
    let ranges = &root.manifest.registry_dependencies;
    let active = frozen.graph.source_lock.clone();
    let usage = |message: &str| {
        r.diagnostic(&Diagnostic::error(codes::USAGE, Span::DUMMY, message), &SourceMap::new());
        USAGE
    };
    let selection = match (&options.index, ranges.is_empty()) {
        (Some(_), true) => {
            return usage(&format!(
                "`{}` declares no registry range, so `test --bounds` takes no --index, --expect-index or --pin; it checks and tests the active selection once",
                frozen.graph.root
            ))
        }
        (None, false) => {
            return usage("`test --bounds` with registry ranges requires --index with the reviewed index of the active selection")
        }
        (None, true) => None,
        (Some(file), false) => {
            let opened = active
                .as_ref()
                .ok_or_else(|| format!("{} has no source selection", control.display()))
                .and_then(|lock| editable_pins(lock, &options.pins).map(|()| lock))
                .and_then(|lock| Selection::open(lock, file, options.expect_index));
            match opened {
                Ok(selection) => Some(selection),
                Err(reason) => {
                    r.diagnostic(
                        &Diagnostic::error(codes::SOURCE, Span::DUMMY, format!("cannot start a bounds run: {reason}")),
                        &SourceMap::new(),
                    );
                    return FAILURE;
                }
            }
        }
    };
    let source_lock = match active.as_ref().map(SourceLock::digest).transpose() {
        Ok(digest) => digest,
        Err(reason) => {
            r.diagnostic(
                &Diagnostic::error(codes::SOURCE, Span::DUMMY, format!("cannot start a bounds run: {reason}")),
                &SourceMap::new(),
            );
            return FAILURE;
        }
    };
    let proof_lock = root.snapshot.lock().map(|bytes| digest(DigestKind::Source, bytes));
    let index = selection.as_ref().map(Selection::index_digest);
    let run = to_canonical(&json!([
        RUN_TAG,
        [frozen.id, source_lock, index, proof_lock, crate::identity::build_digest(), options.pins]
    ]))
    .map(|canonical| digest(DigestKind::Source, canonical.as_bytes()).to_hex())
    .expect("run inputs have canonical JSON encodings");
    let directory = ctx.target().join("kamotsu/bounds/v1").join(&run);
    r.status("Bounds", format!("run {run} for {} {}", frozen.closure.root, frozen.closure.version));

    let mut outcomes = Vec::new();
    match &selection {
        None => {
            let case = Case { package: None, forced: Vec::new() };
            let outcome = replay(ctx, &case, &frozen, active.as_ref(), &directory.join("joint"));
            outcomes.push(report(ctx, &case, &BTreeMap::new(), outcome));
        }
        Some(selection) => {
            let floors: BTreeMap<&str, Floor> = ranges
                .iter()
                .map(|(name, dependency)| (name.as_str(), floor(selection, name, &dependency.version)))
                .collect();
            let mut cases: Vec<Case> = floors
                .keys()
                .map(|name| Case { package: Some(name), forced: vec![name] })
                .collect();
            cases.push(Case { package: None, forced: floors.keys().copied().collect() });
            for case in &cases {
                let path = match case.package {
                    Some(name) => directory.join("one").join(hex(name)),
                    None => directory.join("joint"),
                };
                let outcome = solve_case(ctx, &frozen, selection, &floors, case, options, &path);
                outcomes.push(report(ctx, case, &floors, outcome));
            }
        }
    }
    let passed = outcomes.iter().filter(|status| **status == SUCCESS).count();
    let all = passed == outcomes.len();
    r.status("Bounds", format!("{passed} of {} bounds cases passed", outcomes.len()));
    r.record(
        "bounds",
        json!({
            "root": frozen.closure.root, "run": run, "index": index,
            "cases": outcomes.len(), "passed": all, "closure": frozen.id,
        }),
    );
    if all {
        SUCCESS
    } else if outcomes.iter().all(|status| matches!(*status, SUCCESS | INFRASTRUCTURE)) {
        INFRASTRUCTURE
    } else {
        FAILURE
    }
}

/// An editable name is not a pin (D-102): a `--pin` naming an editable package of the
/// frozen closure is refused before any case, in the words `update` uses for the same name.
fn editable_pins(lock: &SourceLock, pins: &BTreeMap<String, String>) -> Result<(), String> {
    match pins.iter().find(|(name, _)| lock.editable.binary_search(name).is_ok()) {
        Some((name, version)) => Err(format!(
            "operator --pin {name}={version}: package `{name}` is editable in {}: its sources are read in place and it has no pin to choose",
            sources::LOCK_FILE
        )),
        None => Ok(()),
    }
}

/// The floor of a direct range (`ofuda::VersionRange::floor`), which must also be a
/// non-yanked release of the index.
fn floor(selection: &Selection, name: &str, range: &str) -> Floor {
    let version = VersionRange::parse(range).ok().and_then(|parsed| parsed.floor());
    let unusable = match &version {
        None => Some(no_floor(name, range)),
        Some(version) => selection.check_floor(name, version).err(),
    };
    Floor { range: range.to_owned(), version, unusable }
}

fn no_floor(name: &str, range: &str) -> String {
    format!("{name} range {range} has no usable declared inclusive floor")
}

/// The lowercase hexadecimal of a package name's bytes: the directory of its single case.
fn hex(name: &str) -> String {
    name.bytes().map(|b| format!("{b:02x}")).collect()
}

/// A case without ranges: the active selection (or none) is the joint lock.
fn replay(ctx: &Ctx, case: &Case, frozen: &Frozen, active: Option<&SourceLock>, directory: &Path) -> Outcome {
    let mut recorded = (None, None);
    if let Some(lock) = active {
        match persist(lock, directory) {
            Ok(written) => recorded = written,
            Err(reason) => return unresolved(ctx, case, reason),
        }
    }
    compile_and_test(ctx, frozen.graph.clone(), recorded)
}

/// A case that has no usable selection (`K0509`).
fn unresolved(ctx: &Ctx, case: &Case, reason: String) -> Outcome {
    ctx.reporter.diagnostic(
        &Diagnostic::error(
            codes::BOUNDS_RESOLVE,
            Span::DUMMY,
            format!("cannot resolve bounds case {}: {reason}", case.label()),
        ),
        &SourceMap::new(),
    );
    Outcome::failed("resolve", FAILURE, reason)
}

fn solve_case(
    ctx: &Ctx,
    frozen: &Frozen,
    selection: &Selection,
    floors: &BTreeMap<&str, Floor>,
    case: &Case,
    options: &Options,
    directory: &Path,
) -> Outcome {
    let r = ctx.reporter;
    let label = case.label();
    // Stage floor: every forced floor exists and is not yanked.
    let mut unusable = Vec::new();
    for name in &case.forced {
        let floor = &floors[name];
        if let Some(reason) = &floor.unusable {
            let mut d = Diagnostic::error(codes::BOUNDS_FLOOR, Span::DUMMY, no_floor(name, &floor.range));
            if floor.version.is_some() {
                d = d.with_note(reason.clone());
            }
            r.diagnostic(&d.with_note(format!("in bounds case {label}")), &SourceMap::new());
            unusable.push(reason.clone());
        }
    }
    if !unusable.is_empty() {
        return Outcome::failed("floor", FAILURE, unusable.join("; "));
    }
    let unresolved = |reason: String| unresolved(ctx, case, reason);
    // Stage resolve: the floors are exact operator pins beside every `--pin`.
    let mut pins = options.pins.clone();
    for name in &case.forced {
        let version = floors[name].version.clone().expect("a usable floor");
        if let Some(pin) = pins.insert(name.to_string(), version.clone()).filter(|pin| *pin != version) {
            return unresolved(format!("operator --pin {name}={pin} conflicts with floor {name}@{version}"));
        }
    }
    let editable = editable_closure(frozen);
    let lock = match selection.solve(&ctx.root, editable.as_ref(), &pins) {
        Ok(lock) => lock,
        Err(reason) => return unresolved(reason),
    };
    let versions = &lock.registry.as_ref().expect("a bounds case has a registry selection").versions;
    for name in &case.forced {
        let floor = floors[name].version.as_deref();
        if versions.get(*name).map(String::as_str) != floor {
            return unresolved(format!("the selection does not hold the floor of {name}"));
        }
    }
    let recorded = match persist(&lock, directory) {
        Ok(recorded) => recorded,
        Err(reason) => return unresolved(reason),
    };
    // The graph of exactly the written lock, with the frozen editable buffers or, for a
    // pinned root, the proof lock bytes captured with the closure.
    let store = sources::store(&ctx.root);
    let graph = match editable {
        Some(editable) => crate::package::graph::complete_mixed(&lock, &store, editable),
        None => lock.checked_pinned_graph(&store, frozen.graph.nodes[&frozen.graph.root].snapshot.lock()),
    };
    let graph = match graph {
        Ok(graph) => graph,
        Err(error) => return stopped_compile(ctx, recorded, error),
    };
    compile_and_test(ctx, graph, recorded)
}

/// The editable closure of a format 3 root, taken from the frozen graph, so that every case
/// compiles the buffers read once.
fn editable_closure(frozen: &Frozen) -> Option<Graph> {
    let lock = frozen.graph.source_lock.as_ref().filter(|lock| lock.is_editable())?;
    let mut graph = frozen.graph.clone();
    graph.retain(|name| lock.editable.iter().any(|editable| editable == name));
    graph.source_lock = None;
    Some(graph)
}

/// Write `lock` canonically as `directory/Kamotsu.sources.lock`. An existing file must hold
/// the same bytes.
fn persist(lock: &SourceLock, directory: &Path) -> Result<(Option<Digest>, Option<PathBuf>), String> {
    let bytes = lock.bytes()?;
    let path = directory.join(sources::LOCK_FILE);
    publish(directory, &path, &bytes)?;
    Ok((Some(digest(DigestKind::Source, &bytes)), Some(path)))
}

/// Publish `bytes` at `path` without ever replacing a file there: the bytes are staged in a
/// private directory beside it and the staged file is linked to the final name, which fails
/// when the name exists. A file published first, by an earlier or a concurrent run, must
/// hold the same bytes.
fn publish(directory: &Path, path: &Path, bytes: &[u8]) -> Result<(), String> {
    let stage = crate::native::WorkDir::create(directory)
        .map_err(|e| format!("cannot create a staging directory in {}: {e}", directory.display()))?;
    let staged = stage.path().join(sources::LOCK_FILE);
    let mut file = std::fs::File::create_new(&staged).map_err(|e| format!("cannot write {}: {e}", staged.display()))?;
    file.write_all(bytes)
        .and_then(|_| file.sync_all())
        .map_err(|e| format!("cannot write {}: {e}", staged.display()))?;
    match std::fs::hard_link(&staged, path) {
        Ok(()) => Ok(()),
        Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
            let existing = std::fs::read(path).map_err(|e| format!("cannot read {}: {e}", path.display()))?;
            if existing == bytes {
                Ok(())
            } else {
                Err(format!("{} exists with different bytes; remove it to rerun this case", path.display()))
            }
        }
        Err(e) => Err(format!("cannot write {}: {e}", path.display())),
    }
}

/// Compile the graph, admit the package and run its tests. The compiled selection must be
/// the recorded one.
fn compile_and_test(ctx: &Ctx, graph: Graph, recorded: (Option<Digest>, Option<PathBuf>)) -> Outcome {
    let compiled = |lock: Option<&SourceLock>| lock.map(SourceLock::digest).transpose();
    let (lock, path) = recorded;
    let finish = |stage: &'static str, status: i32, reason: Option<String>| Outcome {
        lock,
        path: path.clone(),
        stage,
        status,
        reason,
    };
    if !matches!(compiled(graph.source_lock.as_ref()), Ok(digest) if digest == lock) {
        let reason = "the reconstructed graph differs from the recorded selection";
        return finish("check", FAILURE, Some(reason.into()));
    }
    let pkg = match frozen::compile(&ctx.root, graph) {
        Ok(pkg) => pkg,
        Err(error) => return stopped_compile(ctx, (lock, path.clone()), error),
    };
    if !matches!(compiled(pkg.source_lock.as_ref()), Ok(digest) if digest == lock) {
        let reason = "the compiled selection differs from the recorded selection";
        return finish("check", FAILURE, Some(reason.into()));
    }
    ctx.reporter.status(
        "Makotoc",
        format!("front end checked {} {} for this case", pkg.manifest.name, pkg.manifest.version),
    );
    match test::loaded(ctx, &pkg, false) {
        Ok(()) => finish("done", SUCCESS, None),
        Err(stop) => {
            let stage = match stop.stage {
                test::Stage::Check => "check",
                test::Stage::Test => "test",
            };
            finish(stage, stop.status, Some(stop.reason))
        }
    }
}

/// A capture or compilation that failed: report its diagnostics; the first error is the
/// reason.
fn stopped_compile(ctx: &Ctx, recorded: (Option<Digest>, Option<PathBuf>), error: LoadError) -> Outcome {
    ctx.reporter.diagnostics(&error.diagnostics, &error.map);
    let reason = first_error(&error.diagnostics);
    let (lock, path) = recorded;
    Outcome { lock, path, stage: "check", status: crate::commands::exit_for(&error.diagnostics), reason: Some(reason) }
}

fn first_error(diagnostics: &Diagnostics) -> String {
    diagnostics
        .iter()
        .find(|d| d.severity == makoto_base::Severity::Error)
        .map_or_else(|| "the package did not compile".into(), |d| format!("{}: {}", d.code, d.message))
}

/// Report one case and return its exit status.
fn report(ctx: &Ctx, case: &Case, floors: &BTreeMap<&str, Floor>, outcome: Outcome) -> i32 {
    let r = ctx.reporter;
    let label = case.label();
    let passed = outcome.status == SUCCESS;
    if !passed && matches!(outcome.stage, "check" | "test") {
        let reason = outcome.reason.clone().unwrap_or_default();
        r.diagnostic(
            &Diagnostic::error(
                codes::BOUNDS_CASE,
                Span::DUMMY,
                format!("bounds case {label} failed during {}: {reason}", outcome.stage),
            ),
            &SourceMap::new(),
        );
    }
    let floors: BTreeMap<&str, Value> = case
        .forced
        .iter()
        .map(|name| (*name, json!(floors[name].version)))
        .collect();
    let verdict = if passed { "passed" } else { "FAILED" };
    r.status("Bounds", format!("case {label} ... {verdict} at {}", outcome.stage));
    r.record(
        "bounds_case",
        json!({
            "case": if case.package.is_some() { "one" } else { "joint" },
            "package": case.package,
            "floors": floors,
            "lock": outcome.lock,
            "lock_path": outcome.path.map(|p| p.display().to_string()),
            "stage": outcome.stage,
            "passed": passed,
            "reason": outcome.reason,
        }),
    );
    outcome.status
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::native::WorkDir;
    use std::fs;

    /// A published case lock is never replaced: a later publication compares bytes.
    #[test]
    fn a_published_case_lock_is_never_replaced() {
        let tmp = WorkDir::create(&std::env::temp_dir()).unwrap();
        let directory = tmp.path().join("one/6c656166");
        let path = directory.join(sources::LOCK_FILE);
        publish(&directory, &path, b"first").unwrap();
        publish(&directory, &path, b"first").unwrap();
        let refused = publish(&directory, &path, b"second").unwrap_err();
        assert!(refused.contains("exists with different bytes"), "{refused}");
        assert_eq!(fs::read(&path).unwrap(), b"first");
        // No staging directory is left behind.
        assert_eq!(fs::read_dir(&directory).unwrap().count(), 1);
    }

    /// Concurrent runs publishing different bytes under one name: exactly one wins, and the
    /// file holds its bytes.
    #[test]
    fn concurrent_publications_have_one_winner() {
        let tmp = WorkDir::create(&std::env::temp_dir()).unwrap();
        let directory = tmp.path().join("joint");
        let path = directory.join(sources::LOCK_FILE);
        let start = std::sync::Barrier::new(8);
        let results: Vec<(usize, Result<(), String>)> = std::thread::scope(|scope| {
            let handles: Vec<_> = (0..8)
                .map(|i| {
                    let (start, directory, path) = (&start, &directory, &path);
                    scope.spawn(move || {
                        start.wait();
                        (i, publish(directory, path, format!("lock {i}").as_bytes()))
                    })
                })
                .collect();
            handles.into_iter().map(|h| h.join().unwrap()).collect()
        });
        let winners: Vec<usize> = results.iter().filter(|(_, r)| r.is_ok()).map(|(i, _)| *i).collect();
        assert_eq!(winners.len(), 1, "{results:?}");
        assert_eq!(fs::read(&path).unwrap(), format!("lock {}", winners[0]).as_bytes());
        assert!(results.iter().all(|(_, r)| r.as_ref().map_or_else(|e| e.contains("exists with different bytes"), |()| true)));
    }
}
