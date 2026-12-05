//! Explicit acquisition and changes to the exact source pins for one root.
use super::{
    objects,
    registry::{Bypass, Finding, Index},
    store, RegistrySelection, SourceLock, LOCK_FILE,
};
use crate::commands::{Ctx, FAILURE, SUCCESS};
use crate::package::{graph::{self, Graph}, plan::source_digest};
use crate::report::Format;
use makoto_base::{digest, to_canonical, Diagnostic, Digest, DigestKind, SourceMap, Span};
use serde::Serialize;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Write;
use std::path::Path;

pub(super) fn result(ctx: &Ctx, result: Result<(), String>) -> i32 {
    match result {
        Ok(()) => SUCCESS,
        Err(message) => {
            ctx.reporter.diagnostic(
                &Diagnostic::error(crate::codes::SOURCE, Span::DUMMY, message),
                &SourceMap::new(),
            );
            FAILURE
        }
    }
}

/// Only the compare-and-swap is serialized. Everything the new lock refers to has already
/// been verified and published to the immutable object store before this point.
fn install(
    control: &Path,
    previous: Option<&SourceLock>,
    proposed: &SourceLock,
) -> Result<(), String> {
    let guard = fs::File::open(control)
        .map_err(|e| format!("cannot open source control directory: {e}"))?;
    guard
        .lock()
        .map_err(|e| format!("cannot lock {}: {e}", control.display()))?;
    let path = control.join(LOCK_FILE);
    let current = SourceLock::read_optional(control)?;
    if current.as_ref() != previous {
        return Err(format!(
            "{LOCK_FILE} changed during acquisition; review the current pins and retry"
        ));
    }
    if current.as_ref() != Some(proposed) {
        // A private staging directory prevents name collisions with package inputs or a
        // stale temporary file. Renaming within the same filesystem is atomic for readers.
        let stage = crate::native::WorkDir::create(control).map_err(|e| e.to_string())?;
        let staged = stage.path().join(LOCK_FILE);
        let bytes = proposed.bytes()?;
        let mut file = fs::File::create_new(&staged).map_err(|e| e.to_string())?;
        file.write_all(&bytes)
            .and_then(|_| file.sync_all())
            .and_then(|_| fs::rename(&staged, &path))
            .map_err(|e| format!("cannot publish {}: {e}", path.display()))?;
    }
    Ok(())
}

fn acquire(
    new_pin: bool,
    control: &Path,
    catalog: Option<&Path>,
    name: &str,
    pin: &objects::Pin,
    online: bool,
) -> Result<objects::Object, String> {
    let checkout = catalog.and_then(Path::parent).map(|dir| dir.join(name));
    let fetch = if new_pin {
        objects::fetch_new
    } else {
        objects::fetch
    };
    fetch(&store(control), name, pin, checkout.as_deref(), online)
}

/// The index is authenticated by a reviewed digest, either supplied now or
/// retained in the root's source lock from an earlier resolution.
#[derive(Clone, Copy)]
pub enum SourceFile<'a> {
    Catalog(&'a Path),
    Index {
        path: &'a Path,
        expected: Option<Digest>,
        previous: Option<&'a Path>,
        pins: &'a BTreeMap<String, String>,
    },
}

enum Available<'a> {
    Exact(BTreeMap<String, objects::Pin>),
    Registry(Index, &'a BTreeMap<String, String>),
}

#[derive(Clone, Copy, Serialize)]
struct Coverage {
    locked_records: usize,
    full_history: bool,
}

impl Coverage {
    fn report(self, ctx: &Ctx) {
        if ctx.reporter.format() == Format::Human {
            let scope = if self.full_history {
                "The full history was checked against the previous index."
            } else {
                "The history of unselected versions was not checked."
            };
            ctx.reporter.text(format!(
                "Checked {} locked records. {scope}\n",
                self.locked_records
            ));
        } else {
            ctx.reporter.record("registry-coverage", json!(self));
        }
    }
}

fn read_index(path: &Path, expected: Option<Digest>) -> Result<Index, String> {
    let index = Index::read(path)?;
    if let Some(expected) = expected {
        if index.digest != expected {
            return Err(format!(
                "registry index digest differs: expected {expected}, found {}",
                index.digest
            ));
        }
    }
    Ok(index)
}

fn check_registry_name(index: &Index, selection: &RegistrySelection) -> Result<(), String> {
    if selection.name != index.registry {
        return Err(format!(
            "the source lock selects registry `{}`, supplied index is `{}`",
            selection.name, index.registry
        ));
    }
    Ok(())
}

impl<'a> SourceFile<'a> {
    fn path(self) -> &'a Path {
        match self {
            Self::Catalog(path) | Self::Index { path, .. } => path,
        }
    }

    fn coverage(self, old: &SourceLock) -> Option<Coverage> {
        match self {
            Self::Catalog(_) => None,
            Self::Index { previous, .. } => Some(Coverage {
                locked_records: old.packages.len(),
                full_history: previous.is_some(),
            }),
        }
    }

    fn read(self, ctx: &Ctx, old: Option<&SourceLock>) -> Result<Available<'a>, String> {
        if let Some(lock) = old {
            super::check_update(lock)?;
        }
        self.read_snapshot(ctx, old)
    }

    fn read_snapshot(self, ctx: &Ctx, old: Option<&SourceLock>) -> Result<Available<'a>, String> {
        match self {
            Self::Catalog(path) => {
                if old.is_some_and(|lock| lock.registry.is_some()) {
                    return Err(
                        "this registry root requires --index for changes to its selection".into(),
                    );
                }
                objects::catalog(path).map(Available::Exact)
            }
            Self::Index {
                path,
                expected,
                previous,
                pins,
            } => {
                let index = read_index(path, expected)?;
                if let Some(old) = old {
                    let selection = old.registry.as_ref().ok_or(
                        "this exact-pin root has no registry selection; fetch the registry root into a separate directory"
                    )?;
                    let checked = if let Some(previous) = previous {
                        let prior = Index::read(previous)?;
                        if prior.digest != selection.index_digest {
                            return Err(format!(
                                "{} is not the snapshot this lock was resolved against: expected {}, found {}",
                                previous.display(), selection.index_digest, prior.digest
                            ));
                        }
                        check_registry_name(&prior, selection)?;
                        if !compare_indexes(ctx, &prior, &index, false)? {
                            return Err(format!(
                                "registry index {} rewrites the previous snapshot {}",
                                index.digest, prior.digest
                            ));
                        }
                        // An extension preserves all earlier pins, so checking the lock
                        // against its original snapshot authenticates both sides.
                        prior.check_lock(old)
                    } else {
                        check_registry_name(&index, selection)?;
                        index.check_lock(old)
                    };
                    if let Some(coverage) = self.coverage(old) {
                        coverage.report(ctx);
                    }
                    checked?;
                    if expected.is_none() && index.digest != selection.index_digest {
                        return Err(format!(
                            "registry index digest differs from {LOCK_FILE}: expected {}, found {}; supply --expect-index after review",
                            selection.index_digest, index.digest
                        ));
                    }
                } else if previous.is_some() {
                    return Err(format!(
                        "--previous-index requires an existing registry {LOCK_FILE}"
                    ));
                } else if expected.is_none() {
                    return Err(
                        "supply --expect-index with the digest of the reviewed registry index"
                            .into(),
                    );
                }
                Ok(Available::Registry(index, pins))
            }
        }
    }
}

pub fn index_digest(ctx: &Ctx, path: &Path) -> i32 {
    result(
        ctx,
        Index::read(path).map(|index| {
            if ctx.reporter.format() == Format::Human {
                ctx.reporter.text(format!("{}\n", index.digest));
            } else {
                ctx.reporter.record(
                    "registry-index",
                    json!({"registry":index.registry, "index_digest":index.digest}),
                );
            }
        }),
    )
}

fn compare_indexes(
    ctx: &Ctx,
    old: &Index,
    new: &Index,
    report_extension: bool,
) -> Result<bool, String> {
    let changes = old.diff(new)?;
    let extends = !changes.iter().any(|change| change.rewritten());
    if report_extension || !extends {
        if ctx.reporter.format() == Format::Human {
            for change in &changes {
                ctx.reporter.text(format!("{change}\n"));
            }
            let verdict = if extends { "extends" } else { "rewrites" };
            ctx.reporter
                .text(format!("{} {verdict} {}\n", new.digest, old.digest));
        } else {
            ctx.reporter.record(
                "registry-diff",
                json!({
                    "registry": old.registry, "old": old.digest, "new": new.digest,
                    "extends": extends, "changes": changes
                }),
            );
        }
    }
    Ok(extends)
}

pub fn index_diff(ctx: &Ctx, old: &Path, new: &Path) -> i32 {
    let compare = || compare_indexes(ctx, &Index::read(old)?, &Index::read(new)?, true);
    match compare() {
        Ok(true) => SUCCESS,
        Ok(false) => FAILURE,
        Err(error) => result(ctx, Err(error)),
    }
}

#[derive(Serialize)]
pub(crate) struct RegistryAudit {
    pub name: String,
    pub index_digest: Digest,
    pub findings: Vec<Finding>,
}

pub(crate) fn audit_index(
    control: &Path,
    path: &Path,
    expected: Option<Digest>,
) -> Result<(RegistryAudit, SourceLock), String> {
    let lock = SourceLock::read(control)?;
    let index = read_index(path, expected)?;
    let findings = if let Some(selection) = &lock.registry {
        check_registry_name(&index, selection)?;
        index.findings(&selection.versions, &lock.packages)
    } else {
        // Format 1 records exact pins. Read their version declarations from the verified objects.
        let mut versions = BTreeMap::new();
        let location = store(control);
        for (name, pin) in &lock.packages {
            let manifest = objects::load(&location, name, pin)?.manifest(name)?;
            versions.insert(name.clone(), manifest.version);
        }
        index.findings(&versions, &lock.packages)
    };
    Ok((
        RegistryAudit {
            name: index.registry,
            index_digest: index.digest,
            findings,
        },
        lock,
    ))
}

pub fn fetch(ctx: &Ctx, catalog: Option<&Path>, root: Option<&str>, online: bool) -> i32 {
    fetch_from(ctx, catalog.map(SourceFile::Catalog), root, None, online)
}

pub fn fetch_from(
    ctx: &Ctx,
    source: Option<SourceFile<'_>>,
    root: Option<&str>,
    requirement: Option<&str>,
    online: bool,
) -> i32 {
    result(ctx, fetch_pins(ctx, source, root, requirement, online))
}

fn resolve_registry(
    control: &Path,
    file: &Path,
    index: &Index,
    root: &str,
    requirement: &str,
    update: Option<(&SourceLock, &str)>,
    pins: &BTreeMap<String, String>,
    online: bool,
) -> Result<(SourceLock, Vec<Bypass>), String> {
    let mut previous = BTreeMap::new();
    if let Some((lock, _)) = update {
        let selection = lock
            .registry
            .as_ref()
            .ok_or("source lock has no registry selection")?;
        for (name, version) in &selection.versions {
            previous.insert(name.clone(), (version.clone(), lock.packages[name].clone()));
        }
    }
    let target = update.map(|(_, name)| name);
    let solution = index.resolve(root, requirement, &previous, target, pins, |name, pin| {
        let object = acquire(
            previous.get(name).map(|(_, old)| old) != Some(pin),
            control,
            Some(file),
            name,
            pin,
            online,
        )?;
        let manifest = object.manifest(name)?;
        let binary_modules = if name == root && manifest.library.is_none() {
            crate::package::snapshot_modules(&object.snapshot()?)
        } else {
            BTreeSet::new()
        };
        Ok(super::registry::CandidateManifest {
            manifest,
            binary_modules,
        })
    })?;
    let selection = RegistrySelection {
        name: index.registry.clone(),
        index_digest: index.digest,
        root_requirement: requirement.to_owned(),
        versions: solution
            .selected
            .iter()
            .map(|(name, (version, _))| (name.clone(), version.clone()))
            .collect(),
    };
    let location = store(control);
    let lock = SourceLock::resolve_registry(root, selection, |name| {
        let (_, pin) = solution
            .selected
            .get(name)
            .ok_or_else(|| format!("no selected version of `{name}`"))?;
        Ok((
            pin.clone(),
            objects::load(&location, name, pin)?.node(name)?,
        ))
    })?;
    Ok((lock, solution.bypassed))
}

fn resolve_editable(
    control: &Path,
    file: &Path,
    index: &Index,
    graph: &Graph,
    pins: &BTreeMap<String, String>,
    online: bool,
) -> Result<(SourceLock, Vec<Bypass>), String> {
    let request = super::registry::RootRequest::Editable(graph);
    let mut candidates = BTreeMap::new();
    let solution = index.resolve(
        &graph.root,
        request,
        &BTreeMap::new(),
        None,
        pins,
        |name, pin| {
            super::ensure_store(control)?;
            let object = acquire(true, control, Some(file), name, pin, online)?;
            let manifest = object.manifest(name)?;
            candidates.insert(
                (name.to_owned(), manifest.version.clone()),
                graph::source_requests(&manifest),
            );
            Ok(super::registry::CandidateManifest {
                manifest,
                binary_modules: BTreeSet::new(),
            })
        },
    )?;
    let mut edges: BTreeMap<_, _> = graph
        .nodes
        .iter()
        .map(|(name, node)| (name.clone(), graph::source_requests(&node.manifest)))
        .collect();
    let mut packages = BTreeMap::new();
    let mut versions = BTreeMap::new();
    for (name, (version, pin)) in solution.selected {
        let declarations = candidates
            .remove(&(name.clone(), version.clone()))
            .expect("the selection contains authenticated candidates");
        edges.insert(name.clone(), declarations);
        versions.insert(name.clone(), version);
        packages.insert(name, pin);
    }
    let selection = RegistrySelection {
        name: index.registry.clone(),
        index_digest: index.digest,
        root_requirement: String::new(),
        versions,
    };
    let lock = SourceLock::new_editable(
        &graph.root,
        graph.nodes.keys().cloned().collect(),
        packages,
        edges,
        selection,
    )?;
    Ok((lock, solution.bypassed))
}

/// Fetching an existing lock replays its reviewed selection. Check operator
/// requirements before acquiring any objects from that lock.
fn check_replay_pins(lock: &SourceLock, pins: &BTreeMap<String, String>) -> Result<(), String> {
    let selection = lock
        .registry
        .as_ref()
        .ok_or("source lock has no registry selection")?;
    for (name, version) in pins {
        let Some(held) = selection.versions.get(name) else {
            return Err(format!(
                "operator --pin {name}={version} names a package outside the locked selection"
            ));
        };
        if version != held {
            let mut message = format!("conflicting requirements for {name}: operator --pin {name}={version}, held version {held} in {LOCK_FILE}");
            if name == &lock.root {
                message.push_str(&format!(
                    "\n  requested root {name} {}",
                    selection.root_requirement
                ));
            }
            for (parent, deps) in &lock.edges {
                if let Some(crate::package::graph::DependencyRequest::Registry(req)) =
                    deps.get(name)
                {
                    message.push_str(&format!(
                        "\n  {parent}/Kamotsu.toml [dependencies.{name}] requires version {:?}",
                        req.version
                    ));
                }
            }
            return Err(message);
        }
    }
    Ok(())
}

fn report_bypasses(ctx: &Ctx, bypassed: &[Bypass]) {
    for candidate in bypassed {
        ctx.reporter.text(format!(
            "bypassed {}@{}: {}\n",
            candidate.name, candidate.version, candidate.reason
        ));
    }
}

fn fetch_pins(
    ctx: &Ctx,
    source: Option<SourceFile<'_>>,
    root: Option<&str>,
    requirement: Option<&str>,
    online: bool,
) -> Result<(), String> {
    let control = &ctx.root;
    if !control.is_dir() {
        return Err(format!(
            "source control directory {} does not exist",
            control.display()
        ));
    }
    let previous = SourceLock::read_optional(control)?;
    let manifest = control.join("Kamotsu.toml");
    let editable = if previous.as_ref().is_some_and(SourceLock::is_editable)
        || (previous.is_none() && manifest.symlink_metadata().is_ok()
            && !matches!(source, Some(SourceFile::Catalog(_))))
    {
        if root.is_some() || requirement.is_some() {
            return Err(format!("{} selects the editable root; omit --root and --version", manifest.display()));
        }
        if previous.is_none() && !matches!(source, Some(SourceFile::Index { .. })) {
            return Err(format!("{} contains an editable Kamotsu.toml; use `kamotsu fetch --index FILE --expect-index DIGEST` for registry dependencies, or choose a separate directory for pinned sources", control.display()));
        }
        Some(graph::editable_for_fetch(control, previous.as_ref())
            .map_err(|e| e.diagnostics.render(&e.map))?)
    } else {
        None
    };
    let available = source
        .map(|file| file.read_snapshot(ctx, previous.as_ref()))
        .transpose()?;
    let file = source.map(SourceFile::path);
    let (lock, bypassed) = if let Some(lock) = &previous {
        if root.is_some_and(|name| name != lock.root) {
            return Err(format!("{LOCK_FILE} selects root `{}`", lock.root));
        }
        if requirement.is_some_and(|r| {
            lock.registry
                .as_ref()
                .is_none_or(|s| s.root_requirement != r)
        }) {
            return Err(format!("root version requirement differs from {LOCK_FILE}"));
        }
        if let Some(Available::Exact(pins)) = &available {
            for (name, pin) in &lock.packages {
                if pins.get(name).is_some_and(|p| p != pin) {
                    return Err(format!("catalog pin for `{name}` differs from {LOCK_FILE}; preview the change with `kamotsu update {name} --preview`"));
                }
            }
        }
        if let Some(Available::Registry(_, pins)) = &available {
            check_replay_pins(lock, pins)?;
        }
        if editable.is_some() {
            super::ensure_store(control)?;
        }
        for (name, pin) in &lock.packages {
            acquire(false, control, file, name, pin, online)?;
        }
        (lock.clone(), Vec::new())
    } else if let Some(graph) = &editable {
        let (Some(Available::Registry(index, pins)), Some(file)) = (available, file) else {
            unreachable!("an initial editable fetch requires an index")
        };
        resolve_editable(control, file, &index, graph, pins, online)?
    } else {
        if manifest.symlink_metadata().is_ok() {
            return Err(format!("{} contains an editable Kamotsu.toml; choose a separate directory for pinned sources", control.display()));
        }
        let root =
            root.ok_or_else(|| format!("initial fetch requires --root to create {LOCK_FILE}"))?;
        match (available, file) {
            (Some(Available::Exact(pins)), _) if requirement.is_none() => {
                let lock = SourceLock::resolve(root, |name| {
                    let pin = pins
                        .get(name)
                        .ok_or_else(|| format!("catalog lacks required package `{name}`"))?;
                    let object = acquire(true, control, file, name, pin, online)?;
                    Ok((pin.clone(), object.node(name)?))
                })?;
                (lock, Vec::new())
            }
            (Some(Available::Registry(index, pins)), Some(file)) => resolve_registry(
                control,
                file,
                &index,
                root,
                requirement.unwrap_or("*"),
                None,
                pins,
                online,
            )?,
            _ => return Err(
                "initial fetch requires --catalog or --index; root version ranges require --index"
                    .into(),
            ),
        }
    };
    if let Some(editable) = editable {
        graph::complete_mixed(&lock, &store(control), editable)
            .map_err(|e| e.diagnostics.render(&e.map))?;
    } else {
        lock.graph(&store(control), control)?;
    }
    install(control, previous.as_ref(), &lock)?;
    ctx.reporter.status(
        "Kamotsu",
        format!(
            "verified {} exact sources for {} ({})",
            lock.packages.len(),
            lock.root,
            lock.digest()?
        ),
    );
    let mut report =
        json!({"root":lock.root,"packages":lock.packages,"source_lock":lock.digest()?});
    if let Some(coverage) = source
        .zip(previous.as_ref())
        .and_then(|(file, lock)| file.coverage(lock))
    {
        report["registry_coverage"] = json!(coverage);
    }
    if let Some(registry) = &lock.registry {
        report["registry"] = json!(registry);
        report["bypassed"] = json!(bypassed);
        if ctx.reporter.format() == Format::Human {
            report_bypasses(ctx, &bypassed);
            for (name, version) in &registry.versions {
                ctx.reporter.text(format!("{name} {version}\n"));
            }
        }
    }
    ctx.reporter.record("fetch", report);
    Ok(())
}

#[derive(Serialize)]
struct Change<'a, T> {
    package: &'a str,
    old: Option<&'a T>,
    new: Option<&'a T>,
}

fn changes<'a, T: PartialEq>(
    old: &'a BTreeMap<String, T>,
    new: &'a BTreeMap<String, T>,
) -> Vec<Change<'a, T>> {
    old.keys()
        .chain(new.keys())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .filter_map(|name| {
            let previous = old.get(name);
            let current = new.get(name);
            (previous != current).then_some(Change {
                package: name,
                old: previous,
                new: current,
            })
        })
        .collect()
}

/// Report changed declarations individually, including both sides of a changed requested path.
fn edge_changes(old: &SourceLock, new: &SourceLock) -> Vec<Value> {
    let mut diff = Vec::new();
    for parent in old
        .edges
        .keys()
        .chain(new.edges.keys())
        .collect::<BTreeSet<_>>()
    {
        let empty = BTreeMap::new();
        let old = old.edges.get(parent).unwrap_or(&empty);
        let new = new.edges.get(parent).unwrap_or(&empty);
        for change in changes(old, new) {
            diff.push(json!({"from":parent,"to":change.package,"old":change.old,"new":change.new}));
        }
    }
    diff
}

fn graph_values(
    graph: &Graph,
    value: impl Fn(&crate::package::graph::Node) -> Value,
) -> BTreeMap<String, Value> {
    graph
        .nodes
        .iter()
        .map(|(name, node)| (name.clone(), value(node)))
        .collect()
}

fn proposal(
    package: &str,
    old: &SourceLock,
    new: &SourceLock,
    before: &Graph,
    after: &Graph,
) -> Result<Value, String> {
    let policy = |g| graph_values(g, |n| n.policy.to_json());
    let capabilities = |g| {
        graph_values(g, |n| {
            json!(n
                .manifest
                .capabilities
                .iter()
                .map(|c| c.as_str())
                .collect::<Vec<_>>())
        })
    };
    let source = |g| graph_values(g, |n| json!(source_digest(n)));
    let mut review = json!({
        "package":package, "root":old.root, "affected_roots":[old.root],
        "starting_lock":old.digest()?, "proposed_lock":new.digest()?,
        "pins":changes(&old.packages,&new.packages), "edges":edge_changes(old,new),
        "source_snapshots":changes(&source(before),&source(after)),
        "policies":changes(&policy(before),&policy(after)),
        "capabilities":changes(&capabilities(before),&capabilities(after)),
        "proof_impact":"pending",
    });
    if let (Some(previous), Some(next)) = (&old.registry, &new.registry) {
        review["registry"] = json!(next.name);
        review["starting_index"] = json!(previous.index_digest);
        review["proposed_index"] = json!(next.index_digest);
        let versions: Vec<_> = changes(&previous.versions, &next.versions)
            .into_iter()
            .map(|change| {
                let mut report = json!(change);
                if let (Some(old), Some(new)) = (change.old, change.new) {
                    if ofuda::names::version_components(new) < ofuda::names::version_components(old)
                    {
                        report["downgrade"] = json!(true);
                    }
                }
                report
            })
            .collect();
        review["versions"] = json!(versions);
    }
    Ok(review)
}

pub fn update(ctx: &Ctx, package: &str, catalog: &Path, apply: Option<&str>, online: bool) -> i32 {
    update_from(ctx, package, SourceFile::Catalog(catalog), apply, online)
}

pub fn update_from(
    ctx: &Ctx,
    package: &str,
    source: SourceFile<'_>,
    apply: Option<&str>,
    online: bool,
) -> i32 {
    result(ctx, update_pin(ctx, package, source, apply, online))
}

fn update_pin(
    ctx: &Ctx,
    package: &str,
    source: SourceFile<'_>,
    apply: Option<&str>,
    online: bool,
) -> Result<(), String> {
    let control = &ctx.root;
    let old = SourceLock::read_optional(control)?
        .ok_or_else(|| format!("no {LOCK_FILE} for {}; run fetch first", control.display()))?;
    if !old.packages.contains_key(package) {
        return Err(format!(
            "package `{package}` is outside the source closure of `{}`",
            old.root
        ));
    }
    let available = source.read(ctx, Some(&old))?;
    let catalog = source.path();
    let location = store(control);
    let starting_graph = || {
        // A control directory may have the reviewed lock before it has the old objects.
        for (name, pin) in &old.packages {
            if !location
                .join(&pin.sha256)
                .try_exists()
                .map_err(|e| e.to_string())?
            {
                acquire(false, control, Some(catalog), name, pin, online)?;
            }
        }
        old.graph(&location, control)
    };
    let (before, new, bypassed) = match &available {
        Available::Registry(index, pins) => {
            let selection = old
                .registry
                .as_ref()
                .ok_or("source lock has no registry selection")?;
            // A hard resolution refusal needs no proposal. Acquire the old graph
            // for comparison only once there is a proposed selection to review.
            let (new, bypassed) = resolve_registry(
                control,
                catalog,
                index,
                &old.root,
                &selection.root_requirement,
                Some((&old, package)),
                pins,
                online,
            )?;
            (starting_graph()?, new, bypassed)
        }
        Available::Exact(proposed) => {
            let before = starting_graph()?;
            let target = proposed.get(package).ok_or_else(|| {
                format!("no proposed pin for `{package}` in {}", catalog.display())
            })?;
            let lock = SourceLock::resolve(&old.root, |name| {
                // Pin every unrelated existing dependency to its reviewed version. Only consult the
                // proposal catalog for the named target and dependencies newly introduced by it.
                let pin = if name == package {
                    target
                } else {
                    old.packages
                        .get(name)
                        .or_else(|| proposed.get(name))
                        .ok_or_else(|| {
                            format!("catalog lacks newly required dependency `{name}`")
                        })?
                };
                let object = acquire(
                    old.packages.get(name) != Some(pin),
                    control,
                    Some(catalog),
                    name,
                    pin,
                    online,
                )?;
                Ok((pin.clone(), object.node(name)?))
            })?;
            (before, lock, Vec::new())
        }
    };
    let after = new.graph(&location, control)?;
    let mut review = proposal(package, &old, &new, &before, &after)?;
    if let Some(coverage) = source.coverage(&old) {
        review["registry_coverage"] = json!(coverage);
    }
    // Review both selections against the supplied snapshot. The starting lock contains
    // the previous snapshot's digest, but does not include a copy of its notices.
    let mut findings = BTreeMap::new();
    if let Available::Registry(index, pins) = &available {
        review["bypassed"] = json!(bypassed);
        if !pins.is_empty() {
            review["operator_pins"] = json!(pins);
        }
        for (side, lock) in [("old", &old), ("proposed", &new)] {
            let selection = lock.registry.as_ref().expect("registry resolution");
            findings.insert(side, index.findings(&selection.versions, &lock.packages));
        }
        review["registry_findings"] = json!(findings);
    }
    let canonical =
        to_canonical(&json!(["makoto.source-update.v1", review])).map_err(|e| e.to_string())?;
    let id = digest(DigestKind::Source, canonical.as_bytes()).to_string();
    if let Some(expected) = apply {
        if expected != id {
            return Err(format!("update proposal differs from reviewed digest {expected}; current proposal is {id}; run --preview again"));
        }
        install(control, Some(&old), &new)?;
    }
    review["proposal_digest"] = json!(id);
    review["applied"] = json!(apply.is_some());
    if ctx.reporter.format() == Format::Human {
        let operation = if apply.is_some() {
            "Applied"
        } else {
            "Preview"
        };
        ctx.reporter.text(format!(
            "{operation} update of {package} for {}\n",
            old.root
        ));
        ctx.reporter.text(format!(
            "Starting lock {}\nProposed lock {}\n",
            old.digest()?,
            new.digest()?
        ));
        if let Some(index) = review["proposed_index"].as_str() {
            ctx.reporter.text(format!("Registry index {index}\n"));
        }
        report_bypasses(ctx, &bypassed);
        for (side, notices) in findings {
            for notice in notices {
                ctx.reporter.text(format!("{side} selection: {notice}\n"));
            }
        }
        for (field, title) in [
            ("versions", "Version"),
            ("pins", "Pin"),
            ("edges", "Dependency"),
            ("source_snapshots", "Package sources"),
            ("policies", "Policy"),
            ("capabilities", "Capabilities"),
        ] {
            for change in review[field].as_array().into_iter().flatten() {
                let subject = if field == "edges" {
                    format!(
                        "{} → {}",
                        change["from"].as_str().unwrap_or_default(),
                        change["to"].as_str().unwrap_or_default()
                    )
                } else {
                    change["package"].as_str().unwrap_or_default().to_owned()
                };
                let label = if change["downgrade"] == true {
                    " (downgrade)"
                } else {
                    ""
                };
                ctx.reporter.text(format!(
                    "{title} {subject}  {} → {}{label}\n",
                    change["old"], change["new"]
                ));
            }
        }
        ctx.reporter.text(format!(
            "Proof impact pending goal regeneration.\nProposal {id}\n"
        ));
    } else {
        ctx.reporter.record("update", review);
    }
    Ok(())
}
