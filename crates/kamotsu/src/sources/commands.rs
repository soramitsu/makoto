//! Explicit acquisition and changes to the exact source pins for one root.
use super::{
    objects,
    registry::{Bypass, Finding, Index, Release, Skip},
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

pub(super) fn read_index(path: &Path, expected: Option<Digest>) -> Result<Index, String> {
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

pub(super) fn check_registry_name(index: &Index, selection: &RegistrySelection) -> Result<(), String> {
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

pub(super) fn resolve_registry(
    control: &Path,
    file: &Path,
    index: &Index,
    root: &str,
    requirement: &str,
    update: Option<(&SourceLock, Release<'_>)>,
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
    let fetch = BTreeSet::new();
    let release = update.map_or(Release::Named(&fetch), |(_, release)| release);
    let solution = index.solve(root, requirement, &previous, release, pins, |name, pin| {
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
        let locations = object
            .manifest_text()
            .map(|text| super::registry::declaration_lines(text, &manifest))
            .unwrap_or_default();
        Ok(super::registry::CandidateManifest {
            manifest,
            binary_modules,
            locations,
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

/// An update of a format 3 lock: the starting lock, what it releases, and the
/// reviewed digest when applying.
pub(super) struct Reconcile<'a> {
    pub old: &'a SourceLock,
    pub release: Release<'a>,
    pub apply: Option<&'a str>,
}

/// A reviewed preview acquired every object that the same inputs read. Applying it
/// therefore refuses to acquire, and a changed manifest leaves the store as it was.
fn reviewed_object(
    control: &Path,
    name: &str,
    pin: &objects::Pin,
    reviewed: &str,
) -> Result<(), String> {
    let path = store(control).join(&pin.sha256);
    match path.symlink_metadata() {
        Ok(_) => Ok(()),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Err(format!(
            "cannot apply reviewed proposal {reviewed}: {name} at {} is not in the object store, so the inputs differ from its preview; run --preview again",
            pin.revision
        )),
        Err(e) => Err(format!("cannot inspect {}: {e}", path.display())),
    }
}

/// Select the registry pins of an editable closure. A first fetch holds nothing. An update
/// holds every starting pin that it does not release, except names that are editable now.
pub(super) fn resolve_editable(
    control: &Path,
    file: &Path,
    index: &Index,
    graph: &Graph,
    pins: &BTreeMap<String, String>,
    update: Option<Reconcile<'_>>,
    online: bool,
) -> Result<(SourceLock, Vec<Bypass>), String> {
    use super::registry::RootRequest;
    let mut locked = BTreeMap::new();
    let first = BTreeSet::new();
    let (request, release, reviewed) = match &update {
        None => (RootRequest::Editable(graph), Release::Named(&first), None),
        Some(update) => {
            let selection = update
                .old
                .registry
                .as_ref()
                .ok_or("source lock has no registry selection")?;
            for (name, version) in &selection.versions {
                if !graph.nodes.contains_key(name) {
                    let pin = update.old.packages[name].clone();
                    locked.insert(name.clone(), (version.clone(), pin));
                }
            }
            (
                RootRequest::EditableUpdate(graph),
                update.release,
                update.apply,
            )
        }
    };
    let mut candidates = BTreeMap::new();
    let solution = index.solve(
        &graph.root,
        request,
        &locked,
        release,
        pins,
        |name, pin| {
            if let Some(reviewed) = reviewed {
                reviewed_object(control, name, pin, reviewed)?;
            }
            super::ensure_store(control)?;
            let new_pin = locked.get(name).map(|(_, old)| old) != Some(pin);
            let object = acquire(new_pin, control, Some(file), name, pin, online)?;
            let manifest = object.manifest(name)?;
            candidates.insert(
                (name.to_owned(), manifest.version.clone()),
                graph::source_requests(&manifest),
            );
            let locations = object
                .manifest_text()
                .map(|text| super::registry::declaration_lines(text, &manifest))
                .unwrap_or_default();
            Ok(super::registry::CandidateManifest {
                manifest,
                binary_modules: BTreeSet::new(),
                locations,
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
        resolve_editable(control, file, &index, graph, pins, None, online)?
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

/// The packages whose source snapshots, policies and capabilities a proposal compares.
/// An editable root's own packages are reviewed in their checkouts instead.
type Reviewed<'a> = BTreeMap<&'a str, &'a graph::Node>;

fn every_node(graph: &Graph) -> Reviewed<'_> {
    graph
        .nodes
        .iter()
        .map(|(name, node)| (name.as_str(), node))
        .collect()
}

fn graph_values(
    nodes: &Reviewed,
    value: impl Fn(&graph::Node) -> Value,
) -> BTreeMap<String, Value> {
    nodes
        .iter()
        .map(|(name, node)| ((*name).to_owned(), value(node)))
        .collect()
}

/// Each named package moved or kept. A kept target says why, and every newer release
/// the selection did not take is listed with the kind of reason that stopped it.
fn outcomes(
    packages: &BTreeSet<String>,
    old: &SourceLock,
    new: &SourceLock,
    before: &Reviewed,
    after: &Reviewed,
    passed: &[Bypass],
) -> Vec<Value> {
    let version = |lock: &SourceLock, nodes: &Reviewed, name: &str| match &lock.registry {
        Some(selection) => selection.versions[name].clone(),
        None => nodes[name].manifest.version.clone(),
    };
    packages
        .iter()
        .map(|name| {
            let (from, to) = (version(old, before, name), version(new, after, name));
            let moved = old.packages[name] != new.packages[name];
            let current = ofuda::names::version_components(&to);
            let mut newer: Vec<_> = passed
                .iter()
                .filter(|b| &b.name == name && ofuda::names::version_components(&b.version) > current)
                .collect();
            newer.sort_by_cached_key(|b| {
                (std::cmp::Reverse(ofuda::names::version_components(&b.version)), *b)
            });
            let not_taken: Vec<_> = newer
                .iter()
                .map(|b| json!({"version":b.version, "kind":b.kind.label(), "reason":b.reason, "held":b.held}))
                .collect();
            let mut report = json!({
                "package":name, "outcome": if moved { "moved" } else { "kept" },
                "old":{"version":from, "pin":old.packages[name]},
                "new":{"version":to, "pin":new.packages[name]},
                "not_taken":not_taken,
            });
            if !moved {
                report["reason"] = json!(if old.registry.is_none() {
                    "the catalog proposes the locked pin"
                } else if newer.is_empty() {
                    "the supplied index has no newer release"
                } else {
                    "no newer release is admissible"
                });
            }
            report
        })
        .collect()
}

fn proposal(
    packages: &BTreeSet<String>,
    old: &SourceLock,
    new: &SourceLock,
    before: &Reviewed,
    after: &Reviewed,
    passed: &[Bypass],
) -> Result<Value, String> {
    let policy = |g| graph_values(g, |n| n.policy.to_json());
    let capabilities = |g| graph_values(g, capability_names);
    let source = |g| graph_values(g, |n| json!(source_digest(n)));
    let introduced: Vec<_> = new
        .packages
        .keys()
        .filter(|n| !old.packages.contains_key(*n))
        .collect();
    let dropped: Vec<_> = old
        .packages
        .keys()
        .filter(|n| !new.packages.contains_key(*n))
        .collect();
    let mut review = json!({
        "packages":packages, "root":old.root, "affected_roots":[old.root],
        "starting_lock":old.digest()?, "proposed_lock":new.digest()?,
        "unchanged": old.bytes()? == new.bytes()?,
        "targets":outcomes(packages, old, new, before, after, passed),
        "introduced":introduced, "dropped":dropped,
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
        // R8 bypasses keep their earlier shape. Range exclusions name the held releases
        // that would have to move.
        let kind = |kind: Skip| passed.iter().filter(move |b| b.kind == kind);
        review["bypassed"] = json!(kind(Skip::Bypassed).collect::<Vec<_>>());
        review["excluded"] = json!(kind(Skip::Excluded)
            .map(|b| json!({"name":b.name, "version":b.version, "reason":b.reason, "held":b.held}))
            .collect::<Vec<_>>());
    }
    Ok(review)
}

pub fn update(
    ctx: &Ctx,
    packages: &BTreeSet<String>,
    catalog: &Path,
    apply: Option<&str>,
    online: bool,
) -> i32 {
    update_from(ctx, packages, SourceFile::Catalog(catalog), apply, online)
}

pub fn update_from(
    ctx: &Ctx,
    packages: &BTreeSet<String>,
    source: SourceFile<'_>,
    apply: Option<&str>,
    online: bool,
) -> i32 {
    result(ctx, update_pin(ctx, packages, source, apply, online))
}

fn dropped_target(name: &str, root: &str) -> String {
    format!("update target `{name}` is not reached by the proposed source graph of `{root}`: no selected manifest declares it\n  update without naming `{name}`; the proposal then lists it as dropped")
}

/// The releasable set is exactly the named packages, fixed before any resolution.
/// Every other reached lock entry keeps its pin, and every named package must remain.
fn update_pin(
    ctx: &Ctx,
    packages: &BTreeSet<String>,
    source: SourceFile<'_>,
    apply: Option<&str>,
    online: bool,
) -> Result<(), String> {
    let control = &ctx.root;
    let old = SourceLock::read_optional(control)?
        .ok_or_else(|| format!("no {LOCK_FILE} for {}; run fetch first", control.display()))?;
    if old.is_editable() {
        return update_editable(ctx, &old, packages, source, apply, online);
    }
    if packages.is_empty() {
        return Err("name at least one package of the source lock to update".into());
    }
    for package in packages {
        if !old.packages.contains_key(package) {
            return Err(format!(
                "package `{package}` is outside the source closure of `{}`",
                old.root
            ));
        }
    }
    let available = source.read_snapshot(ctx, Some(&old))?;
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
    let (before, new, passed) = match &available {
        Available::Registry(index, pins) => {
            let selection = old
                .registry
                .as_ref()
                .ok_or("source lock has no registry selection")?;
            // A hard resolution refusal needs no proposal. Acquire the old graph
            // for comparison only once there is a proposed selection to review.
            let (new, passed) = resolve_registry(
                control,
                catalog,
                index,
                &old.root,
                &selection.root_requirement,
                Some((&old, Release::Named(packages))),
                pins,
                online,
            )?;
            (starting_graph()?, new, passed)
        }
        Available::Exact(proposed) => {
            let before = starting_graph()?;
            for package in packages {
                if !proposed.contains_key(package) {
                    return Err(format!(
                        "no proposed pin for `{package}` in {}",
                        catalog.display()
                    ));
                }
            }
            let lock = SourceLock::resolve(&old.root, |name| {
                // Pin every unrelated existing dependency to its reviewed version. Only consult the
                // proposal catalog for the named targets and dependencies newly introduced by them.
                let pin = if packages.contains(name) {
                    &proposed[name]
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
            if let Some(name) = packages.iter().find(|n| !lock.packages.contains_key(*n)) {
                return Err(dropped_target(name, &old.root));
            }
            (before, lock, Vec::new())
        }
    };
    let after = new.graph(&location, control)?;
    let review = proposal(
        packages,
        &old,
        &new,
        &every_node(&before),
        &every_node(&after),
        &passed,
    )?;
    conclude(ctx, &old, &new, review, source, &available, &passed, apply)
}

/// Bind continuity coverage, operator pins and both selections' findings into the
/// proposal digest, and install the proposed lock when `apply` names that digest.
#[allow(clippy::too_many_arguments)]
fn conclude(
    ctx: &Ctx,
    old: &SourceLock,
    new: &SourceLock,
    mut review: Value,
    source: SourceFile<'_>,
    available: &Available<'_>,
    passed: &[Bypass],
    apply: Option<&str>,
) -> Result<(), String> {
    if let Some(coverage) = source.coverage(old) {
        review["registry_coverage"] = json!(coverage);
    }
    // Review both selections against the supplied snapshot. The starting lock contains
    // the previous snapshot's digest, but does not include a copy of its notices.
    let mut findings = BTreeMap::new();
    if let Available::Registry(index, pins) = available {
        if !pins.is_empty() {
            review["operator_pins"] = json!(pins);
        }
        for (side, lock) in [("old", old), ("proposed", new)] {
            let selection = lock.registry.as_ref().expect("registry resolution");
            findings.insert(side, index.findings(&selection.versions, &lock.packages));
        }
        review["registry_findings"] = json!(findings);
    }
    let canonical =
        to_canonical(&json!(["makoto.source-update.v2", review])).map_err(|e| e.to_string())?;
    let id = digest(DigestKind::Source, canonical.as_bytes()).to_string();
    if let Some(expected) = apply {
        if expected != id {
            return Err(format!("update proposal differs from reviewed digest {expected}; current proposal is {id}; run --preview again"));
        }
        install(&ctx.root, Some(old), new)?;
    }
    review["proposal_digest"] = json!(id);
    review["applied"] = json!(apply.is_some());
    if ctx.reporter.format() == Format::Human {
        report_update(ctx, &review, passed, findings, apply.is_some());
    } else {
        ctx.reporter.record("update", review);
    }
    Ok(())
}

fn render(error: crate::package::LoadError) -> String {
    error.diagnostics.render(&error.map)
}

/// A manifest named relative to the editable root, so that a proposal does not depend on
/// where the project lives.
fn manifest_path(base: &Path, node: &graph::Node) -> String {
    let from: Vec<_> = base.components().collect();
    let to: Vec<_> = node.directory.components().collect();
    let common = from.iter().zip(&to).take_while(|(a, b)| a == b).count();
    let mut path = std::path::PathBuf::new();
    for _ in common..from.len() {
        path.push("..");
    }
    path.extend(&to[common..]);
    path.push("Kamotsu.toml");
    path.display().to_string()
}

fn capability_names(node: &graph::Node) -> Value {
    json!(node
        .manifest
        .capabilities
        .iter()
        .map(|c| c.as_str())
        .collect::<Vec<_>>())
}

/// The source requests of the editable closure on disk that differ from the starting
/// lock, and the editable packages that joined or left the closure. Manifest policy such
/// as `strict_dependencies` and `visibility` is not a source request.
struct Declarations {
    requests: Vec<Value>,
    added: Vec<Value>,
    removed: Vec<String>,
}

impl Declarations {
    fn read(old: &SourceLock, editable: &Graph, base: &Path) -> Self {
        let none = BTreeMap::new();
        let mut requests = Vec::new();
        let mut added = Vec::new();
        for (name, node) in &editable.nodes {
            let manifest = manifest_path(base, node);
            let recorded = if old.editable.binary_search(name).is_ok() {
                &old.edges[name]
            } else {
                added.push(json!({"package":name, "manifest":manifest}));
                &none
            };
            let current = graph::source_requests(&node.manifest);
            for change in changes(recorded, &current) {
                let edge = node.edges.iter().find(|e| e.package == change.package);
                requests.push(json!({
                    "package":name, "manifest":manifest, "dependency":change.package,
                    "line":edge.map(|e| e.line), "column":edge.map(|e| e.column),
                    "old":change.old, "new":change.new,
                }));
            }
        }
        let removed = old
            .editable
            .iter()
            .filter(|name| !editable.nodes.contains_key(*name))
            .cloned()
            .collect();
        Self {
            requests,
            added,
            removed,
        }
    }

    fn is_empty(&self) -> bool {
        self.requests.is_empty() && self.added.is_empty() && self.removed.is_empty()
    }

    fn to_json(&self) -> Value {
        json!({"requests":self.requests, "added":self.added, "removed":self.removed})
    }
}

/// Each starting pin whose held version a registry request of an editable package no
/// longer admits, with every such request: its declaring package and manifest location,
/// and the request the lock recorded there before.
fn forced_releases(
    old: &SourceLock,
    editable: &Graph,
    base: &Path,
) -> Result<BTreeMap<String, Vec<Value>>, String> {
    let selection = old
        .registry
        .as_ref()
        .ok_or("source lock has no registry selection")?;
    let mut forced = BTreeMap::<String, Vec<Value>>::new();
    for (name, node) in &editable.nodes {
        let recorded = old
            .editable
            .binary_search(name)
            .is_ok()
            .then(|| &old.edges[name]);
        for edge in &node.edges {
            let graph::DependencyRequest::Registry(request) = &edge.requested else {
                continue;
            };
            let Some(held) = selection.versions.get(&edge.package) else {
                continue;
            };
            // Another registry or an editable target refuses the resolution instead.
            if request.registry != selection.name || editable.nodes.contains_key(&edge.package) {
                continue;
            }
            if ofuda::VersionRange::parse(&request.version)?.matches(held) {
                continue;
            }
            forced.entry(edge.package.clone()).or_default().push(json!({
                "package":name, "manifest":manifest_path(base, node),
                "line":edge.line, "column":edge.column,
                "old":recorded.and_then(|r| r.get(&edge.package)), "new":edge.requested,
            }));
        }
    }
    Ok(forced)
}

/// The pinned packages of the starting lock, read from its authenticated objects and
/// checked against its versions and recorded requests. No editable directory is opened,
/// so a moved or deleted one does not prevent the update that records its new place.
fn starting_pins(
    old: &SourceLock,
    control: &Path,
    file: &Path,
    online: bool,
    apply: Option<&str>,
) -> Result<BTreeMap<String, graph::Node>, String> {
    let location = store(control);
    let selection = old
        .registry
        .as_ref()
        .ok_or("source lock has no registry selection")?;
    let mut nodes = BTreeMap::new();
    for (name, pin) in &old.packages {
        if let Some(reviewed) = apply {
            reviewed_object(control, name, pin, reviewed)?;
        } else if !location
            .join(&pin.sha256)
            .try_exists()
            .map_err(|e| e.to_string())?
        {
            // A control directory may have the reviewed lock before it has the objects.
            super::ensure_store(control)?;
            acquire(false, control, Some(file), name, pin, online)?;
        }
        let node = objects::load(&location, name, pin)?.node(name)?;
        let expected = &selection.versions[name];
        if &node.manifest.version != expected {
            return Err(format!(
                "registry selected {name} {expected} but its pinned Kamotsu.toml declares {}",
                node.manifest.version
            ));
        }
        if graph::source_requests(&node.manifest) != old.edges[name] {
            return Err(format!(
                "{LOCK_FILE} edges for `{name}` differ from its pinned Kamotsu.toml"
            ));
        }
        nodes.insert(name.clone(), node);
    }
    Ok(nodes)
}

/// Names that were editable and are registry-selected now, and the reverse.
fn transitions(old: &SourceLock, new: &SourceLock) -> Vec<Value> {
    let mut moved = BTreeMap::new();
    for name in old
        .editable
        .iter()
        .filter(|n| new.packages.contains_key(*n))
    {
        moved.insert(name, ("editable", "registry"));
    }
    for name in old
        .packages
        .keys()
        .filter(|n| new.editable.binary_search(n).is_ok())
    {
        moved.insert(name, ("registry", "editable"));
    }
    moved
        .into_iter()
        .map(|(name, (from, to))| json!({"package":name, "old":from, "new":to}))
        .collect()
}

/// An editable root's update reconciles its format 3 lock with the manifests on disk.
/// The releasable set is the named packages and every starting pin that an editable
/// request no longer admits, fixed before any resolution. Every other reached pin is
/// held, and the update stays in the starting lock's registry.
fn update_editable(
    ctx: &Ctx,
    old: &SourceLock,
    packages: &BTreeSet<String>,
    source: SourceFile<'_>,
    apply: Option<&str>,
    online: bool,
) -> Result<(), String> {
    let control = &ctx.root;
    let SourceFile::Index { path: file, .. } = source else {
        return Err(format!(
            "{LOCK_FILE} format 3 is a registry selection; update the editable root with --index FILE"
        ));
    };
    for package in packages {
        if old.editable.binary_search(package).is_ok() {
            return Err(format!(
                "package `{package}` is editable in {LOCK_FILE}: its sources are read in place and it has no pin to update"
            ));
        }
        if !old.packages.contains_key(package) {
            return Err(format!(
                "package `{package}` is outside the source closure of `{}`",
                old.root
            ));
        }
    }
    let editable = graph::editable_for_fetch(control, None).map_err(render)?;
    let base = editable.nodes[&editable.root].directory.clone();
    if editable.root != old.root {
        return Err(format!(
            "{} declares package `{}` but {LOCK_FILE} selects root `{}`; another root needs a fresh selection: remove {LOCK_FILE} and run `kamotsu fetch --index FILE --expect-index DIGEST`",
            base.join("Kamotsu.toml").display(), editable.root, old.root
        ));
    }
    for package in packages {
        if let Some(node) = editable.nodes.get(package) {
            return Err(format!(
                "update target `{package}` is editable at {}; update without naming `{package}`, and the proposal reports its transition",
                node.directory.join("Kamotsu.toml").display()
            ));
        }
    }
    let declarations = Declarations::read(old, &editable, &base);
    if packages.is_empty() && declarations.is_empty() {
        return Err(format!(
            "the source requests of the editable closure match {LOCK_FILE}, so there is nothing to reconcile\n  name the packages to move: `kamotsu update NAME... --index FILE --preview`"
        ));
    }
    let available = source.read_snapshot(ctx, Some(old))?;
    let Available::Registry(index, pins) = &available else {
        unreachable!("an index supplies a registry snapshot")
    };
    let forced = forced_releases(old, &editable, &base)?;
    let releasable: BTreeSet<String> = packages.iter().chain(forced.keys()).cloned().collect();
    let update = Reconcile {
        old,
        release: Release::Named(&releasable),
        apply,
    };
    let (new, passed) =
        resolve_editable(control, file, index, &editable, pins, Some(update), online)?;
    let starting = starting_pins(old, control, file, online, apply)?;
    let after = graph::complete_mixed(&new, &store(control), editable).map_err(render)?;
    let before: Reviewed = starting
        .iter()
        .map(|(n, node)| (n.as_str(), node))
        .collect();
    let pinned: Reviewed = after
        .nodes
        .iter()
        .filter(|(name, _)| new.packages.contains_key(*name))
        .map(|(name, node)| (name.as_str(), node))
        .collect();
    let mut review = proposal(packages, old, &new, &before, &pinned, &passed)?;
    let names: BTreeSet<String> = forced.keys().cloned().collect();
    let moved = outcomes(&names, old, &new, &before, &pinned, &passed);
    review["forced"] = json!(moved
        .into_iter()
        .zip(forced.into_values())
        .map(|(mut outcome, causes)| {
            outcome["causes"] = json!(causes);
            outcome
        })
        .collect::<Vec<_>>());
    review["declarations"] = declarations.to_json();
    review["transitions"] = json!(transitions(old, &new));
    review["editable"] = json!(new
        .editable
        .iter()
        .map(|name| {
            let node = &after.nodes[name];
            json!({
                "package":name, "manifest":manifest_path(&base, node),
                "capabilities":capability_names(node), "policy":node.policy.digest(),
            })
        })
        .collect::<Vec<_>>());
    conclude(ctx, old, &new, review, source, &available, &passed, apply)
}

fn report_update(
    ctx: &Ctx,
    review: &Value,
    passed: &[Bypass],
    findings: BTreeMap<&str, Vec<Finding>>,
    applied: bool,
) {
    let text = |line: String| ctx.reporter.text(line);
    let str = |value: &Value| value.as_str().unwrap_or_default().to_owned();
    let names: Vec<_> = review["packages"]
        .as_array()
        .into_iter()
        .flatten()
        .map(str)
        .collect();
    let operation = if applied { "Applied" } else { "Preview" };
    if names.is_empty() {
        text(format!("{operation} update for {}\n", str(&review["root"])));
    } else {
        text(format!(
            "{operation} update of {} for {}\n",
            names.join(", "),
            str(&review["root"])
        ));
    }
    text(format!(
        "Starting lock {}\nProposed lock {}\n",
        str(&review["starting_lock"]),
        str(&review["proposed_lock"])
    ));
    if review["proposed_index"].is_string() {
        text(format!(
            "Starting index {}\nProposed index {}\n",
            str(&review["starting_index"]),
            str(&review["proposed_index"])
        ));
    }
    if review["unchanged"] == true {
        let verdict = if applied {
            "Nothing changed"
        } else {
            "Nothing would change"
        };
        text(format!(
            "{verdict}: the proposed lock equals the starting lock.\n"
        ));
    }
    let declarations = &review["declarations"];
    for change in declarations["requests"].as_array().into_iter().flatten() {
        text(format!(
            "Declaration {} {}{} [dependencies.{}]  {} → {}\n",
            str(&change["package"]),
            str(&change["manifest"]),
            location(change),
            str(&change["dependency"]),
            request_text(&change["old"]),
            request_text(&change["new"])
        ));
    }
    for added in declarations["added"].as_array().into_iter().flatten() {
        text(format!(
            "Editable package added {} {}\n",
            str(&added["package"]),
            str(&added["manifest"])
        ));
    }
    for removed in declarations["removed"].as_array().into_iter().flatten() {
        text(format!("Editable package removed {}\n", str(removed)));
    }
    let forced = review["forced"].as_array().into_iter().flatten();
    let targets = review["targets"].as_array().into_iter().flatten();
    for (title, target) in forced
        .map(|t| ("Forced", t))
        .chain(targets.map(|t| ("Target", t)))
    {
        let name = str(&target["package"]);
        let (old, new) = (
            str(&target["old"]["version"]),
            str(&target["new"]["version"]),
        );
        if target["outcome"] == "moved" && old == new {
            text(format!("{title} {name}  moved to another pin of {new}\n"));
        } else if target["outcome"] == "moved" {
            text(format!("{title} {name}  moved {old} → {new}\n"));
        } else {
            text(format!(
                "{title} {name}  kept {old}: {}\n",
                str(&target["reason"])
            ));
        }
        for cause in target["causes"].as_array().into_iter().flatten() {
            text(format!(
                "  by {} {}{} [dependencies.{name}]  {} → {}\n",
                str(&cause["package"]),
                str(&cause["manifest"]),
                location(cause),
                request_text(&cause["old"]),
                request_text(&cause["new"])
            ));
        }
        for release in target["not_taken"].as_array().into_iter().flatten() {
            text(format!(
                "  {name}@{} not taken ({}): {}\n",
                str(&release["version"]),
                str(&release["kind"]),
                str(&release["reason"])
            ));
            for held in release["held"].as_array().into_iter().flatten() {
                text(format!(
                    "    held {}@{} would have to move\n",
                    str(&held["package"]),
                    str(&held["version"])
                ));
            }
        }
    }
    let bypassed: Vec<_> = passed
        .iter()
        .filter(|b| b.kind == Skip::Bypassed)
        .cloned()
        .collect();
    report_bypasses(ctx, &bypassed);
    for excluded in passed.iter().filter(|b| b.kind == Skip::Excluded) {
        text(format!("excluded {excluded}\n"));
    }
    for (side, notices) in findings {
        for notice in notices {
            text(format!("{side} selection: {notice}\n"));
        }
    }
    for (field, title) in [("introduced", "Introduced"), ("dropped", "Dropped")] {
        for name in review[field].as_array().into_iter().flatten() {
            text(format!("{title} {}\n", str(name)));
        }
    }
    for change in review["transitions"].as_array().into_iter().flatten() {
        text(format!(
            "Transition {}  {} → {}\n",
            str(&change["package"]),
            str(&change["old"]),
            str(&change["new"])
        ));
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
                format!("{} → {}", str(&change["from"]), str(&change["to"]))
            } else {
                str(&change["package"])
            };
            let label = if change["downgrade"] == true {
                " (downgrade)"
            } else {
                ""
            };
            text(format!(
                "{title} {subject}  {} → {}{label}\n",
                change["old"], change["new"]
            ));
        }
    }
    for package in review["editable"].as_array().into_iter().flatten() {
        text(format!(
            "Editable {} {}  capabilities {}  policy {}\n",
            str(&package["package"]),
            str(&package["manifest"]),
            package["capabilities"],
            str(&package["policy"])
        ));
    }
    text(format!(
        "Proof impact pending goal regeneration.\nProposal {}\n",
        str(&review["proposal_digest"])
    ));
}

/// `:LINE:COLUMN` of a declaration that is still in its manifest.
fn location(declaration: &Value) -> String {
    match (declaration["line"].as_u64(), declaration["column"].as_u64()) {
        (Some(line), Some(column)) => format!(":{line}:{column}"),
        _ => String::new(),
    }
}

/// A recorded source request as its manifest spells it.
fn request_text(request: &Value) -> String {
    match request {
        Value::String(path) => format!("path {path:?}"),
        Value::Object(fields) => format!(
            "version {} from registry {}",
            fields["version"], fields["registry"]
        ),
        _ => "absent".into(),
    }
}
