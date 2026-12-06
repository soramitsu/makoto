//! An immutable, order-independent registry snapshot. Index entries locate packages;
//! dependency constraints come exclusively from their verified source manifests.
use super::objects::{regular, Pin};
use crate::package::graph::{DependencyRequest, Graph, RegistryRequest};
use makoto_base::{digest, to_canonical, Digest, DigestKind, SourceMap};
use ofuda::{names, Manifest, VersionRange};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::path::Path;

type Result<T> = std::result::Result<T, String>;
type Solution = BTreeMap<String, (String, Pin)>;

#[derive(Debug, PartialEq, Eq)]
pub(super) struct Resolution {
    pub selected: Solution,
    pub bypassed: Vec<Bypass>,
}

/// Why the selection passed over a release. Only `Bypassed` is the R8 case of an
/// authenticated release that cannot be used.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Skip {
    /// Another toolchain, a module already owned, a binary where a library is needed,
    /// or a declaration that names another registry.
    Bypassed,
    /// A range that the root, a selected manifest or an operator pin declares.
    Excluded,
    /// A newer release of an update target that the supplied index yanks.
    Yanked,
}

impl Skip {
    pub fn label(self) -> &'static str {
        match self {
            Self::Bypassed => "bypassed",
            Self::Excluded => "excluded",
            Self::Yanked => "yanked",
        }
    }
}

/// A release the selection passed over. The fetch record serializes the name, version
/// and reason of every kind; an update proposal reports each kind separately.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub(super) struct Bypass {
    pub name: String,
    pub version: String,
    pub reason: String,
    #[serde(skip)]
    pub kind: Skip,
    /// Packages the starting lock holds that would have to move to admit this release.
    #[serde(skip)]
    pub held: BTreeSet<Held>,
}

impl Bypass {
    fn rejected(name: &str, version: &str, reason: String) -> Self {
        Self {
            name: name.to_owned(),
            version: version.to_owned(),
            reason,
            kind: Skip::Bypassed,
            held: BTreeSet::new(),
        }
    }

    /// The line a refusal gives this release.
    fn refusal(&self) -> String {
        match self.kind {
            Skip::Bypassed => format!("rejected {self}"),
            kind => format!("{} {self}", kind.label()),
        }
    }
}

impl std::fmt::Display for Bypass {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}@{}: {}", self.name, self.version, self.reason)
    }
}

/// A release that the starting lock holds and that an update target's release needs to move.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub(super) struct Held {
    pub package: String,
    pub version: String,
    /// The declarations that the held release does not satisfy, or that exclude the
    /// target's release, each with its route from the root.
    pub declarations: Vec<String>,
}

fn with_bypasses(mut reason: String, bypassed: &BTreeSet<Bypass>) -> String {
    for candidate in bypassed {
        reason.push_str(&format!("\n  {} {candidate}", candidate.kind.label()));
    }
    reason
}

pub(super) struct CandidateManifest {
    pub manifest: Manifest,
    pub binary_modules: BTreeSet<String>,
    /// Line and column of each dependency declaration, where the manifest text is known.
    pub locations: BTreeMap<String, (u32, u32)>,
}

/// Locate each dependency declaration of a manifest parsed from `text`.
pub(super) fn declaration_lines(text: &str, manifest: &Manifest) -> BTreeMap<String, (u32, u32)> {
    let mut map = SourceMap::new();
    let file = map.add("Kamotsu.toml", text);
    let source = map.file(file).expect("registered manifest");
    manifest
        .dependency_spans
        .iter()
        .map(|(name, span)| {
            let at = source.line_col(span.lo);
            (name.clone(), (at.line, at.col))
        })
        .collect()
}

pub(super) enum RootRequest<'a> {
    Range(&'a str),
    /// The editable closure of a first fetch, which needs at least one registry request.
    Editable(&'a Graph),
    /// The editable closure of an update of its format 3 lock. Removing the last registry
    /// request leaves an empty selection.
    EditableUpdate(&'a Graph),
}

impl<'a> From<&'a str> for RootRequest<'a> {
    fn from(range: &'a str) -> Self {
        Self::Range(range)
    }
}

/// What a resolution may move away from the starting lock.
#[derive(Clone, Copy)]
pub(super) enum Release<'a> {
    /// An update releases exactly these lock entries and holds every other reachable one.
    Named(&'a BTreeSet<String>),
    /// A case of `kamotsu test --bounds` (D-123): only the starting root of a pinned lock
    /// and the starting binding of a package that a path declaration of a selected package
    /// reaches, and neither a root range nor a pin does, are held. Every other package is
    /// chosen afresh, newest non-yanked release first, within the case's pins; its exact
    /// starting release stays a candidate even when yanked, and a completed selection may
    /// keep a yanked release only where it holds it. An unreached pin imposes nothing.
    Bounds,
}

const NOTHING: &BTreeSet<String> = &BTreeSet::new();

mod continuity;
pub(crate) use continuity::Finding;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Document {
    format: u32,
    registry: String,
    #[serde(default)]
    packages: Vec<Entry>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Entry {
    name: String,
    version: String,
    url: String,
    revision: String,
    sha256: String,
    #[serde(default)]
    yanked: bool,
    advisory: Option<String>,
}

#[derive(Clone, PartialEq, Eq, Serialize)]
struct Candidate {
    version: String,
    pin: Pin,
    yanked: bool,
    // Preserve the digest of snapshots published before advisory records existed.
    #[serde(skip_serializing_if = "Option::is_none")]
    advisory: Option<String>,
}

pub(crate) struct Index {
    pub registry: String,
    pub digest: Digest,
    packages: BTreeMap<String, Vec<Candidate>>,
}

impl Index {
    pub fn read(path: &Path) -> Result<Self> {
        let bytes = regular(path)?.0;
        let text = std::str::from_utf8(&bytes).map_err(|e| format!("{}: {e}", path.display()))?;
        Self::parse(text).map_err(|e| format!("{}: {e}", path.display()))
    }

    fn parse(text: &str) -> Result<Self> {
        let doc: Document =
            toml::from_str(text).map_err(|e| format!("invalid registry index: {e}"))?;
        if doc.format != 1 {
            return Err(format!("unsupported registry index format {}", doc.format));
        }
        if !names::is_package_name(&doc.registry) {
            return Err("an index requires a valid registry name".into());
        }
        let mut packages = BTreeMap::<String, Vec<Candidate>>::new();
        for e in doc.packages {
            let pin = Pin {
                url: e.url,
                revision: e.revision,
                sha256: e.sha256,
            };
            pin.validate(&e.name)?;
            if !names::is_version(&e.version) {
                return Err(format!("invalid package version {}@{}", e.name, e.version));
            }
            if e.advisory
                .as_ref()
                .is_some_and(|text| text.trim().is_empty())
            {
                return Err(format!("empty advisory for {}@{}", e.name, e.version));
            }
            packages.entry(e.name).or_default().push(Candidate {
                version: e.version,
                pin,
                yanked: e.yanked,
                advisory: e.advisory,
            });
        }
        for (name, entries) in &mut packages {
            sort_versions(entries);
            if entries.iter().any(|c| c.pin.url != entries[0].pin.url) {
                let mut origins: Vec<_> = entries
                    .iter()
                    .map(|c| format!("{name}@{} uses {}", c.version, c.pin.url))
                    .collect();
                origins.sort_unstable();
                return Err(format!(
                    "registry package {name} has multiple Git origins: {}",
                    origins.join(", ")
                ));
            }
            if let Some(pair) = entries.windows(2).find(|p| p[0].version == p[1].version) {
                return Err(format!(
                    "duplicate registry entry {name}@{}",
                    pair[0].version
                ));
            }
        }
        let canonical = to_canonical(&serde_json::json!([
            "makoto.registry-index.v1",
            doc.registry,
            packages
        ]))
        .map_err(|e| e.to_string())?;
        Ok(Self {
            digest: digest(DigestKind::Source, canonical.as_bytes()),
            registry: doc.registry,
            packages,
        })
    }

    /// An update releases exactly the lock entries in `update` and holds every other
    /// reachable one fixed, including yanks. Each released package must remain in the
    /// selection. The commands call [`Index::solve`]; the unit tests use this form.
    #[cfg(test)]
    pub fn resolve<'a>(
        &self,
        root: &str,
        request: impl Into<RootRequest<'a>>,
        locked: &Solution,
        update: &BTreeSet<String>,
        pins: &BTreeMap<String, String>,
        read: impl FnMut(&str, &Pin) -> Result<CandidateManifest>,
    ) -> Result<Resolution> {
        self.solve(root, request, locked, Release::Named(update), pins, read)
    }

    /// The release of a selected version in this index: `Some(yanked)`, or `None` when the
    /// index has no such release.
    pub(crate) fn listed(&self, name: &str, version: &str) -> Option<bool> {
        self.packages
            .get(name)?
            .iter()
            .find(|c| c.version == version)
            .map(|c| c.yanked)
    }

    /// [`Index::resolve`] with an explicit rule for what moves away from `locked`.
    pub(super) fn solve<'a>(
        &self,
        root: &str,
        request: impl Into<RootRequest<'a>>,
        locked: &Solution,
        release: Release<'_>,
        pins: &BTreeMap<String, String>,
        read: impl FnMut(&str, &Pin) -> Result<CandidateManifest>,
    ) -> Result<Resolution> {
        let (update, bounds) = match release {
            Release::Named(update) => (update, false),
            Release::Bounds => (NOTHING, true),
        };
        if !names::is_package_name(root) {
            return Err(format!("invalid registry root {root:?}"));
        }
        let mut state = match request.into() {
            RootRequest::Editable(graph) => State::from_editable(graph, &self.registry, false)?,
            RootRequest::EditableUpdate(graph) => {
                State::from_editable(graph, &self.registry, true)?
            }
            RootRequest::Range(range) => {
                let mut state = State::default();
                state.requirements.insert(
                    root.to_owned(),
                    vec![Requirement {
                        from: None,
                        request: Request::range(range)?,
                    }],
                );
                state.depth.insert(root.to_owned(), 0);
                state
            }
        };
        // An operator pin constrains an edge if reached. Only declarations and the
        // root request put a name in depth (the reachable set).
        for (name, version) in pins {
            state
                .requirements
                .entry(name.clone())
                .or_default()
                .push(Requirement {
                    from: None,
                    request: Request::Pin(version.clone()),
                });
        }
        let mut solver = Solver {
            index: self,
            root,
            locked,
            update,
            bounds,
            read,
            manifests: BTreeMap::new(),
            bypassed: BTreeSet::new(),
        };
        let state = solver.search(state).map_err(|err| match err {
            Failure::Conflict(conflict) | Failure::Registry(_, conflict) => {
                conflict.refusal(&solver.bypassed)
            }
            Failure::Invalid(reason) => with_bypasses(reason, &solver.bypassed),
        })?;
        let selected: Solution = state
            .selected
            .iter()
            .map(|(name, c)| (name.clone(), (c.version.clone(), c.pin.clone())))
            .collect();
        // A candidate can fail in one branch and succeed in another. Only name
        // candidates that this selection actually passed over.
        solver.bypassed.retain(|b| {
            selected
                .get(&b.name)
                .is_none_or(|(version, _)| version != &b.version)
        });
        for (name, version) in pins.iter().filter(|_| !bounds) {
            if !selected.contains_key(name) {
                return Err(with_bypasses(
                    format!(
                    "operator --pin {name}={version} names a package outside the selected graph"
                ),
                    &solver.bypassed,
                ));
            }
        }
        for name in update {
            if !selected.contains_key(name) {
                return Err(with_bypasses(
                    format!("update target {name} is not reached by the proposed selection: no selected manifest declares it\n  update without naming {name}; the proposal then lists it as dropped"),
                    &solver.bypassed,
                ));
            }
        }
        solver.not_taken(&state);
        let bypassed = solver.bypassed.into_iter().collect();
        Ok(Resolution { selected, bypassed })
    }
}

fn sort_versions(candidates: &mut [Candidate]) {
    candidates.sort_by_cached_key(|c| {
        std::cmp::Reverse(names::version_components(&c.version).expect("validated version"))
    });
}

#[derive(Clone)]
struct Requirement {
    from: Option<String>,
    request: Request,
}

#[derive(Clone)]
enum Request {
    Range(String, VersionRange),
    Path(String),
    Pin(String),
    /// A range from a registry other than the supplied index's. No release can meet it.
    Foreign {
        registry: String,
        version: String,
    },
}

impl Request {
    fn range(text: &str) -> Result<Self> {
        Ok(Self::Range(text.to_owned(), VersionRange::parse(text)?))
    }

    fn admits(&self, version: &str) -> bool {
        match self {
            Self::Range(_, range) => range.matches(version),
            Self::Path(_) => true,
            Self::Pin(exact) => version == exact,
            Self::Foreign { .. } => false,
        }
    }
}

#[derive(Clone, Default)]
struct State {
    selected: BTreeMap<String, Candidate>,
    module_owners: BTreeMap<String, String>,
    editable: BTreeMap<String, String>,
    requirements: BTreeMap<String, Vec<Requirement>>,
    depth: BTreeMap<String, usize>,
    /// Line and column of each (declaring package, dependency) declaration, where known.
    locations: BTreeMap<(String, String), (u32, u32)>,
}

impl State {
    /// Fix the editable owners and declarations before any candidate acquisition. An
    /// update stays in its lock's registry, so a request for another one needs a fresh
    /// selection.
    fn from_editable(graph: &Graph, registry: &str, update: bool) -> Result<Self> {
        let mut state = State::default();
        let mut depths = BTreeMap::from([(graph.root.clone(), 0)]);
        struct Claim<'a> {
            parent: &'a str,
            request: &'a RegistryRequest,
            declaration: String,
            depth: usize,
        }
        let mut requests = BTreeMap::<String, Vec<Claim>>::new();
        state.requirements.entry(graph.root.clone()).or_default();
        state.editable.insert(
            graph.root.clone(),
            format!(
                "{}: {} [package].name",
                graph.root,
                graph.nodes[&graph.root]
                    .directory
                    .join("Kamotsu.toml")
                    .display()
            ),
        );
        // Reverse dependency order visits all editable parents before their children.
        for name in graph.topological_order().iter().rev() {
            let node = &graph.nodes[name];
            for module in node.owned_modules() {
                state.module_owners.insert(module, name.clone());
            }
            let depth = depths[name] + 1;
            let route = state.path(&state.ancestors(name), &graph.root);
            for edge in &node.edges {
                let target = &edge.package;
                let field = format!(
                    "{route} -> {target}: {}:{}:{} [dependencies.{target}]",
                    node.directory.join("Kamotsu.toml").display(),
                    edge.line,
                    edge.column
                );
                match &edge.requested {
                    DependencyRequest::Path(path) => {
                        state
                            .editable
                            .entry(target.clone())
                            .or_insert_with(|| format!("{field} path {path:?}"));
                        depths
                            .entry(target.clone())
                            .and_modify(|d| *d = (*d).min(depth))
                            .or_insert(depth);
                        state
                            .requirements
                            .entry(target.clone())
                            .or_default()
                            .push(Requirement {
                                from: Some(name.clone()),
                                request: Request::Path(path.clone()),
                            });
                    }
                    DependencyRequest::Registry(req) => {
                        let declaration = format!(
                            "{field} registry {:?}, version {:?}",
                            req.registry, req.version
                        );
                        requests.entry(target.clone()).or_default().push(Claim {
                            parent: name,
                            request: req,
                            declaration,
                            depth,
                        });
                    }
                }
            }
        }
        if requests.is_empty() && !update {
            return Err(format!(
                "editable root `{}` has only path declarations and needs no source lock",
                graph.root
            ));
        }
        let mut errors = Vec::new();
        let mut foreign = false;
        for (target, claims) in requests {
            let declarations = || {
                claims
                    .iter()
                    .map(|claim| claim.declaration.as_str())
                    .collect::<Vec<_>>()
                    .join("\n")
            };
            if claims
                .iter()
                .any(|claim| claim.request.registry != registry)
            {
                foreign = true;
                errors.push(format!("registry requests for `{target}` must name the supplied index `{registry}`\n{}", declarations()));
            }
            if let Some(local) = state.editable.get(&target) {
                errors.push(format!(
                    "package `{target}` is both editable and registry-selected\n{local}\n{}",
                    declarations()
                ));
            }
            for claim in claims {
                state
                    .depth
                    .entry(target.clone())
                    .and_modify(|d| *d = (*d).min(claim.depth))
                    .or_insert(claim.depth);
                state
                    .requirements
                    .entry(target.clone())
                    .or_default()
                    .push(Requirement {
                        from: Some(claim.parent.to_owned()),
                        request: Request::range(&claim.request.version)?,
                    });
            }
        }
        if foreign && update {
            errors.push(format!(
                "  an update stays in the lock's registry; changing registry needs a fresh selection: remove {} and run `kamotsu fetch --index FILE --expect-index DIGEST`",
                super::LOCK_FILE
            ));
        }
        if !errors.is_empty() {
            return Err(errors.join("\n"));
        }
        Ok(state)
    }

    /// Each ancestor maps to its next hop toward `name`. One breadth-first walk gives a
    /// short path for diagnostics and detects cycles even across a shared dependency.
    fn ancestors(&self, name: &str) -> BTreeMap<String, String> {
        let mut toward = BTreeMap::from([(name.to_owned(), String::new())]);
        let mut todo = VecDeque::from([name.to_owned()]);
        while let Some(child) = todo.pop_front() {
            for parent in self.requirements[&child]
                .iter()
                .filter_map(|r| r.from.as_ref())
            {
                if !toward.contains_key(parent) {
                    toward.insert(parent.clone(), child.clone());
                    todo.push_back(parent.clone());
                }
            }
        }
        toward
    }

    fn path(&self, toward: &BTreeMap<String, String>, start: &str) -> String {
        let mut path = Vec::new();
        let mut at = start;
        while !at.is_empty() {
            path.push(match self.selected.get(at) {
                Some(candidate) => format!("{at}@{}", candidate.version),
                None => at.to_owned(),
            });
            at = &toward[at];
        }
        path.join(" -> ")
    }

    fn matches(&self, name: &str, version: &str) -> bool {
        self.requirements[name]
            .iter()
            .all(|r| r.request.admits(version))
    }

    fn foreign(&self, name: &str) -> bool {
        self.requirements[name]
            .iter()
            .any(|r| matches!(r.request, Request::Foreign { .. }))
    }

    /// One request for `name` with its route from the root. With the index's registry,
    /// also give the declaration's line and column and the registry of every range.
    fn describe(
        &self,
        root: &str,
        name: &str,
        req: &Requirement,
        registry: Option<&str>,
    ) -> Option<String> {
        let from = |text: &str| match registry {
            Some(index) => format!("{text} from registry {index:?}"),
            None => text.to_owned(),
        };
        let Some(parent) = &req.from else {
            return match &req.request {
                Request::Range(text, _) => Some(from(&format!("requested root {name} {text}"))),
                Request::Pin(version) => Some(format!("operator --pin {name}={version}")),
                Request::Path(_) | Request::Foreign { .. } => None,
            };
        };
        let path = self.path(&self.ancestors(parent), root);
        let declaration = match &req.request {
            Request::Path(dir) => format!("path {dir:?}"),
            Request::Range(text, _) => from(&format!("version {text:?}")),
            Request::Foreign { registry, version } => {
                format!("version {version:?} from registry {registry:?}")
            }
            Request::Pin(_) => unreachable!("operator pins have no declaring manifest"),
        };
        let at = match self.locations.get(&(parent.clone(), name.to_owned())) {
            Some((line, column)) if registry.is_some() => format!(":{line}:{column}"),
            _ => String::new(),
        };
        Some(format!(
            "{path}: {parent}/Kamotsu.toml{at} [dependencies.{name}] requires {declaration}"
        ))
    }

    /// The requests for `name` that `version` does not satisfy.
    fn excluding(&self, root: &str, name: &str, version: &str) -> Vec<String> {
        let mut lines: Vec<_> = self.requirements[name]
            .iter()
            .filter(|r| !r.request.admits(version))
            .filter_map(|r| self.describe(root, name, r, None))
            .collect();
        lines.sort();
        lines
    }

    fn explain(&self, root: &str, name: &str, candidates: &[Candidate], problem: &str) -> String {
        let mut reasons: Vec<_> = self.requirements[name]
            .iter()
            .filter_map(|req| self.describe(root, name, req, None))
            .map(|line| format!("  {line}"))
            .collect();
        reasons.sort();
        let versions: Vec<_> = candidates.iter().map(|c| c.version.as_str()).collect();
        format!(
            "{problem}; eligible versions: [{}]\n{}",
            versions.join(", "),
            reasons.join("\n")
        )
    }

    /// Merge a selected manifest's declarations. A range for another registry is kept as
    /// a request that nothing can satisfy, so the report can name every request for it.
    fn expand(&mut self, name: &str, source: &CandidateManifest, registry: &str) -> Result<()> {
        let manifest = &source.manifest;
        let ancestors = self.ancestors(name);
        let depth = self.depth[name] + 1;
        let mut add = |to: &String, request: Request| {
            if ancestors.contains_key(to) {
                return Err(format!(
                    "registry dependency cycle: {} -> {to}",
                    self.path(&ancestors, to)
                ));
            }
            self.requirements
                .entry(to.clone())
                .or_default()
                .push(Requirement {
                    from: Some(name.to_owned()),
                    request,
                });
            self.depth
                .entry(to.clone())
                .and_modify(|d| *d = (*d).min(depth))
                .or_insert(depth);
            if let Some(at) = source.locations.get(to) {
                self.locations.insert((name.to_owned(), to.clone()), *at);
            }
            Ok(())
        };
        for (dep, request) in &manifest.registry_dependencies {
            let request = if request.registry == registry {
                Request::range(&request.version)?
            } else {
                Request::Foreign {
                    registry: request.registry.clone(),
                    version: request.version.clone(),
                }
            };
            add(dep, request)?;
        }
        for (dep, dir) in &manifest.dependencies {
            crate::package::graph::catalog_path(Path::new(name), dep, dir).map_err(|e| {
                format!(
                    "{name}@{} Kamotsu.toml [dependencies.{dep}] path {dir:?}: {e}",
                    manifest.version
                )
            })?;
            add(dep, Request::Path(dir.clone()))?;
        }
        Ok(())
    }
}

#[derive(Clone, Default)]
struct Conflict {
    reasons: BTreeSet<Cause>,
    /// Releases the starting lock holds that this branch needed to move.
    held: BTreeSet<Held>,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Cause {
    /// An update target that could only stay at its locked release.
    Stuck(String),
    Rejected(Bypass),
    Requirements(String),
}

impl Cause {
    fn message(&self) -> String {
        match self {
            Self::Rejected(b) => b.refusal(),
            Self::Stuck(message) | Self::Requirements(message) => message.clone(),
        }
    }
}

impl Conflict {
    fn new(cause: Cause) -> Self {
        Self {
            reasons: BTreeSet::from([cause]),
            held: BTreeSet::new(),
        }
    }

    /// A stuck update target comes first. The other causes and every release passed
    /// over follow in sorted order.
    fn refusal(&self, bypassed: &BTreeSet<Bypass>) -> String {
        let (stuck, rest): (Vec<_>, Vec<_>) = self
            .reasons
            .iter()
            .partition(|cause| matches!(cause, Cause::Stuck(_)));
        let messages: BTreeSet<_> = rest
            .into_iter()
            .map(Cause::message)
            .chain(bypassed.iter().map(Bypass::refusal))
            .collect();
        stuck
            .into_iter()
            .map(Cause::message)
            .chain(messages)
            .collect::<Vec<_>>()
            .join("\n")
    }

    fn bypass_reason(&self, name: &str, version: &str) -> String {
        self.reasons
            .iter()
            .map(|cause| match cause {
                Cause::Rejected(b) if b.name == name && b.version == version => b.reason.clone(),
                cause => cause
                    .message()
                    .lines()
                    .map(str::trim)
                    .collect::<Vec<_>>()
                    .join(" "),
            })
            .collect::<Vec<_>>()
            .join(" / ")
    }
}

enum Failure {
    /// A different version of a package on this branch can change its requirements.
    Conflict(Conflict),
    /// Unreviewed path binding, unavailable source, failed authentication, or a request
    /// for another registry from the root or a held release.
    /// None can be resolved by choosing a different version on another branch.
    Invalid(String),
    /// Selected candidates ask for a package from another registry. Abandon the branch
    /// back to the choice of one of them, which is bypassed there with this report.
    Registry(BTreeSet<(String, String)>, Conflict),
}

/// A refusal that is certain on this branch. The search still chooses the other bound
/// packages, one candidate each, only to collect their declarations for the report.
enum Pending {
    Binding(String),
    Registry {
        message: String,
        /// `None` when the root or a held release makes a request, which no bypass can remove.
        declarers: Option<BTreeSet<(String, String)>>,
    },
}

impl Pending {
    fn message(&self) -> &str {
        match self {
            Self::Binding(message) | Self::Registry { message, .. } => message,
        }
    }

    fn failure(&self) -> Failure {
        match self {
            Self::Binding(message) => Failure::Invalid(message.clone()),
            Self::Registry {
                message,
                declarers: None,
            } => Failure::Invalid(message.clone()),
            Self::Registry {
                message,
                declarers: Some(declarers),
            } => {
                let reasons = declarers
                    .iter()
                    .map(|(name, version)| {
                        Cause::Rejected(Bypass::rejected(name, version, message.clone()))
                    })
                    .collect();
                Failure::Registry(
                    declarers.clone(),
                    Conflict {
                        reasons,
                        held: BTreeSet::new(),
                    },
                )
            }
        }
    }
}

struct Solver<'a, F> {
    index: &'a Index,
    root: &'a str,
    locked: &'a Solution,
    update: &'a BTreeSet<String>,
    /// [`Release::Bounds`]: `update` is empty and the holding rule differs.
    bounds: bool,
    read: F,
    // Include origin, revision and tree digest. Equal bytes at a different revision
    // still require verifying that the claimed commit supplies them.
    manifests: BTreeMap<(String, String, String, String), CandidateManifest>,
    bypassed: BTreeSet<Bypass>,
}

impl<F: FnMut(&str, &Pin) -> Result<CandidateManifest>> Solver<'_, F> {
    fn manifest(&mut self, name: &str, pin: &Pin) -> Result<&CandidateManifest> {
        let key = (
            name.to_owned(),
            pin.url.clone(),
            pin.revision.clone(),
            pin.sha256.clone(),
        );
        match self.manifests.entry(key) {
            std::collections::btree_map::Entry::Occupied(e) => Ok(e.into_mut()),
            std::collections::btree_map::Entry::Vacant(e) => {
                let candidate = (self.read)(name, pin)?;
                let manifest = &candidate.manifest;
                if manifest.name != name || !names::is_version(&manifest.version) {
                    return Err(format!(
                        "registry pin for {name} contains unexpected package {}@{}",
                        manifest.name, manifest.version
                    ));
                }
                Ok(e.insert(candidate))
            }
        }
    }

    fn candidates(&self, state: &State, name: &str, unbound: bool) -> Result<Vec<Candidate>> {
        let mut candidates = self.index.packages.get(name).cloned().unwrap_or_default();
        let starting = self.locked.get(name).filter(|_| {
            !self.bounds || self.held(name) || self.path_held(state, name)
        });
        let Some((version, pin)) = starting else {
            // A bounds case keeps the exact starting release available even when yanked: a
            // path declaration found later can hold it. `search` refuses a completed
            // selection that keeps a yanked release without that hold.
            let start = self.locked.get(name).filter(|_| self.bounds);
            candidates.retain(|c| !c.yanked || start.is_some_and(|(v, p)| &c.version == v && &c.pin == p));
            return Ok(candidates);
        };
        if !candidates
            .iter()
            .any(|c| &c.version == version && &c.pin == pin)
        {
            return Err(format!(
                "registry index lacks the reviewed Git pin for {name}@{version}"
            ));
        }
        if self.update.contains(name) {
            candidates.retain(|c| !c.yanked || (!unbound && &c.version == version));
        } else {
            candidates.retain(|c| &c.version == version);
        }
        Ok(candidates)
    }

    /// A lock entry that this update does not release. In a bounds case, only the root of
    /// a pinned lock.
    fn held(&self, name: &str) -> bool {
        self.locked.contains_key(name)
            && if self.bounds {
                name == self.root
            } else {
                !self.update.contains(name)
            }
    }

    /// A bounds case holds the starting binding of a package that a path declaration
    /// reaches and neither a root range nor a pin does (a range from another package may
    /// coexist), even when the path edge appears after another candidate was chosen.
    fn path_held(&self, state: &State, name: &str) -> bool {
        self.bounds
            && name != self.root
            && self.locked.contains_key(name)
            && self.path_only(state, name)
    }

    fn conflict(&self, state: &State, name: &str, candidates: &[Candidate]) -> Conflict {
        // Report the need to expand an update only when the index actually offers
        // a different, eligible version for the accumulated requirements.
        let held = self.held(name)
            && !candidates.iter().any(|c| state.matches(name, &c.version))
            && self.index.packages.get(name).is_some_and(|entries| {
                entries
                    .iter()
                    .any(|c| !c.yanked && state.matches(name, &c.version))
            });
        let problem = match state.selected.get(name) {
            Some(selected) => format!(
                "selected {name}@{} conflicts with the accumulated requirements",
                selected.version
            ),
            None => format!("no compatible registry version of {name}"),
        };
        let mut message = state.explain(self.root, name, candidates, &problem);
        let mut conflict = Conflict::default();
        if self.path_held(state, name) {
            let version = &self.locked[name].0;
            message.push_str(&format!("\n  a path declaration reaches {name} and neither a root range nor a pin does, so this case holds its starting binding {version}; pass --pin {name}=VERSION to choose another release"));
        }
        if held {
            let version = &self.locked[name].0;
            message.push_str(&format!("\n  {name} is held at {version} by the starting lock; changing it requires naming {name} in the update"));
            conflict.held.insert(Held {
                package: name.to_owned(),
                version: version.clone(),
                declarations: state.excluding(self.root, name, version),
            });
        }
        conflict.reasons.insert(Cause::Requirements(message));
        conflict
    }

    /// A newer release of an update target that only declarations in held, non-root
    /// manifests exclude, where the index offers each declaring package in another
    /// release. Naming those packages could admit it. The root's own declarations are
    /// the command's starting point and never count as held.
    fn range_block(&self, state: &State, name: &str, version: &str) -> Option<BTreeSet<Held>> {
        let mut held = BTreeMap::<&str, Vec<String>>::new();
        for req in state.requirements[name]
            .iter()
            .filter(|r| !r.request.admits(version))
        {
            let from = req.from.as_deref()?;
            if from == self.root || !self.held(from) {
                return None;
            }
            let locked = &self.locked[from].0;
            let other =
                self.index.packages.get(from).is_some_and(|entries| {
                    entries.iter().any(|c| !c.yanked && &c.version != locked)
                });
            if !other {
                return None;
            }
            held.entry(from)
                .or_default()
                .extend(state.describe(self.root, name, req, None));
        }
        (!held.is_empty()).then(|| {
            held.into_iter()
                .map(|(package, declarations)| Held {
                    package: package.to_owned(),
                    version: self.locked[package].0.clone(),
                    declarations,
                })
                .collect()
        })
    }

    /// The refusal for an update target that could only stay at its locked release.
    fn stuck(&self, name: &str, version: &str, blocked: &[(String, BTreeSet<Held>)]) -> String {
        let mut lines = vec![format!(
            "update target {name} can only stay at {version} while the starting lock holds its other releases"
        )];
        let mut names = BTreeSet::new();
        for (release, held) in blocked {
            for h in held {
                lines.push(format!(
                    "  {name}@{release} is not taken: held {}@{} would have to move",
                    h.package, h.version
                ));
                lines.extend(h.declarations.iter().map(|d| format!("    {d}")));
                names.insert(h.package.as_str());
            }
        }
        lines.push(format!(
            "  name {} in the update as well",
            names.into_iter().collect::<Vec<_>>().join(", ")
        ));
        lines.join("\n")
    }

    /// Requests for another registry than the supplied index's cannot be met. The report
    /// lists every request for each such package. A candidate that makes one is bypassed;
    /// a request from the root or a held release refuses the resolution.
    fn registry_conflict(&self, state: &State) -> Option<Pending> {
        let registry = self.index.registry.as_str();
        let mut sections = Vec::new();
        let mut declarers = BTreeSet::new();
        let mut fixed = false;
        for (name, requests) in &state.requirements {
            if !state.foreign(name) {
                continue;
            }
            let mut lines: Vec<_> = requests
                .iter()
                .filter_map(|r| state.describe(self.root, name, r, Some(registry)))
                .map(|line| format!("  {line}"))
                .collect();
            lines.sort();
            sections.push(format!(
                "conflicting registries for {name}: the supplied index is registry {registry:?}\n{}",
                lines.join("\n")
            ));
            for from in requests
                .iter()
                .filter(|r| matches!(r.request, Request::Foreign { .. }))
                .filter_map(|r| r.from.as_ref())
            {
                fixed |= from == self.root || self.held(from);
                declarers.insert((from.clone(), state.selected[from].version.clone()));
            }
        }
        if sections.is_empty() {
            return None;
        }
        let mut message = sections.join("\n");
        if fixed {
            message.push_str(&format!("\n  a root resolves against one index: declarations of the root and of held releases must name registry {registry:?}"));
        }
        Some(Pending::Registry {
            message,
            declarers: (!fixed).then_some(declarers),
        })
    }

    /// Record why each newer release of an update target is not selected, unless the
    /// search already recorded it.
    fn not_taken(&mut self, state: &State) {
        for name in self.update {
            let Some(selected) = state.selected.get(name) else {
                continue;
            };
            let current = names::version_components(&selected.version);
            for entry in self.index.packages.get(name).into_iter().flatten() {
                if names::version_components(&entry.version) <= current
                    || self
                        .bypassed
                        .iter()
                        .any(|b| &b.name == name && b.version == entry.version)
                {
                    continue;
                }
                let excluding = state.excluding(self.root, name, &entry.version);
                let (kind, reason, held) = if !excluding.is_empty() {
                    let held = self
                        .range_block(state, name, &entry.version)
                        .unwrap_or_default();
                    let reason = format!("excluded by {}", excluding.join("; "));
                    (Skip::Excluded, reason, held)
                } else if entry.yanked {
                    let reason = "yanked in the supplied index".to_owned();
                    (Skip::Yanked, reason, BTreeSet::new())
                } else {
                    continue;
                };
                self.bypassed.insert(Bypass {
                    name: name.clone(),
                    version: entry.version.clone(),
                    reason,
                    kind,
                    held,
                });
            }
        }
    }

    fn choose(
        &mut self,
        mut branch: State,
        name: &str,
        candidate: &Candidate,
        pending: Option<&str>,
    ) -> std::result::Result<State, Failure> {
        let invalid = |reason| {
            Failure::Invalid(match pending {
                Some(refusal) => format!("{refusal}\n{reason}"),
                None => reason,
            })
        };
        let registry = self.index.registry.as_str();
        let root = self.root;
        let dependency = name != root;
        let source = self
            .manifest(name, &candidate.pin)
            .map_err(|err| invalid(format!("registry {name}@{}: {err}", candidate.version)))?;
        let manifest = &source.manifest;
        if manifest.version != candidate.version {
            return Err(invalid(format!(
                "registry selected {name}@{} but its pinned manifest declares {}@{}",
                candidate.version, manifest.name, manifest.version
            )));
        }
        let reject = |reason: String| {
            Failure::Conflict(Conflict::new(Cause::Rejected(Bypass::rejected(
                name,
                &candidate.version,
                reason,
            ))))
        };
        manifest
            .check_toolchain(crate::identity::MAKOTO_VERSION)
            .map_err(|diagnostic| reject(diagnostic.message))?;
        if dependency && manifest.library.is_none() {
            return Err(reject(
                "binary package; its dependent requires a source library".into(),
            ));
        }
        for module in manifest.library.as_ref().unwrap_or(&source.binary_modules) {
            if let Some(owner) = branch.module_owners.insert(module.clone(), name.to_owned()) {
                if let Some(claim) = branch.editable.get(&owner) {
                    let route = branch.path(&branch.ancestors(name), root);
                    return Err(reject(format!(
                        "{route}: {name}@{} Kamotsu.toml [library].modules claims module `{module}` already owned by editable package `{owner}` ({claim})",
                        candidate.version
                    )));
                }
                return Err(reject(format!(
                    "module `{module}` is already owned by {owner}@{}",
                    branch.selected[&owner].version
                )));
            }
        }
        branch.selected.insert(name.to_owned(), candidate.clone());
        for target in manifest.dependencies.keys().chain(manifest.registry_dependencies.keys()) {
            if let Some(local) = branch.editable.get(target) {
                let declaration = if let Some(path) = manifest.dependencies.get(target) {
                    format!("path {path:?}")
                } else {
                    let req = &manifest.registry_dependencies[target];
                    format!("registry {:?}, version {:?}", req.registry, req.version)
                };
                let route = branch.path(&branch.ancestors(name), root);
                return Err(reject(format!("package `{target}` is both editable and registry-selected\n{local}\n{route} -> {target}: {name}/Kamotsu.toml [dependencies.{target}] {declaration}")));
            }
        }
        branch.expand(name, source, registry).map_err(reject)?;
        self.search(branch)
    }

    /// Naming a package in the update releases its held pin, so a path declaration
    /// that reaches it needs a range in the root manifest or an exact operator pin.
    fn unbound(&self, state: &State, name: &str) -> bool {
        if name == self.root || self.held(name) || self.path_held(state, name) {
            return false;
        }
        self.path_only(state, name)
    }

    /// Reached by a path declaration, with no range from the root and no operator pin.
    fn path_only(&self, state: &State, name: &str) -> bool {
        let requests = &state.requirements[name];
        requests
            .iter()
            .any(|r| matches!(r.request, Request::Path(_)))
            && !requests.iter().any(|r| match &r.request {
                Request::Range(_, _) | Request::Foreign { .. } => {
                    r.from.as_deref() == Some(self.root)
                }
                Request::Pin(_) => true,
                Request::Path(_) => false,
            })
    }

    fn unbound_message(&self, state: &State, name: &str) -> Result<String> {
        let eligible = self
            .candidates(state, name, true)?
            .into_iter()
            .filter(|c| state.matches(name, &c.version))
            .collect::<Vec<_>>();
        let problem = format!("unranged path dependency {name} has no reviewed binding");
        let message = state.explain(self.root, name, &eligible, &problem);
        Ok(format!(
            "{message}\n  pass --pin {name}=VERSION, or declare a registry requirement for {name} in the root manifest"
        ))
    }

    fn search(&mut self, state: State) -> std::result::Result<State, Failure> {
        // A later manifest may add a path declaration or a range to a package
        // already selected. Examine every reached name, including those packages.
        let missing_binding = state
            .depth
            .keys()
            .filter(|name| self.unbound(&state, name))
            .min_by_key(|name| (state.depth[*name], *name))
            .map(|name| self.unbound_message(&state, name))
            .transpose()
            .map_err(Failure::Invalid)?;
        let pending = match missing_binding {
            Some(binding) => Some(Pending::Binding(binding)),
            None => self.registry_conflict(&state),
        };
        // In a bounds case a path declaration can reach a package already chosen afresh.
        let moved = |name: &str, c: &Candidate| {
            self.path_held(&state, name) && {
                let (version, pin) = &self.locked[name];
                version != &c.version || pin != &c.pin
            }
        };
        if let Some((name, _)) = state
            .selected
            .iter()
            .find(|(name, c)| !state.matches(name, &c.version) || moved(name, c))
        {
            if let Some(refusal) = &pending {
                return Err(refusal.failure());
            }
            let available = self.candidates(&state, name, false).map_err(Failure::Invalid)?;
            return Err(Failure::Conflict(self.conflict(&state, name, &available)));
        }
        let next = state
            .depth
            .keys()
            .filter(|name| {
                !state.selected.contains_key(*name)
                    && !self.unbound(&state, name)
                    && !state.foreign(name)
            })
            .min_by_key(|name| (state.depth[*name], *name));
        // Collect declarations from the other reachable, bound manifests before
        // reporting the missing binding or the request for another registry. Never
        // acquire a candidate for either.
        let Some(name) = next else {
            if let Some(refusal) = &pending {
                return Err(refusal.failure());
            }
            // Only the completed graph shows whether a path declaration holds a yanked
            // starting release that a bounds case kept available.
            let unheld = state.selected.iter().find(|(name, c)| {
                self.bounds && c.yanked && !self.held(name) && !self.path_held(&state, name)
            });
            if let Some((name, c)) = unheld {
                return Err(Failure::Conflict(Conflict::new(Cause::Requirements(format!(
                    "selected {name}@{} is yanked in the supplied index and this case does not hold it: a bounds case keeps a yanked release only as its pinned root or as the starting binding of a package that a path declaration reaches and neither a root range nor a pin does",
                    c.version
                )))));
            }
            return Ok(state);
        };
        let candidates = self.candidates(&state, name, false).map_err(Failure::Invalid)?;
        let target = self.update.contains(name);
        let locked = self.locked.get(name).map(|(version, _)| version);
        let newer = |version: &str| {
            locked.is_some_and(|held| {
                names::version_components(version) > names::version_components(held)
            })
        };
        let mut rejected = Conflict::default();
        // Releases of an update target not taken because a held release would have to move.
        let mut blocked = Vec::new();
        for candidate in &candidates {
            if !state.matches(name, &candidate.version) {
                if target && newer(&candidate.version) {
                    if let Some(held) = self.range_block(&state, name, &candidate.version) {
                        blocked.push((candidate.version.clone(), held));
                    }
                }
                continue;
            }
            let chosen = self.choose(
                state.clone(),
                name,
                candidate,
                pending.as_ref().map(Pending::message),
            );
            let chosen = match chosen {
                Err(Failure::Registry(declarers, conflict))
                    if pending.is_none()
                        && declarers.contains(&(name.to_owned(), candidate.version.clone())) =>
                {
                    Err(Failure::Conflict(conflict))
                }
                other => other,
            };
            match chosen {
                Err(Failure::Conflict(conflict)) => {
                    if let Some(refusal) = &pending {
                        return Err(refusal.failure());
                    }
                    // Bypassed when every cause on this branch is an R8 rejection, of this
                    // release or a deeper one: no range, pin or named package admits it.
                    // A requirements conflict or a held block makes it excluded.
                    let bypassed = conflict.held.is_empty()
                        && conflict.reasons.iter().all(
                            |cause| matches!(cause, Cause::Rejected(b) if b.kind == Skip::Bypassed),
                        );
                    if !conflict.held.is_empty() {
                        blocked.push((candidate.version.clone(), conflict.held.clone()));
                    }
                    self.bypassed.insert(Bypass {
                        name: name.to_owned(),
                        version: candidate.version.clone(),
                        reason: conflict.bypass_reason(name, &candidate.version),
                        kind: if bypassed {
                            Skip::Bypassed
                        } else {
                            Skip::Excluded
                        },
                        held: conflict.held.clone(),
                    });
                    rejected.held.extend(conflict.held);
                    rejected.reasons.extend(conflict.reasons);
                }
                Ok(_) if target && locked == Some(&candidate.version) && !blocked.is_empty() => {
                    // A compatible intermediate upgrade is fine. Falling back to exactly
                    // the starting target would conceal the required additional update.
                    let stuck = self.stuck(name, &candidate.version, &blocked);
                    rejected.reasons.insert(Cause::Stuck(stuck));
                    return Err(Failure::Conflict(rejected));
                }
                other => return other,
            }
        }
        if let Some(refusal) = &pending {
            return Err(refusal.failure());
        }
        if rejected.reasons.is_empty() {
            rejected = self.conflict(&state, name, &candidates);
        }
        Err(Failure::Conflict(rejected))
    }
}

#[cfg(test)]
mod tests;
