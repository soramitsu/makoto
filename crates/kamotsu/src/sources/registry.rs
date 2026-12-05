//! An immutable, order-independent registry snapshot. Index entries locate packages;
//! dependency constraints come exclusively from their verified source manifests.
use super::objects::{regular, Pin};
use crate::package::graph::{DependencyRequest, Graph, RegistryRequest};
use makoto_base::{digest, to_canonical, Digest, DigestKind};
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

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub(super) struct Bypass {
    pub name: String,
    pub version: String,
    pub reason: String,
}

impl std::fmt::Display for Bypass {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}@{}: {}", self.name, self.version, self.reason)
    }
}

fn with_bypasses(mut reason: String, bypassed: &BTreeSet<Bypass>) -> String {
    for candidate in bypassed {
        reason.push_str(&format!("\n  bypassed {candidate}"));
    }
    reason
}

pub(super) struct CandidateManifest {
    pub manifest: Manifest,
    pub binary_modules: BTreeSet<String>,
}

pub(super) enum RootRequest<'a> {
    Range(&'a str),
    Editable(&'a Graph),
}

impl<'a> From<&'a str> for RootRequest<'a> {
    fn from(range: &'a str) -> Self {
        Self::Range(range)
    }
}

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

    /// A targeted update holds every other reachable lock entry fixed, including yanks.
    pub fn resolve<'a>(
        &self,
        root: &str,
        request: impl Into<RootRequest<'a>>,
        locked: &Solution,
        update: Option<&str>,
        pins: &BTreeMap<String, String>,
        read: impl FnMut(&str, &Pin) -> Result<CandidateManifest>,
    ) -> Result<Resolution> {
        if !names::is_package_name(root) {
            return Err(format!("invalid registry root {root:?}"));
        }
        let mut state = match request.into() {
            RootRequest::Editable(graph) => State::from_editable(graph, &self.registry)?,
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
            read,
            manifests: BTreeMap::new(),
            bypassed: BTreeSet::new(),
        };
        let selected = solver.search(state).map_err(|err| match err {
            Failure::Conflict(conflict) => {
                let messages: BTreeSet<_> = conflict
                    .reasons
                    .iter()
                    .map(Cause::message)
                    .chain(solver.bypassed.iter().map(|b| format!("rejected {b}")))
                    .collect();
                messages.into_iter().collect::<Vec<_>>().join("\n")
            }
            Failure::Invalid(reason) => with_bypasses(reason, &solver.bypassed),
        })?;
        // A candidate can fail in one branch and succeed in another. Only name
        // candidates that this selection actually passed over.
        solver.bypassed.retain(|b| {
            selected
                .get(&b.name)
                .is_none_or(|(version, _)| version != &b.version)
        });
        for (name, version) in pins {
            if !selected.contains_key(name) {
                return Err(with_bypasses(
                    format!(
                    "operator --pin {name}={version} names a package outside the selected graph"
                ),
                    &solver.bypassed,
                ));
            }
        }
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
}

impl Request {
    fn range(text: &str) -> Result<Self> {
        Ok(Self::Range(text.to_owned(), VersionRange::parse(text)?))
    }
}

#[derive(Clone, Default)]
struct State {
    selected: BTreeMap<String, Candidate>,
    module_owners: BTreeMap<String, String>,
    editable: BTreeMap<String, String>,
    requirements: BTreeMap<String, Vec<Requirement>>,
    depth: BTreeMap<String, usize>,
}

impl State {
    /// Fix the editable owners and declarations before any candidate acquisition.
    fn from_editable(graph: &Graph, registry: &str) -> Result<Self> {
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
        if requests.is_empty() {
            return Err(format!(
                "editable root `{}` has only path declarations and needs no source lock",
                graph.root
            ));
        }
        let mut errors = Vec::new();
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
        self.requirements[name].iter().all(|r| match &r.request {
            Request::Range(_, range) => range.matches(version),
            Request::Path(_) => true,
            Request::Pin(exact) => version == exact,
        })
    }

    fn explain(&self, root: &str, name: &str, candidates: &[Candidate], problem: &str) -> String {
        let mut reasons = Vec::new();
        for req in &self.requirements[name] {
            if let Some(parent) = &req.from {
                let path = self.path(&self.ancestors(parent), root);
                let declaration = match &req.request {
                    Request::Path(dir) => format!("path {dir:?}"),
                    Request::Range(text, _) => format!("version {text:?}"),
                    Request::Pin(_) => unreachable!("operator pins have no declaring manifest"),
                };
                reasons.push(format!(
                    "  {path}: {parent}/Kamotsu.toml [dependencies.{name}] requires {declaration}"
                ));
            } else if let Request::Range(text, _) = &req.request {
                reasons.push(format!("  requested root {name} {text}"));
            } else if let Request::Pin(version) = &req.request {
                reasons.push(format!("  operator --pin {name}={version}"));
            }
        }
        reasons.sort();
        let versions: Vec<_> = candidates.iter().map(|c| c.version.as_str()).collect();
        format!(
            "{problem}; eligible versions: [{}]\n{}",
            versions.join(", "),
            reasons.join("\n")
        )
    }

    fn expand(&mut self, name: &str, manifest: &Manifest, registry: &str) -> Result<()> {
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
            Ok(())
        };
        for (dep, request) in &manifest.registry_dependencies {
            if request.registry != registry {
                return Err(format!("{name}@{} Kamotsu.toml [dependencies.{dep}] requires registry {:?}, but the selected index is {registry:?}", manifest.version, request.registry));
            }
            add(dep, Request::range(&request.version)?)?;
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

#[derive(Default)]
struct Conflict {
    reasons: BTreeSet<Cause>,
    held: bool,
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
enum Cause {
    Rejected(Bypass),
    Requirements(String),
}

impl Cause {
    fn message(&self) -> String {
        match self {
            Self::Rejected(b) => format!("rejected {b}"),
            Self::Requirements(message) => message.clone(),
        }
    }
}

impl Conflict {
    fn new(cause: Cause, held: bool) -> Self {
        Self {
            reasons: BTreeSet::from([cause]),
            held,
        }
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
    /// Unreviewed path binding, unavailable source, or failed authentication.
    /// None can be resolved by choosing a different version on another branch.
    Invalid(String),
}

struct Solver<'a, F> {
    index: &'a Index,
    root: &'a str,
    locked: &'a Solution,
    update: Option<&'a str>,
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

    fn candidates(&self, name: &str, unbound: bool) -> Result<Vec<Candidate>> {
        let mut candidates = self.index.packages.get(name).cloned().unwrap_or_default();
        let Some((version, pin)) = self.locked.get(name) else {
            candidates.retain(|c| !c.yanked);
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
        if self.update == Some(name) {
            candidates.retain(|c| !c.yanked || (!unbound && &c.version == version));
        } else {
            candidates.retain(|c| &c.version == version);
        }
        Ok(candidates)
    }

    fn conflict(&self, state: &State, name: &str, candidates: &[Candidate]) -> Conflict {
        // Report the need to expand a targeted update only when the index actually
        // offers a different, eligible version for the accumulated requirements.
        let held = self.update.is_some_and(|target| target != name)
            && self.locked.contains_key(name)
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
        if held {
            message.push_str(&format!("\n  {name} is held at its reviewed pin; changing it requires expanding the update to include {name}"));
        }
        Conflict::new(Cause::Requirements(message), held)
    }

    fn choose(
        &mut self,
        mut branch: State,
        name: &str,
        candidate: &Candidate,
        missing_binding: Option<&str>,
    ) -> std::result::Result<Solution, Failure> {
        let invalid = |reason| {
            Failure::Invalid(match missing_binding {
                Some(binding) => format!("{binding}\n{reason}"),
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
            Failure::Conflict(Conflict::new(
                Cause::Rejected(Bypass {
                    name: name.to_owned(),
                    version: candidate.version.clone(),
                    reason,
                }),
                false,
            ))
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
        branch.expand(name, manifest, registry).map_err(reject)?;
        self.search(branch)
    }

    fn unbound(&self, state: &State, name: &str) -> bool {
        if name == self.root || (self.locked.contains_key(name) && self.update != Some(name)) {
            return false;
        }
        let requests = &state.requirements[name];
        requests
            .iter()
            .any(|r| matches!(r.request, Request::Path(_)))
            && !requests.iter().any(|r| match &r.request {
                Request::Range(_, _) => r.from.as_deref() == Some(self.root),
                Request::Pin(_) => true,
                Request::Path(_) => false,
            })
    }

    fn unbound_message(&self, state: &State, name: &str) -> Result<String> {
        let eligible = self
            .candidates(name, true)?
            .into_iter()
            .filter(|c| state.matches(name, &c.version))
            .collect::<Vec<_>>();
        let problem = format!("unranged path dependency {name} has no reviewed binding");
        let message = state.explain(self.root, name, &eligible, &problem);
        Ok(format!(
            "{message}\n  pass --pin {name}=VERSION, or declare a registry requirement for {name} in the root manifest"
        ))
    }

    fn search(&mut self, state: State) -> std::result::Result<Solution, Failure> {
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
        if let Some((name, _)) = state
            .selected
            .iter()
            .find(|(name, c)| !state.matches(name, &c.version))
        {
            if let Some(binding) = missing_binding {
                return Err(Failure::Invalid(binding));
            }
            let available = self.candidates(name, false).map_err(Failure::Invalid)?;
            return Err(Failure::Conflict(self.conflict(&state, name, &available)));
        }
        let next = state
            .depth
            .keys()
            .filter(|name| !state.selected.contains_key(*name) && !self.unbound(&state, name))
            .min_by_key(|name| (state.depth[*name], *name));
        // Collect declarations from the other reachable, bound manifests before
        // reporting the missing binding. Never acquire an unbound candidate.
        let Some(name) = next else {
            if let Some(binding) = missing_binding {
                return Err(Failure::Invalid(binding));
            }
            return Ok(state
                .selected
                .into_iter()
                .map(|(name, c)| (name, (c.version, c.pin)))
                .collect());
        };
        let candidates = self.candidates(name, false).map_err(Failure::Invalid)?;
        let mut rejected = Conflict::default();
        for candidate in candidates
            .iter()
            .filter(|c| state.matches(name, &c.version))
        {
            match self.choose(state.clone(), name, candidate, missing_binding.as_deref()) {
                Err(Failure::Conflict(conflict)) => {
                    if let Some(binding) = missing_binding {
                        return Err(Failure::Invalid(binding));
                    }
                    self.bypassed.insert(Bypass {
                        name: name.to_owned(),
                        version: candidate.version.clone(),
                        reason: conflict.bypass_reason(name, &candidate.version),
                    });
                    rejected.held |= conflict.held;
                    rejected.reasons.extend(conflict.reasons);
                }
                Ok(_)
                    if self.update == Some(name)
                        && self
                            .locked
                            .get(name)
                            .is_some_and(|(version, _)| version == &candidate.version)
                        && rejected.held =>
                {
                    // A compatible intermediate upgrade is fine. Falling back to exactly
                    // the starting target would conceal the required additional update.
                    return Err(Failure::Conflict(rejected));
                }
                other => return other,
            }
        }
        if let Some(binding) = missing_binding {
            return Err(Failure::Invalid(binding));
        }
        if rejected.reasons.is_empty() {
            rejected = self.conflict(&state, name, &candidates);
        }
        Err(Failure::Conflict(rejected))
    }
}

#[cfg(test)]
mod tests;
