//! Discover local package declarations and immutable source snapshots without compiling the program.
//! Package names select a single directory in a root. Edges keep the spelling and location that
//! selected it; canonical directories are used only to open and deduplicate local inputs.

use super::{read_metadata, LoadError, Manifest, Policy, Snapshot};
use crate::sources::{self, objects::Pin, RegistrySelection, SourceLock};
use makoto_base::{Diagnostics, SourceMap, Span};
use ofuda::RegistryDependency;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::path::{Path, PathBuf};

pub(crate) struct Graph {
    pub root: String,
    pub nodes: BTreeMap<String, Node>,
    order: Vec<String>,
    pub source_lock: Option<SourceLock>,
    /// Local replacements selected for this run, sorted by package name.
    pub replaced: Vec<super::replace::Replaced>,
}

impl Graph {
    /// Dependencies precede their consumers, visiting every package exactly once.
    pub fn topological_order(&self) -> &[String] {
        &self.order
    }

    pub(super) fn into_dependency_order(self) -> impl Iterator<Item = Node> {
        let mut nodes = self.nodes;
        self.order
            .into_iter()
            .map(move |name| nodes.remove(&name).expect("discovered package"))
    }
}

pub(crate) struct Node {
    pub directory: PathBuf,
    pub snapshot: Snapshot,
    pub manifest: Manifest,
    pub policy: Policy,
    pub edges: Vec<Edge>,
    pub generator_files: Option<GeneratorFiles>,
}

/// A generator receives exactly these captured bytes, regardless of whether its
/// package came from an editable checkout or a rehashed Git object in a bundle.
pub(crate) struct GeneratorFiles {
    pub tool: Vec<u8>,
    pub inputs: BTreeMap<String, Vec<u8>>,
}

impl GeneratorFiles {
    fn capture(
        snapshot: &Snapshot,
        recipe: &ofuda::Generator,
        mut read: impl FnMut(&str) -> Result<Vec<u8>, String>,
    ) -> Result<Self, String> {
        let mut get = |path: &str| {
            let bytes = read(path)?;
            if snapshot.get(path).is_some_and(|source| source != bytes) {
                return Err(format!(
                    "generator file `{path}` changed while taking the compiler snapshot"
                ));
            }
            Ok(bytes)
        };
        let tool = get(&recipe.tool)?;
        let inputs = crate::generator::collect_inputs(recipe, get)?;
        Ok(Self { tool, inputs })
    }
}

#[derive(Clone)]
pub(crate) struct Edge {
    pub package: String,
    pub requested: DependencyRequest,
    pub line: usize,
    pub column: usize,
}

/// Path requests retain their original string representation in exact-source locks.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(untagged)]
pub(crate) enum DependencyRequest {
    Path(String),
    Registry(RegistryDependency),
}

impl DependencyRequest {
    pub(super) fn path(&self) -> Result<&str, String> {
        match self {
            Self::Path(path) => Ok(path),
            Self::Registry(req) => Err(format!(
                "registry `{}` requires a resolved source lock; use `kamotsu fetch --index <file> --root <package>` in a separate directory for the indexed root",
                req.registry
            )),
        }
    }
}

impl fmt::Display for DependencyRequest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Path(path) => f.write_str(path),
            Self::Registry(req) => write!(f, "{} from registry `{}`", req.version, req.registry),
        }
    }
}

impl Node {
    pub(super) fn read(directory: &Path) -> Result<Self, LoadError> {
        let snapshot = ofuda::scan(directory).map_err(LoadError::without_map)?;
        Self::from_snapshot(directory, snapshot, |path| {
            crate::generator::read_file(directory, path)
        })
    }

    pub(crate) fn from_snapshot(
        directory: &Path,
        snapshot: Snapshot,
        read: impl FnMut(&str) -> Result<Vec<u8>, String>,
    ) -> Result<Self, LoadError> {
        let mut map = SourceMap::new();
        let mut diagnostics = Diagnostics::new();
        let (manifest, kotowari) = read_metadata(&snapshot, &mut map, &mut diagnostics);
        let Some(manifest) = manifest.filter(|_| !diagnostics.has_errors()) else {
            return Err(LoadError { diagnostics, map });
        };
        let policy = Policy::package(&manifest, kotowari.as_ref());
        let generator_files = manifest
            .generator
            .as_ref()
            .map(|recipe| GeneratorFiles::capture(&snapshot, recipe, read))
            .transpose()
            .map_err(|error| {
                LoadError::source(format!(
                    "cannot capture generator for {}: {error}",
                    manifest.name
                ))
            })?;
        let declarations: BTreeMap<_, _> = manifest
            .dependencies
            .iter()
            .map(|(name, path)| (name, DependencyRequest::Path(path.clone())))
            .chain(
                manifest
                    .registry_dependencies
                    .iter()
                    .map(|(name, req)| (name, DependencyRequest::Registry(req.clone()))),
            )
            .collect();
        let edges = declarations
            .into_iter()
            .map(|(package, requested)| {
                let span = manifest.dependency_spans[package];
                let location = map
                    .file(span.file)
                    .expect("registered manifest")
                    .line_col(span.lo);
                Edge {
                    package: package.clone(),
                    requested,
                    line: location.line as usize,
                    column: location.col as usize,
                }
            })
            .collect();
        Ok(Self {
            directory: directory.to_owned(),
            snapshot,
            manifest,
            policy,
            edges,
            generator_files,
        })
    }

    /// Before the compiler consumes a source, replay its generator against the
    /// captured input bytes. This never updates an editable tree or an object store.
    pub(crate) fn check_generated(&self) -> Result<(), LoadError> {
        if let Some(recipe) = &self.manifest.generator {
            let files = self
                .generator_files
                .as_ref()
                .expect("captured by graph discovery");
            let outputs =
                crate::generator::execute(recipe, &files.tool, &files.inputs).map_err(|error| {
                    LoadError::source(format!("generator for {}: {error}", self.manifest.name))
                })?;
            for path in &recipe.outputs {
                let output = outputs.get(path).ok_or_else(|| {
                    LoadError::source(format!(
                        "generator for {} did not produce `{path}`",
                        self.manifest.name
                    ))
                })?;
                if self.snapshot.get(path) != Some(output.as_slice()) {
                    return Err(LoadError::source(format!(
                        "generated source `{path}` in {} differs from the pinned generator's output; run `kamotsu generate` in its editable checkout",
                        self.manifest.name
                    )));
                }
            }
        }
        Ok(())
    }
}

/// Discover the root's graph and apply the requested local replacements to it.
pub(crate) fn discover_replaced(
    root: &Path,
    replacements: &[super::replace::Replacement],
) -> Result<Graph, LoadError> {
    super::replace::apply(discover(root)?, replacements)
}

pub(crate) fn discover(root: &Path) -> Result<Graph, LoadError> {
    let directory = root
        .canonicalize()
        .map_err(|e| LoadError::source(format!("cannot open package {}: {e}", root.display())))?;
    if let Some(lock) = SourceLock::read_optional(&directory).map_err(LoadError::source)? {
        return lock.checked_graph(&sources::store(&directory), Some(&directory));
    }
    discover_with(&directory, &mut Node::read, &|directory, edge| {
        directory
            .join(edge.requested.path()?)
            .canonicalize()
            .map_err(|e| e.to_string())
    })
}

/// The locked graph has a virtual parent containing one directory per catalog name.
/// Ordinary path libraries and pinned libraries share traversal and all ownership checks.
pub(crate) fn pinned_graph(
    root: &str,
    store: Option<&Path>,
    registry: Option<&RegistrySelection>,
    mut acquire: impl FnMut(&str) -> Result<(Pin, Node), String>,
) -> Result<Graph, LoadError> {
    let mut packages = BTreeMap::new();
    let mut read = |logical: &Path| {
        let name = logical.to_str().expect("package names are ASCII");
        let (pin, mut node) = acquire(name).map_err(LoadError::source)?;
        pin.validate(name).map_err(LoadError::source)?;
        node.directory = store
            .map(|s| s.join(&pin.sha256))
            .unwrap_or_else(|| logical.to_owned());
        if node.manifest.name != name {
            return Err(LoadError::source(format!(
                "pin for `{name}` contains package `{}`",
                node.manifest.name
            )));
        }
        if let Some(selection) = registry {
            let expected = selection.versions.get(name).ok_or_else(|| {
                LoadError::source(format!("registry selection has no version for `{name}`"))
            })?;
            if node.manifest.version != *expected {
                return Err(LoadError::source(format!(
                    "registry selected {name} {expected} but its pinned Kamotsu.toml declares {}",
                    node.manifest.version
                )));
            }
        }
        packages.insert(name.to_owned(), pin);
        Ok(node)
    };
    let mut graph = discover_with(Path::new(root), &mut read, &|directory, edge| {
        if registry.is_some() && matches!(edge.requested, DependencyRequest::Registry(_)) {
            return Ok(PathBuf::from(&edge.package));
        }
        catalog_path(directory, &edge.package, edge.requested.path()?)
    })?;
    let edges = graph
        .nodes
        .iter()
        .map(|(name, node)| {
            (
                name.clone(),
                node.edges
                    .iter()
                    .map(|e| (e.package.clone(), e.requested.clone()))
                    .collect(),
            )
        })
        .collect();
    graph.source_lock =
        Some(SourceLock::new(root, packages, edges, registry.cloned()).map_err(LoadError::source)?);
    Ok(graph)
}

/// Both exact pins and registry candidates occupy logical sibling directories.
/// Normalize the manifest request entirely within that space.
pub(crate) fn catalog_path(
    directory: &Path,
    package: &str,
    requested: &str,
) -> Result<PathBuf, String> {
    use std::path::Component;
    let mut parts = directory.to_owned();
    for component in Path::new(requested).components() {
        match component {
            Component::Normal(p) => parts.push(p),
            Component::CurDir => {}
            Component::ParentDir if parts.pop() => {}
            _ => return Err("path leaves the source catalog".into()),
        }
    }
    if parts != Path::new(package) {
        return Err(format!(
            "path selects `{}`, expected sibling `{package}`",
            parts.display()
        ));
    }
    Ok(parts)
}

pub(super) fn discover_with(
    directory: &Path,
    read: &mut impl FnMut(&Path) -> Result<Node, LoadError>,
    resolve: &impl Fn(&Path, &Edge) -> Result<PathBuf, String>,
) -> Result<Graph, LoadError> {
    let mut discovery = Discovery::default();
    let root = discovery.visit(directory, None, read, resolve)?;
    discovery.check_modules()?;
    let selected = &discovery.nodes[&root];
    if selected.manifest.library.is_none() && selected.snapshot.get("src/main.mkt").is_none() {
        let mut diagnostics = Diagnostics::new();
        if selected.snapshot.get("src/lib.mkt").is_some() {
            diagnostics.error(makoto_front::codes::UNSUPPORTED_LIBRARY, Span::DUMMY,
                "a source library must declare its modules in [library]; src/lib.mkt alone does not select a library");
        }
        diagnostics.error(
            makoto_front::codes::NO_ROOT_MODULE,
            Span::DUMMY,
            format!(
                "binary package `{root}` has no root module `src/main.mkt` at {}",
                directory.display()
            ),
        );
        return Err(LoadError::without_map(diagnostics));
    }
    Ok(Graph {
        root,
        nodes: discovery.nodes,
        order: discovery.order,
        source_lock: None,
        replaced: Vec::new(),
    })
}

#[derive(Default)]
struct Discovery {
    nodes: BTreeMap<String, Node>,
    directories: BTreeMap<PathBuf, String>,
    active: BTreeSet<PathBuf>,
    // The first incoming edge gives a bounded-size explanation even for a large diamond graph.
    parents: BTreeMap<String, (String, Edge)>,
    order: Vec<String>,
}

impl Discovery {
    fn visit(
        &mut self,
        directory: &Path,
        via: Option<(&str, &Edge)>,
        read: &mut impl FnMut(&Path) -> Result<Node, LoadError>,
        resolve: &impl Fn(&Path, &Edge) -> Result<PathBuf, String>,
    ) -> Result<String, LoadError> {
        if let Some(name) = self.directories.get(directory) {
            if let Some((parent, edge)) = via {
                let problem = if self.active.contains(directory) {
                    Some(format!("local dependency cycle at {}", directory.display()))
                } else if edge.package != *name {
                    Some(format!(
                        "dependency key `{}` does not match package `{name}` at {}",
                        edge.package,
                        directory.display()
                    ))
                } else {
                    None
                };
                if let Some(message) = problem {
                    return Err(LoadError::source(format!(
                        "{message}\n{}",
                        self.route(parent, Some(edge))
                    )));
                }
            }
            return Ok(name.clone());
        }

        let node = read(directory).map_err(|mut e| {
            if let Some((parent, edge)) = via {
                let route = self.route(parent, Some(edge));
                let mut diagnostics = Diagnostics::new();
                for d in e.diagnostics.into_vec() {
                    diagnostics.push(
                        d.with_note(format!("while reading {}\n{route}", directory.display())),
                    );
                }
                e.diagnostics = diagnostics;
            }
            e
        })?;
        let name = node.manifest.name.clone();
        if let Some((parent, edge)) = via {
            if name != edge.package || node.manifest.library.is_none() {
                return Err(LoadError::source(format!(
                    "dependency `{}` requires a [library] package with that name at {}\n{}",
                    edge.package,
                    directory.display(),
                    self.route(parent, Some(edge))
                )));
            }
            if let Some(previous) = self.nodes.get(&name) {
                return Err(LoadError::source(format!(
                    "dependency `{name}` resolved to two different directories\n{} selects {}\n{} selects {}",
                    self.route(&name, None), previous.directory.display(),
                    self.route(parent, Some(edge)), directory.display()
                )));
            }
            self.parents
                .insert(name.clone(), (parent.to_owned(), edge.clone()));
        }

        let edges = node.edges.clone();
        self.nodes.insert(name.clone(), node);
        self.directories.insert(directory.to_owned(), name.clone());
        self.active.insert(directory.to_owned());
        for edge in &edges {
            let path = resolve(directory, edge).map_err(|e| {
                LoadError::source(format!(
                    "cannot resolve dependency `{}` at {}: {e}\n{}",
                    edge.package,
                    edge.requested,
                    self.route(&name, Some(edge))
                ))
            })?;
            self.visit(&path, Some((&name, edge)), read, resolve)?;
        }
        self.active.remove(directory);
        self.order.push(name.clone());
        Ok(name)
    }

    fn route<'a>(&'a self, mut name: &'a str, last: Option<&'a Edge>) -> String {
        let mut edges = Vec::new();
        if let Some(edge) = last {
            edges.push((name, edge));
        }
        while let Some((parent, edge)) = self.parents.get(name) {
            edges.push((parent.as_str(), edge));
            name = parent;
        }
        let mut chain = name.to_owned();
        let mut locations = Vec::new();
        for (parent, edge) in edges.into_iter().rev() {
            chain.push_str(" -> ");
            chain.push_str(&edge.package);
            let manifest = self.nodes[parent].directory.join("Kamotsu.toml");
            locations.push(format!(
                "{}:{}:{} ({})",
                manifest.display(),
                edge.line,
                edge.column,
                edge.requested
            ));
        }
        if locations.is_empty() {
            return format!(
                "{chain} ({})",
                self.nodes[name].directory.join("Kamotsu.toml").display()
            );
        }
        format!("{chain} [{}]", locations.join(", "))
    }

    fn check_modules(&self) -> Result<(), LoadError> {
        let mut owners = BTreeMap::new();
        for (name, node) in &self.nodes {
            if let Some(modules) = &node.manifest.library {
                for module in modules {
                    if let Some(previous) = owners.insert(module.as_str(), name.as_str()) {
                        return Err(LoadError::source(format!(
                            "module `{module}` is owned by both `{name}` and `{previous}`\n{}\n{}",
                            self.route(previous, None),
                            self.route(name, None)
                        )));
                    }
                    if node.snapshot.get(&format!("src/{module}.mkt")).is_none() {
                        return Err(LoadError::source(format!(
                            "source library `{name}` is missing src/{module}.mkt\n{}",
                            self.route(name, None)
                        )));
                    }
                }
            }
        }
        let mut linked_paths = BTreeMap::new();
        for (name, node) in &self.nodes {
            for path in node.snapshot.paths() {
                let Some(module) = source_module(path) else {
                    continue;
                };
                if let Some(owner) = owners.get(module) {
                    if *owner != name {
                        return Err(LoadError::source(format!(
                            "local `{path}` shadows module `{module}` owned by dependency `{owner}`\n{}\n{}",
                            self.route(name, None), self.route(owner, None)
                        )));
                    }
                } else if node.manifest.library.is_some() {
                    return Err(LoadError::source(format!(
                        "source library `{name}` does not declare module `{module}` from `{path}`\n{}", self.route(name, None)
                    )));
                }
                if let Some((previous, other_path)) =
                    linked_paths.insert(path.to_ascii_lowercase(), (name.as_str(), path))
                {
                    if other_path != path {
                        let mut diagnostics = Diagnostics::new();
                        diagnostics.error(
                            ofuda::codes::CASE_COLLISION,
                            Span::DUMMY,
                            format!(
                            "paths collide under case folding: `{other_path}`, `{path}`\n{}\n{}",
                            self.route(previous, None), self.route(name, None)
                        ),
                        );
                        return Err(LoadError::without_map(diagnostics));
                    }
                }
            }
        }
        Ok(())
    }
}

pub(super) fn source_module(path: &str) -> Option<&str> {
    if let Some(file) = path.strip_prefix("src/") {
        return file.split('.').next();
    }
    path.strip_prefix("proofs/")?.split('/').next()
}
