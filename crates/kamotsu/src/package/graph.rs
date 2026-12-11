//! Discover local package declarations and immutable source snapshots without compiling the program.
//! Package names select a single directory in a root. Edges keep the spelling and location that
//! selected it; canonical directories are used only to open and deduplicate local inputs.

use super::{read_metadata, LoadError, Manifest, Policy, Snapshot};
use crate::sources::objects::{self, Pin};
use crate::sources::{self, RegistrySelection, SourceLock};
use makoto_base::{Diagnostics, SourceMap, Span};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::path::{Path, PathBuf};

#[derive(Clone)]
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

    /// Keep only the named packages, in the same dependency order. `test --bounds` uses
    /// this to recover the editable closure from the captured mixed graph, so the editable
    /// buffers are read exactly once.
    pub(crate) fn retain(&mut self, keep: impl Fn(&str) -> bool) {
        self.nodes.retain(|name, _| keep(name));
        self.order.retain(|name| keep(name));
    }

    pub(super) fn into_dependency_order(self) -> impl Iterator<Item = Node> {
        let mut nodes = self.nodes;
        self.order
            .into_iter()
            .map(move |name| nodes.remove(&name).expect("discovered package"))
    }
}

#[derive(Clone)]
pub(crate) struct Node {
    pub directory: PathBuf,
    pub snapshot: Snapshot,
    pub manifest: Manifest,
    pub policy: Policy,
    pub edges: Vec<Edge>,
    pub generator_files: Option<GeneratorFiles>,
    /// During acquisition and generation the editable root may lack its declared outputs.
    allow_missing_outputs: bool,
}

/// A generator receives exactly these captured bytes, regardless of whether its
/// package came from an editable checkout or a rehashed Git object in a bundle.
#[derive(Clone)]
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
    Registry(RegistryRequest),
}

/// Only the registry name and range participate in source selection and lock replay.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct RegistryRequest {
    pub registry: String,
    pub version: String,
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

/// Capture the existing sources after scan found only an absent src/ directory.
/// Proof scripts still claim their modules while fetch selects libraries and
/// while generate checks the editable root's graph.
#[cfg(unix)]
fn generation_snapshot_without_src(directory: &Path) -> Result<Snapshot, String> {
    use rustix::fs::{open, openat, statat, AtFlags, Dir, FileType, Mode, OFlags};
    use std::fs::File;
    use std::io::{self, Read};

    let read_flags = OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::CLOEXEC | OFlags::NONBLOCK;
    let dir_flags = read_flags | OFlags::DIRECTORY;
    let capture = || -> io::Result<_> {
        let read = |dir: &File, name: &str| -> io::Result<_> {
            let meta = statat(dir, name, AtFlags::SYMLINK_NOFOLLOW)?;
            if FileType::from_raw_mode(meta.st_mode) != FileType::RegularFile {
                return Err(io::Error::other(format!("expected a regular file at {name}")));
            }
            let mut file = File::from(openat(dir, name, read_flags, Mode::empty())?);
            if !file.metadata()?.is_file() {
                return Err(io::Error::other(format!("expected a regular file at {name}")));
            }
            let mut bytes = Vec::new();
            file.read_to_end(&mut bytes)?;
            Ok(bytes)
        };
        let root = File::from(open(directory, dir_flags, Mode::empty())?);
        let mut files = vec![("Kamotsu.toml".to_owned(), read(&root, "Kamotsu.toml")?)];
        match read(&root, "Kotowari.toml") {
            Ok(bytes) => files.push(("Kotowari.toml".to_owned(), bytes)),
            Err(e) if e.kind() == io::ErrorKind::NotFound => (),
            Err(e) => return Err(e),
        }
        let proofs = match openat(&root, "proofs", dir_flags, Mode::empty()) {
            Ok(fd) => File::from(fd),
            Err(rustix::io::Errno::NOENT) => return Ok(files),
            Err(e) => return Err(e.into()),
        };
        for module in Dir::read_from(&proofs)? {
            let module = module?;
            let name = module.file_name().to_str().map_err(io::Error::other)?;
            if name == "." || name == ".." {
                continue;
            }
            let meta = statat(&proofs, name, AtFlags::SYMLINK_NOFOLLOW)?;
            if FileType::from_raw_mode(meta.st_mode) != FileType::Directory {
                continue;
            }
            let dir = File::from(openat(&proofs, name, dir_flags, Mode::empty())?);
            for entry in Dir::read_from(&dir)? {
                let entry = entry?;
                let script = entry.file_name().to_str().map_err(io::Error::other)?;
                if script.ends_with(".proof") {
                    files.push((format!("proofs/{name}/{script}"), read(&dir, script)?));
                }
            }
        }
        Ok(files)
    };
    let files = capture().map_err(|e| format!("cannot capture {}: {e}", directory.display()))?;
    Snapshot::from_files(files, None).map_err(|d| d.render(&SourceMap::new()))
}

#[cfg(windows)]
fn generation_snapshot_without_src(directory: &Path) -> Result<Snapshot, String> {
    ofuda::inventory::scan_for_generation(directory).map_err(|d| d.render(&SourceMap::new()))
}

pub(crate) fn source_requests(manifest: &Manifest) -> BTreeMap<String, DependencyRequest> {
    manifest
        .dependencies
        .iter()
        .map(|(name, path)| (name.clone(), DependencyRequest::Path(path.clone())))
        .chain(
            manifest
                .registry_dependencies
                .iter()
                .map(|(name, req)| {
                    let source = RegistryRequest {
                        registry: req.registry.clone(),
                        version: req.version.clone(),
                    };
                    (name.clone(), DependencyRequest::Registry(source))
                }),
        )
        .collect()
}

impl Node {
    pub(super) fn read(directory: &Path) -> Result<Self, LoadError> {
        Self::read_editable(directory, None)
    }

    pub(super) fn read_editable(
        directory: &Path,
        control: Option<&Path>,
    ) -> Result<Self, LoadError> {
        Self::capture_directory(directory, control, false)
    }

    fn capture_directory(
        directory: &Path,
        control: Option<&Path>,
        allow_missing_outputs: bool,
    ) -> Result<Self, LoadError> {
        let snapshot = match ofuda::scan(directory) {
            Ok(snapshot) => snapshot,
            // A generator can create the package's first src/ directory. The inventory
            // still checks every existing path before this exception for the absent src/.
            Err(errors)
                if allow_missing_outputs
                    && errors.len() == 1
                    && errors
                        .iter()
                        .all(|d| d.code == ofuda::codes::MISSING_SOURCE)
                    && matches!(directory.join("src").try_exists(), Ok(false)) =>
            {
                generation_snapshot_without_src(directory).map_err(LoadError::source)?
            }
            Err(errors) => return Err(LoadError::without_map(errors)),
        };
        let mut node = Self::from_snapshot(directory, snapshot, |path| {
            if let Some(root) = control {
                sources::check_editable_path(root, &directory.join(path))?;
            }
            crate::generator::read_file(directory, path)
        })?;
        node.allow_missing_outputs = allow_missing_outputs;
        Ok(node)
    }

    fn missing_outputs(&self) -> impl Iterator<Item = &str> {
        self.manifest.generator.iter()
            .filter(|_| self.allow_missing_outputs)
            .flat_map(|recipe| recipe.outputs.iter().map(String::as_str))
            .filter(|path| self.snapshot.get(path).is_none())
    }

    fn has_module_file(&self, path: &str) -> bool {
        self.snapshot.get(path).is_some() || self.missing_outputs().any(|output| output == path)
    }

    pub(crate) fn owned_modules(&self) -> BTreeSet<String> {
        if let Some(modules) = &self.manifest.library {
            return modules.clone();
        }
        let mut modules = super::snapshot_modules(&self.snapshot);
        modules.extend(self.missing_outputs().filter_map(source_module).map(str::to_owned));
        modules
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
        let edges = source_requests(&manifest)
            .into_iter()
            .map(|(package, requested)| {
                let span = manifest.dependency_spans[&package];
                let location = map
                    .file(span.file)
                    .expect("registered manifest")
                    .line_col(span.lo);
                Edge {
                    package,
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
            allow_missing_outputs: false,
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
    discover_root(root, false)
}

pub(crate) fn discover_for_generate(root: &Path) -> Result<Graph, LoadError> {
    discover_root(root, true)
}

fn discover_root(root: &Path, allow_missing_outputs: bool) -> Result<Graph, LoadError> {
    let directory = root
        .canonicalize()
        .map_err(|e| LoadError::source(format!("cannot open package {}: {e}", root.display())))?;
    if let Some(lock) = SourceLock::read_optional(&directory).map_err(LoadError::source)? {
        if allow_missing_outputs && lock.is_editable() {
            let editable = capture_editable(&directory, Some(&lock), true)?;
            return complete_mixed(&lock, &sources::store(&directory), editable);
        }
        return lock.checked_graph(&sources::store(&directory), Some(&directory));
    }
    let mut read = |dir: &Path| Node::capture_directory(dir, None, allow_missing_outputs && dir == directory);
    discover_with(&directory, &mut read, &|parent, edge| {
        let DependencyRequest::Path(path) = &edge.requested else {
            return Err(format!(
                "{} requires a registry selection; run `kamotsu fetch --index FILE --expect-index DIGEST` in {}",
                parent.join("Kamotsu.toml").display(), directory.display()
            ));
        };
        parent.join(path).canonicalize().map_err(|e| e.to_string())
    })
}

/// Capture every editable package once, following only its path declarations. Registry
/// declarations remain on their nodes as resolver inputs.
pub(crate) fn editable_for_fetch(
    control: &Path,
    expected: Option<&SourceLock>,
) -> Result<Graph, LoadError> {
    capture_editable(control, expected, true)
}

fn capture_editable(
    control: &Path,
    expected: Option<&SourceLock>,
    allow_missing_outputs: bool,
) -> Result<Graph, LoadError> {
    let control = control.canonicalize().map_err(|e| {
        LoadError::source(format!("cannot open package {}: {e}", control.display()))
    })?;
    sources::check_existing_store(&control).map_err(LoadError::source)?;
    let graph = discover_filtered(
        &control,
        &mut |dir| {
            let node = Node::capture_directory(dir, Some(&control), allow_missing_outputs && dir == control)?;
            if let Some(lock) = expected {
                if dir == control && node.manifest.name != lock.root {
                    return Err(LoadError::source(format!(
                        "{} declares package `{}` but {} selects root `{}`",
                        dir.join("Kamotsu.toml").display(),
                        node.manifest.name,
                        sources::LOCK_FILE,
                        lock.root
                    )));
                }
                check_editable_requests(lock, &node, &control)?;
            }
            Ok(node)
        },
        &|dir, edge| match &edge.requested {
            DependencyRequest::Path(path) => {
                let target = dir.join(path);
                sources::check_editable_path(&control, &target).map(Some)
            }
            DependencyRequest::Registry(_) => Ok(None),
        },
    )?;
    if let Some(lock) = expected {
        if graph.nodes.keys().ne(lock.editable.iter()) {
            return Err(LoadError::source(format!(
                "{} editable packages {:?} differ from those reachable from `{}`: {:?}",
                sources::LOCK_FILE,
                lock.editable,
                graph.root,
                graph.nodes.keys().collect::<Vec<_>>()
            )));
        }
    }
    Ok(graph)
}

fn check_editable_requests(
    lock: &SourceLock,
    node: &Node,
    control: &Path,
) -> Result<(), LoadError> {
    let name = &node.manifest.name;
    let manifest = node.directory.join("Kamotsu.toml");
    let expected = lock.edges.get(name).filter(|_| lock.editable.binary_search(name).is_ok())
        .ok_or_else(|| LoadError::source(format!(
            "{} declares editable package `{name}` absent from {}; run `kamotsu update --index FILE --preview` in {}",
            manifest.display(), sources::LOCK_FILE, control.display()
        )))?;
    let actual = source_requests(&node.manifest);
    if &actual == expected {
        return Ok(());
    }
    let names: BTreeSet<_> = expected.keys().chain(actual.keys()).collect();
    let mut changes = Vec::new();
    for target in names {
        let old = expected.get(target);
        let new = actual.get(target);
        if old != new {
            let kind = if old.is_none() {
                "added"
            } else if new.is_none() {
                "removed"
            } else {
                "changed"
            };
            let value = |req: Option<&DependencyRequest>| match req {
                Some(DependencyRequest::Path(path)) => format!("path = {path:?}"),
                Some(DependencyRequest::Registry(req)) => {
                    format!("registry = {:?}, version = {:?}", req.registry, req.version)
                }
                None => "absent".to_owned(),
            };
            changes.push(format!(
                "{kind} dependencies.{target}: locked {}, manifest {}",
                value(old),
                value(new)
            ));
        }
    }
    if !changes.is_empty() {
        return Err(LoadError::source(format!(
            "{} source requests differ from {}:\n{}\nrun `kamotsu update --index FILE --preview` in {}",
            manifest.display(), sources::LOCK_FILE, changes.join("\n"), control.display()
        )));
    }
    Ok(())
}

/// Replay both closures against a single selection, using the checked buffers throughout.
pub(crate) fn mixed_graph(
    lock: &SourceLock,
    store: &Path,
    control: &Path,
) -> Result<Graph, LoadError> {
    complete_mixed(lock, store, capture_editable(control, Some(lock), false)?)
}

pub(crate) fn complete_mixed(
    lock: &SourceLock,
    store: &Path,
    editable: Graph,
) -> Result<Graph, LoadError> {
    if !lock.packages.is_empty() {
        sources::check_store(store).map_err(LoadError::source)?;
    }
    let mut nodes = editable.nodes;
    let selection = lock
        .registry
        .as_ref()
        .expect("editable lock has a registry");
    let mut graph = discover_with(
        Path::new(&lock.root),
        &mut |logical| {
            let name = logical.to_str().expect("package name");
            if let Some(node) = nodes.remove(name) {
                return Ok(node);
            }
            let pin = lock.packages.get(name).ok_or_else(|| {
                LoadError::source(format!("{} has no pin for `{name}`", sources::LOCK_FILE))
            })?;
            let mut node = objects::load(store, name, pin)
                .and_then(|object| object.node(name))
                .map_err(LoadError::source)?;
            let expected = &selection.versions[name];
            if &node.manifest.version != expected {
                return Err(LoadError::source(format!(
                    "registry selected {name} {expected} but its pinned Kamotsu.toml declares {}",
                    node.manifest.version
                )));
            }
            let requests = node.edges.iter().map(|e| (&e.package, &e.requested));
            if requests.ne(lock.edges[name].iter()) {
                return Err(LoadError::source(format!(
                    "{} edges for `{name}` differ from its pinned Kamotsu.toml",
                    sources::LOCK_FILE
                )));
            }
            node.directory = store.join(&pin.sha256);
            Ok(node)
        },
        &|logical, edge| {
            if lock
                .packages
                .contains_key(logical.to_str().expect("package name"))
            {
                if let DependencyRequest::Path(path) = &edge.requested {
                    return catalog_path(logical, &edge.package, path);
                }
            }
            Ok(PathBuf::from(&edge.package))
        },
    )?;
    if graph.nodes.keys().ne(lock.edges.keys()) {
        return Err(LoadError::source(format!(
            "{} contains packages unreachable from `{}`",
            sources::LOCK_FILE,
            lock.root
        )));
    }
    graph.source_lock = Some(lock.clone());
    Ok(graph)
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
    discover_filtered(directory, read, &|dir, edge| resolve(dir, edge).map(Some))
}

fn discover_filtered(
    directory: &Path,
    read: &mut impl FnMut(&Path) -> Result<Node, LoadError>,
    resolve: &impl Fn(&Path, &Edge) -> Result<Option<PathBuf>, String>,
) -> Result<Graph, LoadError> {
    let mut discovery = Discovery::default();
    let root = discovery.visit(directory, None, read, resolve)?;
    discovery.check_modules()?;
    let selected = &discovery.nodes[&root];
    if selected.manifest.library.is_none() && !selected.has_module_file("src/main.mkt") {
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
        resolve: &impl Fn(&Path, &Edge) -> Result<Option<PathBuf>, String>,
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
            // [0.2] A 0.2 package may link 0.1 libraries; a 0.1 package links only 0.1
            // libraries, whose certificates and rules it can represent (ch. 05 §11).
            if let Some(consumer) = self.nodes.get(parent) {
                if !consumer.manifest.language.is_02() && node.manifest.language.is_02() {
                    return Err(LoadError::source(format!(
                        "dependency `{name}` is written in Makoto {}, but `{parent}` is written in Makoto {}; a 0.1.0 package depends only on 0.1.0 libraries\n{}",
                        node.manifest.language,
                        consumer.manifest.language,
                        self.route(parent, Some(edge))
                    )));
                }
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
            if let Some(path) = path {
                self.visit(&path, Some((&name, edge)), read, resolve)?;
            }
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
                    if !node.has_module_file(&format!("src/{module}.mkt")) {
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
            for path in node.snapshot.paths().chain(node.missing_outputs()) {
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

#[cfg(test)]
mod discovery_tests;
