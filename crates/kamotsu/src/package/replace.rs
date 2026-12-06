//! Local replacements (`--replace NAME=PATH`). Within a root a package name selects one
//! node, so a replacement substitutes that node on every incoming declaration or the
//! command refuses before anything is compiled. A replaced graph is never published.

use super::graph::{catalog_path, discover_with, DependencyRequest, Edge, Graph, Node};
use super::plan::source_digest;
use super::LoadError;
use crate::{codes, sources};
use makoto_base::{Diagnostic, Diagnostics, Digest, Span};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

/// A requested replacement. The directory was resolved against the invocation directory.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Replacement {
    pub package: String,
    pub directory: PathBuf,
}

impl Replacement {
    /// Parse `NAME=PATH`, resolving a relative path against the current directory.
    pub fn parse(text: &str) -> Result<Self, String> {
        let (package, path) = text
            .split_once('=')
            .ok_or_else(|| format!("--replace takes NAME=PATH, not `{text}`"))?;
        if !ofuda::names::is_package_name(package) {
            return Err(format!("--replace: `{package}` is not a package name"));
        }
        if path.is_empty() {
            return Err(format!("--replace {package}= requires a directory"));
        }
        let directory = std::path::absolute(path)
            .map_err(|e| format!("--replace {package}: cannot resolve `{path}`: {e}"))?;
        Ok(Self { package: package.to_owned(), directory })
    }
}

/// The package a replacement displaced, as the unreplaced graph selected it.
#[derive(Clone, Debug)]
pub(crate) struct Displaced {
    pub directory: PathBuf,
    pub version: String,
    pub source: Digest,
}

/// What a replacement changed in a root's graph.
#[derive(Clone, Debug)]
pub(crate) struct Replaced {
    pub package: String,
    /// The canonical replacement directory.
    pub directory: PathBuf,
    pub new_version: String,
    pub new_source: Digest,
    /// `None` when the unreplaced graph selects no package of this name: the replacement
    /// became reachable only through another replacement's manifest.
    pub old: Option<Displaced>,
}

fn refusal(message: impl Into<String>, notes: Vec<String>) -> LoadError {
    let mut diagnostic = Diagnostic::error(codes::REPLACEMENT, Span::DUMMY, message);
    for note in notes {
        diagnostic = diagnostic.with_note(note);
    }
    let mut diagnostics = Diagnostics::new();
    diagnostics.push(diagnostic);
    LoadError::without_map(diagnostics)
}

/// `manifest:line:column field = "request"` for a declaration.
pub(crate) fn declaration(node: &Node, edge: &Edge) -> String {
    let (key, requested) = match &edge.requested {
        DependencyRequest::Path(path) => ("path", format!("{path:?}")),
        DependencyRequest::Registry(req) => (
            "version",
            format!("{:?} (registry `{}`)", req.version, req.registry),
        ),
    };
    format!(
        "{}:{}:{} dependencies.{}.{key} = {requested}",
        node.directory.join("Kamotsu.toml").display(),
        edge.line,
        edge.column,
        edge.package
    )
}

/// Read and check one requested replacement directory.
fn read_replacement(r: &Replacement, root: &Node, control: Option<&Path>) -> Result<(PathBuf, Node), LoadError> {
    let directory = r.directory.canonicalize().map_err(|e| {
        refusal(
            format!(
                "cannot open the replacement for `{}` at {}: {e}",
                r.package,
                r.directory.display()
            ),
            vec![],
        )
    })?;
    if let Some(root) = control {
        sources::check_editable_path(root, &directory).map_err(|e| {
            refusal(format!("--replace {}={}: {e}", r.package, r.directory.display()), vec![])
        })?;
    }
    let node = Node::read_editable(&directory, control).map_err(|mut e| {
        let mut diagnostics = Diagnostics::new();
        for d in e.diagnostics.into_vec() {
            diagnostics.push(d.with_note(format!(
                "while reading the replacement for `{}` at {}",
                r.package,
                directory.display()
            )));
        }
        e.diagnostics = diagnostics;
        e
    })?;
    let manifest = directory.join("Kamotsu.toml");
    if node.manifest.name != r.package {
        return Err(refusal(
            format!(
                "--replace {}={}: that directory holds package `{}`, not `{}`",
                r.package,
                r.directory.display(),
                node.manifest.name,
                r.package
            ),
            vec![format!(
                "{} declares [package].name = {:?}",
                manifest.display(),
                node.manifest.name
            )],
        ));
    }
    if node.manifest.library.is_none() {
        return Err(refusal(
            format!(
                "--replace {}={}: package `{}` there is not a source library",
                r.package,
                r.directory.display(),
                r.package
            ),
            vec!["a replacement must declare its modules in [library]".into()],
        ));
    }
    if node.manifest.toolchain != root.manifest.toolchain {
        return Err(refusal(
            format!(
                "--replace {}={}: the replacement requires Makoto {} but root `{}` requires {}",
                r.package,
                r.directory.display(),
                node.manifest.toolchain,
                root.manifest.name,
                root.manifest.toolchain
            ),
            vec![format!(
                "{} declares [toolchain].makoto = {:?}",
                manifest.display(),
                node.manifest.toolchain
            )],
        ));
    }
    Ok((directory, node))
}

/// Select every replacement on every incoming edge of the graph reached from the root
/// through the replacement manifests, or refuse. Unreachable packages are pruned before
/// any check, so only the final graph decides whether a replacement is used.
pub(crate) fn apply(mut original: Graph, requested: &[Replacement]) -> Result<Graph, LoadError> {
    if requested.is_empty() {
        return Ok(original);
    }
    let root = original.root.clone();
    let mut fresh = BTreeMap::new();
    let mut directories = BTreeMap::new();
    let mut displaced = BTreeMap::new();
    for r in requested {
        if fresh.contains_key(&r.package) {
            return Err(refusal(format!("--replace names `{}` more than once", r.package), vec![]));
        }
        if r.package == root {
            return Err(refusal(
                format!(
                    "--replace {}: `{root}` is the root of this build; select a different root with --package",
                    r.package
                ),
                vec![],
            ));
        }
        let root_node = &original.nodes[&root];
        let control = original.source_lock.as_ref().filter(|lock| lock.is_editable())
            .map(|_| root_node.directory.as_path());
        let (directory, node) = read_replacement(r, root_node, control)?;
        displaced.insert(
            r.package.clone(),
            original.nodes.get(&r.package).map(|old| Displaced {
                directory: old.directory.clone(),
                version: old.manifest.version.clone(),
                source: source_digest(old),
            }),
        );
        directories.insert(r.package.clone(), directory);
        fresh.insert(r.package.clone(), node);
    }
    let context = format!(
        "with {} in effect",
        directories
            .iter()
            .map(|(name, dir)| format!("--replace {name}={}", dir.display()))
            .collect::<Vec<_>>()
            .join(" ")
    );
    let with_context = |mut e: LoadError| {
        let mut diagnostics = Diagnostics::new();
        for d in e.diagnostics.into_vec() {
            diagnostics.push(d.with_note(context.clone()));
        }
        e.diagnostics = diagnostics;
        e
    };
    let unused = |name: &str, unselected: &[String]| {
        let mut notes = vec![
            "an unused replacement is an error so that a misspelled or stale replacement cannot pass silently".to_owned(),
        ];
        notes.extend(unselected.iter().cloned());
        refusal(
            format!(
                "--replace {name}={} is unused: no package reached from `{root}` declares `{name}`",
                directories[name].display()
            ),
            notes,
        )
    };

    let source_lock = original.source_lock.take();
    let mut graph = match source_lock {
        None => {
            // Editable roots: every declaration of a replaced name selects the replacement,
            // and the replacement's own declarations come from its manifest. Unchanged
            // packages keep the snapshots the original graph already took.
            let directory = original.nodes[&root].directory.clone();
            let mut known: BTreeMap<PathBuf, Node> = original
                .nodes
                .into_values()
                .map(|node| (node.directory.clone(), node))
                .collect();
            let mut fresh: BTreeMap<PathBuf, Node> = fresh
                .into_values()
                .map(|node| (node.directory.clone(), node))
                .collect();
            let mut read = |dir: &Path| match fresh.remove(dir) {
                Some(node) => Ok(node),
                None => known.remove(dir).map(Ok).unwrap_or_else(|| Node::read(dir)),
            };
            let graph = discover_with(&directory, &mut read, &|dir, edge| {
                if let Some(target) = directories.get(&edge.package) {
                    return Ok(target.clone());
                }
                dir.join(edge.requested.path()?)
                    .canonicalize()
                    .map_err(|e| e.to_string())
            })
            .map_err(with_context)?;
            if let Some(name) = directories.keys().find(|name| !graph.nodes.contains_key(*name)) {
                return Err(unused(name, &[]));
            }
            graph
        }
        Some(lock) => {
            // A pinned root selects only packages its source lock pins or a replacement
            // supplies. Nothing is acquired or resolved. The original graph already loaded
            // and rehashed every pin.
            let mut nodes = original.nodes;
            nodes.extend(fresh);
            let mut reached = BTreeSet::new();
            let mut unselected = Vec::new();
            let mut misplaced = Vec::new();
            let mut stack = vec![root.clone()];
            while let Some(name) = stack.pop() {
                if !reached.insert(name.clone()) {
                    continue;
                }
                let node = &nodes[&name];
                for edge in &node.edges {
                    // A pinned graph resolves a path inside its catalog, where each package
                    // occupies the directory of its name. A replacement's declarations get
                    // the check a pinned package's declarations passed when it was locked.
                    // An editable root has real directories beside the catalog, and the
                    // mixed check below covers its declarations.
                    if !lock.is_editable() {
                        if let DependencyRequest::Path(path) = &edge.requested {
                            if let Err(reason) = catalog_path(Path::new(&name), &edge.package, path) {
                                misplaced.push(format!("{}: {reason}", declaration(node, edge)));
                            }
                        }
                    }
                    if let Some(target) = nodes.get(&edge.package) {
                        if lock.is_editable() && !directories.contains_key(&edge.package) {
                            if let Err(problem) = check_mixed_source(
                                &lock, &nodes[&root].directory, node, edge, target,
                            ) {
                                unselected.push(format!("{}: {problem}", declaration(node, edge)));
                            }
                        }
                        stack.push(edge.package.clone());
                    } else {
                        unselected.push(format!(
                            "{} selects `{}`, which {} does not pin and no --replace supplies",
                            declaration(node, edge),
                            edge.package,
                            crate::sources::LOCK_FILE
                        ));
                    }
                }
            }
            if !misplaced.is_empty() {
                return Err(refusal(
                    format!(
                        "--replace cannot be applied to pinned root `{root}`: {} path {} not select the catalog directory of the package it names; a pinned graph resolves `NAME = {{ path = \"../NAME\" }}` and no other path",
                        misplaced.len(),
                        if misplaced.len() == 1 { "declaration does" } else { "declarations do" },
                    ),
                    misplaced.into_iter().chain([context]).collect(),
                ));
            }
            if let Some(name) = directories.keys().find(|name| !reached.contains(*name)) {
                return Err(unused(name, &unselected));
            }
            if !unselected.is_empty() {
                let message = if lock.is_editable() {
                    format!(
                        "--replace cannot be applied to editable root `{root}`: dependency declarations differ from the sources selected by {}; nothing is acquired under --replace",
                        sources::LOCK_FILE
                    )
                } else {
                    format!(
                        "--replace cannot be applied to pinned root `{root}`: {} {} a package that {} does not select; nothing is acquired under --replace",
                        unselected.len(),
                        if unselected.len() == 1 { "declaration selects" } else { "declarations select" },
                        crate::sources::LOCK_FILE
                    )
                };
                return Err(refusal(message, unselected.into_iter().chain([context]).collect()));
            }
            let mut read = |logical: &Path| {
                let name = logical.to_str().expect("package names are ASCII");
                nodes.remove(name).ok_or_else(|| {
                    LoadError::source(format!(
                        "{} does not select `{name}`",
                        crate::sources::LOCK_FILE
                    ))
                })
            };
            let mut graph = discover_with(Path::new(&root), &mut read, &|_, edge| {
                Ok(PathBuf::from(&edge.package))
            })
            .map_err(with_context)?;
            graph.source_lock = Some(lock);
            graph
        }
    };

    // Total or refused: every version requirement in the final graph must admit what it
    // selects, the replacement on each incoming declaration and a locked pin elsewhere.
    let mut unsatisfied = Vec::new();
    for node in graph.nodes.values() {
        for edge in &node.edges {
            let DependencyRequest::Registry(req) = &edge.requested else { continue };
            let target = &graph.nodes[&edge.package];
            let selected = &target.manifest.version;
            let admits = ofuda::VersionRange::parse(&req.version)
                .map(|range| range.matches(selected))
                .unwrap_or(false);
            if !admits {
                let what = match directories.get(&edge.package) {
                    Some(dir) => format!("the replacement {} {selected} at {}", edge.package, dir.display()),
                    None => format!(
                        "{} {selected}, the version {} selects",
                        edge.package,
                        crate::sources::LOCK_FILE
                    ),
                };
                unsatisfied.push(format!("{} does not admit {what}", declaration(node, edge)));
            }
        }
    }
    if !unsatisfied.is_empty() {
        return Err(refusal(
            format!(
                "--replace cannot be applied: {} version {} not admit the selected package; nothing was compiled",
                unsatisfied.len(),
                if unsatisfied.len() == 1 { "requirement does" } else { "requirements do" }
            ),
            unsatisfied.into_iter().chain([context]).collect(),
        ));
    }
    graph.replaced = directories
        .into_iter()
        .map(|(package, directory)| {
            let node = &graph.nodes[&package];
            Replaced {
                new_version: node.manifest.version.clone(),
                new_source: source_digest(node),
                old: displaced.remove(&package).flatten(),
                package,
                directory,
            }
        })
        .collect();
    Ok(graph)
}

/// Resolve surviving declarations against the same directories and logical siblings
/// as the reviewed graph. Edges to replacements have already selected their directory.
fn check_mixed_source(
    lock: &sources::SourceLock,
    control: &Path,
    node: &Node,
    edge: &Edge,
    target: &Node,
) -> Result<(), String> {
    match &edge.requested {
        DependencyRequest::Registry(req) => {
            let registry = &lock
                .registry
                .as_ref()
                .expect("editable lock has a registry")
                .name;
            if &req.registry != registry || !lock.packages.contains_key(&edge.package) {
                return Err(format!(
                    "{} does not select `{}` from registry `{}`",
                    sources::LOCK_FILE,
                    edge.package,
                    req.registry
                ));
            }
            if !lock
                .edges
                .values()
                .any(|requests| requests.get(&edge.package) == Some(&edge.requested))
            {
                return Err(format!(
                    "{} has no matching request for `{}` from registry `{}` with range {:?}",
                    sources::LOCK_FILE,
                    edge.package,
                    req.registry,
                    req.version
                ));
            }
        }
        DependencyRequest::Path(path) if lock.packages.contains_key(&edge.package) => {
            super::graph::catalog_path(Path::new(&node.manifest.name), &edge.package, path)?;
        }
        DependencyRequest::Path(path) => {
            let path = node.directory.join(path);
            let actual = sources::check_editable_path(control, &path)?;
            if actual != target.directory {
                return Err(format!(
                    "path selects {}, expected editable package `{}` at {}",
                    actual.display(),
                    edge.package,
                    target.directory.display()
                ));
            }
        }
    }
    Ok(())
}
