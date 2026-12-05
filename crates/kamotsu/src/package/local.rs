//! Resolve relative path source libraries. Each package is read once and independently
//! type-checked with just its dependencies and its own capability grants. The final program
//! compiles the exact same source buffers, with flat, uniquely owned module names.

use super::graph::{self, source_module};
use super::*;
use makoto_base::{digest, DigestKind};
use std::rc::Rc;

struct Library {
    sources: Snapshot,
    dependency: Dependency,
    modules: BTreeSet<String>,
}

type Closure = BTreeMap<String, Rc<Library>>;

pub(super) fn load(root: &Path) -> Result<Package, LoadError> {
    compile_graph(root, graph::discover(root)?)
}

pub(super) fn compile_graph(control: &Path, mut graph: graph::Graph) -> Result<Package, LoadError> {
    let root_name = graph.root.clone();
    let source_lock = graph.source_lock.take();
    let mut checked = BTreeMap::<String, Closure>::new();
    for node in graph.into_dependency_order() {
        node.check_generated()?;
        let mut closure = Closure::new();
        for edge in &node.edges {
            closure.extend(
                checked[&edge.package]
                    .iter()
                    .map(|(name, lib)| (name.clone(), Rc::clone(lib))),
            );
        }

        if node.manifest.name == root_name {
            let mut pkg = if node.manifest.library.is_none() && closure.is_empty() {
                check_snapshot(&node.directory, node.snapshot, &[])?
            } else {
                link(&node.directory, &node.snapshot, &node.manifest, &closure)?
            };
            if let Some(lock) = source_lock {
                pkg.root = control.to_owned();
                if lock.packages.contains_key(&root_name) {
                    pkg.borrowed_scripts.extend(
                        pkg.snapshot
                            .paths()
                            .filter(|p| p.starts_with("proofs/"))
                            .map(str::to_owned),
                    );
                }
                pkg.source_lock = Some(lock);
            }
            return Ok(pkg);
        }
        let pkg = link(&node.directory, &node.snapshot, &node.manifest, &closure)?;
        let name = node.manifest.name;
        let lib = Library {
            sources: node.snapshot,
            dependency: Dependency {
                tree: pkg.inventory.tree,
                policy: node.policy,
                modules: pkg.modules.iter().cloned().collect(),
                capabilities: pkg.capabilities(),
            },
            modules: node.manifest.library.expect("a dependency is a library"),
        };
        closure.insert(name.clone(), Rc::new(lib));
        checked.insert(name, closure);
    }
    unreachable!("the graph contains the requested root")
}

fn link(
    root: &Path,
    own: &Snapshot,
    manifest: &Manifest,
    libraries: &Closure,
) -> Result<Package, LoadError> {
    let mut linked = BTreeSet::new();
    let mut sources = Vec::new();
    let mut borrowed_scripts = BTreeSet::new();
    let mut records = Vec::new();
    for (name, lib) in libraries {
        linked.extend(lib.modules.iter().cloned());
        for path in lib.sources.paths() {
            let bytes = lib.sources.get(path).expect("snapshot path");
            if source_module(path).is_some() {
                if path.starts_with("proofs/") {
                    borrowed_scripts.insert(path.to_owned());
                }
                sources.push((path.to_owned(), bytes.to_vec()));
            } else {
                let role = if path == "Kamotsu.toml" {
                    Role::Manifest
                } else {
                    Role::Policy
                };
                records.push(ofuda::SourceRecord {
                    path: format!("dependencies/{name}/{path}"),
                    role,
                    digest: digest(DigestKind::Source, bytes),
                });
            }
        }
    }
    let mut linked: Vec<_> = linked.into_iter().collect();
    for path in own.paths() {
        sources.push((
            path.to_owned(),
            own.get(path).expect("snapshot path").to_vec(),
        ));
    }
    if let Some(modules) = &manifest.library {
        linked.extend(modules.iter().cloned());
        sources.push(("src/main.mkt".into(), b"fn main() {}\n".to_vec()));
    }
    let merged = Snapshot::from_files(sources, own.lock().map(<[u8]>::to_vec))
        .map_err(LoadError::without_map)?;
    let mut pkg = check_snapshot(root, merged, &linked)?;
    pkg.borrowed_scripts = borrowed_scripts;
    pkg.dependencies = libraries
        .iter()
        .map(|(name, lib)| (name.clone(), lib.dependency.clone()))
        .collect();
    if manifest.library.is_some() {
        // The compiler-owned empty entry participates in Core, never in the source inventory.
        pkg.inventory.files.retain(|f| f.path != "src/main.mkt");
    }
    pkg.inventory.files.extend(records);
    pkg.inventory.files.sort_by(|a, b| a.path.cmp(&b.path));
    pkg.inventory.tree = ofuda::tree_digest(&pkg.inventory.files);
    Ok(pkg)
}
