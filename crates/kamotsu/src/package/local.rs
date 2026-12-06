//! Resolve relative path source libraries. Each package is read once and independently
//! type-checked with just its dependencies and its own capability grants. The final program
//! compiles the exact same source buffers, with flat, uniquely owned module names.
//!
//! A package with `strict_dependencies = true` is held to R14 in its own compilation
//! ([`super::strict`]). Its findings do not stop the graph: every package that compiles is
//! still checked, and the run is refused at the end with the findings of all of them.

use super::graph::{self, source_module};
use super::strict::{self, Measurement, Rules};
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

pub(super) fn compile_graph(control: &Path, graph: graph::Graph) -> Result<Package, LoadError> {
    compile(control, graph, None).map(|pkg| pkg.expect("an enforcing compilation returns the root or an error"))
}

/// Compile every package that can be compiled and apply R14 to each as if it had opted in
/// (`check --strict-dependencies`). The root is returned when it compiled.
pub(super) fn measure_graph(control: &Path, graph: graph::Graph) -> (Measurement, Option<Package>) {
    let mut measurement = Measurement { enumerated: graph.nodes.len(), ..Measurement::default() };
    for (name, node) in &graph.nodes {
        measurement.unexamined_scripts.insert(name.clone(), strict::stored_scripts(&node.snapshot));
    }
    let root = compile(control, graph, Some(&mut measurement)).unwrap_or_default();
    measurement.finish();
    (measurement, root)
}

/// Without `measure`, the first failure stops the graph and R14 applies to strict packages;
/// with it, failures and findings are recorded and every independent package is visited.
fn compile(control: &Path, mut graph: graph::Graph, mut measure: Option<&mut Measurement>) -> Result<Option<Package>, LoadError> {
    let rules = Rules::new(&graph);
    let mut report = strict::Report::default();
    let root_name = graph.root.clone();
    let source_lock = graph.source_lock.take();
    let mut checked = BTreeMap::<String, Closure>::new();
    for node in graph.into_dependency_order() {
        let name = node.manifest.name.clone();
        if let Some(m) = measure.as_deref_mut() {
            if let Some(edge) = node.edges.iter().find(|e| !checked.contains_key(&e.package)) {
                m.blocked.push((name, format!("its dependency `{}` could not be checked", edge.package)));
                continue;
            }
        }
        let compiled = node.check_generated().and_then(|()| {
            let mut closure = Closure::new();
            for edge in &node.edges {
                closure.extend(
                    checked[&edge.package]
                        .iter()
                        .map(|(name, lib)| (name.clone(), Rc::clone(lib))),
                );
            }
            let pkg = if name == root_name && node.manifest.library.is_none() && closure.is_empty() {
                check_snapshot(&node.directory, node.snapshot.clone(), &[])?
            } else {
                link(&node.directory, &node.snapshot, &node.manifest, &closure)?
            };
            Ok((pkg, closure))
        });
        let (mut pkg, mut closure) = match compiled {
            Ok(c) => c,
            Err(error) => match measure.as_deref_mut() {
                Some(m) => {
                    m.failures.push(error);
                    m.blocked.push((name, "it did not pass the ordinary checks reported above".into()));
                    continue;
                }
                None if report.is_empty() => return Err(error),
                None => return Err(report.merge(&rules, &name, error)),
            },
        };
        match measure.as_deref_mut() {
            Some(m) => {
                let findings = rules.check(&name, &node.manifest, &pkg);
                if node.manifest.strict_dependencies && !findings.is_empty() {
                    m.refused.push(name.clone());
                }
                m.findings.extend(findings);
                m.measured.push(name.clone());
            }
            None if node.manifest.strict_dependencies => {
                let findings = rules.check(&name, &node.manifest, &pkg);
                report.add(&rules, &name, &pkg.map, &findings);
            }
            None => {}
        }

        if name == root_name {
            if !report.is_empty() {
                return Err(report.into_error());
            }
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
            return Ok(Some(pkg));
        }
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
    match measure {
        Some(_) => Ok(None),
        None => unreachable!("the graph contains the requested root"),
    }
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
