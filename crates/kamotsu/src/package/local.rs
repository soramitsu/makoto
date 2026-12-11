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
    let mut carried: Option<Rc<Library>> = None;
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
            if node.manifest.language.is_02() {
                link_std(crate::compiler::STD_FILES, &name, &node.edges, &mut closure, &mut carried)?;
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

/// [0.2] Link the `std` the toolchain carries into a 0.2.0 package's closure, like a path
/// dependency named `std` (ch. 05 §11.4). It is checked once per graph, as a library with no
/// dependencies, and verified with each program that links it. A 0.2.0 package cannot depend
/// on another package named `std`. Nothing changes while the toolchain carries no `std`
/// (`files`, normally [`crate::compiler::STD_FILES`], is empty).
fn link_std(
    files: &[(&str, &[u8])],
    name: &str,
    edges: &[graph::Edge],
    closure: &mut Closure,
    carried: &mut Option<Rc<Library>>,
) -> Result<(), LoadError> {
    use crate::compiler::STD_NAME;
    let reserved = || {
        LoadError::source(format!(
            "`{name}` is a 0.2.0 package and links a package named `{STD_NAME}` from its dependencies; \
             in 0.2.0 `{STD_NAME}` is the library the toolchain carries"
        ))
    };
    if edges.iter().any(|e| e.package == STD_NAME) {
        return Err(reserved());
    }
    if carried.is_none() {
        let Some(snapshot) = crate::compiler::std_snapshot(files) else { return Ok(()) };
        let snapshot = snapshot?;
        let text = String::from_utf8_lossy(snapshot.get("Kamotsu.toml").expect("the carried manifest")).into_owned();
        let manifest = ofuda::parse_manifest(&text, makoto_base::FileId(0)).map_err(LoadError::without_map)?;
        let pkg = link(Path::new("<toolchain>/std"), &snapshot, &manifest, &Closure::new())?;
        *carried = Some(Rc::new(Library {
            dependency: Dependency {
                tree: pkg.inventory.tree,
                policy: pkg.policy(),
                modules: pkg.modules.iter().cloned().collect(),
                capabilities: pkg.capabilities(),
            },
            modules: manifest.library.clone().expect("the carried std is a library"),
            sources: snapshot,
        }));
    }
    let lib = carried.as_ref().expect("checked above");
    match closure.get(STD_NAME) {
        Some(existing) if !Rc::ptr_eq(existing, lib) => Err(reserved()),
        _ => {
            closure.insert(STD_NAME.to_owned(), Rc::clone(lib));
            Ok(())
        }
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

#[cfg(test)]
mod std_link_tests {
    use super::*;

    const CMP: &[(&str, &[u8])] = &[("cmp.mkt", b"pub fn max(a: u64, b: u64) -> u64 {\n    if a < b {\n        b\n    } else {\n        a\n    }\n}\n")];

    fn edge(package: &str) -> graph::Edge {
        graph::Edge { package: package.into(), requested: graph::DependencyRequest::Path("../x".into()), line: 1, column: 1 }
    }

    fn messages(e: LoadError) -> String {
        e.diagnostics.iter().map(|d| d.message.clone()).collect::<Vec<_>>().join("\n")
    }

    #[test]
    fn a_02_package_links_the_carried_std_once() {
        let (mut closure, mut carried) = (Closure::new(), None);
        // No carried std: nothing is linked.
        link_std(&[], "app", &[], &mut closure, &mut carried).unwrap();
        assert!(closure.is_empty() && carried.is_none());
        link_std(CMP, "app", &[], &mut closure, &mut carried).unwrap_or_else(|e| panic!("{}", messages(e)));
        let std = &closure[crate::compiler::STD_NAME];
        assert_eq!(std.modules, BTreeSet::from(["cmp".to_string()]));
        assert!(std.sources.get("Kamotsu.toml").is_some() && std.sources.get("src/cmp.mkt").is_some());
        assert_eq!(std.dependency.modules, BTreeSet::from(["cmp".to_string()]));
        // Checked once: a second package shares the same library.
        let mut other = Closure::new();
        link_std(CMP, "lib", &[], &mut other, &mut carried).unwrap();
        assert!(Rc::ptr_eq(&other[crate::compiler::STD_NAME], &closure[crate::compiler::STD_NAME]));
        // A dependency's closure that already holds the carried std is fine.
        link_std(CMP, "app", &[], &mut other, &mut carried).unwrap();
    }

    #[test]
    fn a_02_package_cannot_link_another_package_named_std() {
        let (mut closure, mut carried) = (Closure::new(), None);
        let e = link_std(&[], "app", &[edge("std")], &mut closure, &mut carried).unwrap_err();
        assert!(messages(e).contains("the library the toolchain carries"));
        // A different `std` reached through a dependency's closure.
        let mut theirs = Closure::new();
        let mut unrelated = None;
        link_std(CMP, "dep", &[], &mut theirs, &mut unrelated).unwrap();
        let mut closure: Closure = theirs.clone();
        let e = link_std(CMP, "app", &[edge("dep")], &mut closure, &mut carried).unwrap_err();
        assert!(messages(e).contains("links a package named `std`"));
    }
}
