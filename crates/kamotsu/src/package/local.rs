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
    language: ofuda::Language,
    modules: BTreeSet<String>,
}

type Closure = BTreeMap<String, Rc<Library>>;

/// Select one immutable set of carried modules for the whole source graph.
/// Scan token paths so a comment or literal cannot introduce a dependency.
/// The checker still resolves each use and verifies all selected sources.
pub(super) fn carried_sources(graph: &graph::Graph) -> Vec<(&'static str, &'static [u8])> {
    let sources = graph.nodes.values().filter(|n| n.manifest.language.is_02()).flat_map(|n| {
        n.snapshot.paths().filter(|p| p.starts_with("src/") && p.ends_with(".mkt"))
            .filter_map(|path| n.snapshot.get(path))
    });
    select_std(crate::compiler::STD_FILES, sources)
}

fn select_std<'a, 'b>(
    files: &[(&'a str, &'a [u8])],
    sources: impl IntoIterator<Item = &'b [u8]>,
) -> Vec<(&'a str, &'a [u8])> {
    use makoto_syntax::lexer::{lex, Punct, TokenKind};
    fn imports(bytes: &[u8], names: &mut BTreeSet<String>) {
        let Ok(text) = std::str::from_utf8(bytes) else { return };
        if !text.contains("std") && !text.contains("derive") {
            return;
        }
        let lexed = lex(makoto_base::FileId(0), text);
        // Structural derives expand to impls of compiler-provided traits.
        // Select cmp only for real attributes, never a comment or string.
        for (i, start) in lexed.tokens.windows(4).enumerate() {
            if matches!((&start[0].kind, &start[1].kind, &start[2].kind, &start[3].kind),
                (TokenKind::Punct(Punct::Hash), TokenKind::Punct(Punct::LBracket),
                    TokenKind::Ident(name), TokenKind::Punct(Punct::LParen)) if name == "derive")
                && lexed.tokens[i + 4..].iter().take_while(|t| !matches!(t.kind, TokenKind::Punct(Punct::RParen)))
                    .any(|t| matches!(&t.kind, TokenKind::Ident(name) if matches!(name.as_str(), "Eq" | "Clone")))
            {
                names.insert("cmp".into());
            }
        }
        for (i, path) in lexed.tokens.windows(3).enumerate() {
            if !matches!((&path[0].kind, &path[1].kind),
                (TokenKind::Ident(root), TokenKind::Punct(Punct::ColonColon)) if root == "std")
            {
                continue;
            }
            match &path[2].kind {
                TokenKind::Ident(module) => {
                    names.insert(module.clone());
                }
                // `use std::{cmp, task};` selects two modules. A group of items
                // under one module (`std::cmp::{…}`) uses the ordinary arm above.
                TokenKind::Punct(Punct::LBrace) => {
                    for token in &lexed.tokens[i + 3..] {
                        match &token.kind {
                            TokenKind::Ident(module) => { names.insert(module.clone()); }
                            TokenKind::Punct(Punct::Comma) => {}
                            _ => break,
                        }
                    }
                }
                _ => {}
            }
        }
    }
    let mut names = BTreeSet::new();
    for source in sources {
        imports(source, &mut names);
    }
    let mut selected = BTreeSet::new();
    while let Some(module) = names.pop_first() {
        if module == "intrinsics" || !selected.insert(module.clone()) {
            continue;
        }
        for &(name, contents) in files {
            if name.split('.').next() == Some(module.as_str()) {
                imports(contents, &mut names);
            }
        }
    }
    files.iter().copied().filter(|(name, _)| {
        name.split('.').next().is_some_and(|module| selected.contains(module))
    }).collect()
}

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
    let std_files = carried_sources(&graph);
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
                link_std(&std_files, &name, &node.edges, &mut closure, &mut carried)?;
            }
            let pkg = if name == root_name && node.manifest.library.is_none() && closure.is_empty() {
                check_snapshot(&node.directory, node.snapshot.clone(), &[], &BTreeSet::new(), &BTreeSet::new(), &BTreeSet::new())?
            } else {
                link(&node.directory, &node.snapshot, &node.manifest, &closure, false)?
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
            language: node.manifest.language,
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
        let Some(snapshot) = crate::compiler::std_snapshot(files) else {
            return if closure.contains_key(STD_NAME) { Err(reserved()) } else { Ok(()) };
        };
        let snapshot = snapshot?;
        let text = String::from_utf8_lossy(snapshot.get("Kamotsu.toml").expect("the carried manifest")).into_owned();
        let manifest = ofuda::parse_manifest(&text, makoto_base::FileId(0)).map_err(LoadError::without_map)?;
        let pkg = link(Path::new("<toolchain>/std"), &snapshot, &manifest, &Closure::new(), true)?;
        *carried = Some(Rc::new(Library {
            language: manifest.language,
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
    compiling_std: bool,
) -> Result<Package, LoadError> {
    // link_std authenticated the identity in the closure, even when a 0.1
    // dependency had already introduced a library called `std`. Keep companions
    // from another package from attaching to a toolchain-owned implementation.
    let empty = BTreeSet::new();
    let std_modules = if compiling_std {
        manifest.library.as_ref().expect("the toolchain library has a module list")
    } else if manifest.language.is_02() {
        libraries.get(crate::compiler::STD_NAME).map(|lib| &lib.modules).unwrap_or(&empty)
    } else {
        &empty
    };
    if !compiling_std && !std_modules.is_empty() {
        let other = libraries.iter().filter(|(name, _)| *name != crate::compiler::STD_NAME).map(|(_, lib)| &lib.sources);
        for source in std::iter::once(own).chain(other) {
            for path in source.paths() {
                if let Some(module) = source_module(path).filter(|m| std_modules.contains(*m)) {
                    return Err(LoadError::source(format!("`{path}` conflicts with the toolchain library module `std::{module}`")));
                }
            }
        }
    }
    let mut linked = BTreeSet::new();
    let mut legacy_modules = BTreeSet::new();
    let mut sources = Vec::new();
    let mut borrowed_scripts = BTreeSet::new();
    let mut records = Vec::new();
    for (name, lib) in libraries {
        linked.extend(lib.modules.iter().cloned());
        // Use only the modules owned by this manifest, not the transitive
        // list in its dependency record. Each owner was checked above.
        if manifest.language.is_02() && !lib.language.is_02() {
            legacy_modules.extend(lib.modules.iter().cloned());
        }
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
    // The graph links one `std` (`carried_sources`), which can hold modules that only a
    // sibling dependency imports; a package is charged only for the `std` functions it
    // reaches (D-207). `std` itself is charged for all of its own functions.
    let carried = if compiling_std { &empty } else { std_modules };
    let mut pkg = check_snapshot(root, merged, &linked, std_modules, &legacy_modules, carried)?;
    // The linked namespace has unique module names. Enforce ownership from
    // the source closure, including impls with no methods or only proof items.
    let owner = |module: &str| libraries.iter().find_map(|(name, lib)| {
        lib.modules.contains(module).then_some(name.as_str())
    }).unwrap_or(manifest.name.as_str());
    for imp in &pkg.front.references.implementations {
        let package = owner(&imp.module);
        if package != owner(&imp.type_module) && imp.trait_module.as_deref().is_none_or(|m| package != owner(m)) {
            let mut diagnostics = Diagnostics::new();
            diagnostics.push(Diagnostic::error(
                makoto_front::codes::ORPHAN_IMPL, imp.span,
                format!("an impl in `{package}` must own the type or implement a trait defined in `{package}`"),
            ));
            return Err(LoadError { diagnostics, map: pkg.map });
        }
    }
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

    #[test]
    fn grouped_imports_select_only_named_std_modules() {
        let files: &[(&str, &[u8])] = &[("env.mkt", b""), ("cmp.mkt", b""), ("other.mkt", b"")];
        assert_eq!(select_std(files, [b"use std::{env, /* other */ cmp,};".as_slice()]), files[..2]);
        assert_eq!(select_std(files, [b"use std::cmp::{env, other};".as_slice()]), files[1..2]);
        assert!(select_std(files, [b"// use std::{env, cmp};".as_slice()]).is_empty());
    }

    #[test]
    fn std_selection_follows_qualified_paths_with_companions_and_cycles() {
        let files: &[(&str, &[u8])] = &[
            ("env.mkt", b"use std::bytes;"), ("env.spec.mkt", b""),
            ("bytes.mkt", b"use std::env;"), ("unused.mkt", b""),
            ("intrinsics.spec.mkt", b""),
        ];
        let roots: &[&[u8]] = &[b"use std /* comment */ :: env;", b"std::env::snapshot()"];
        for &root in roots {
            assert_eq!(select_std(files, [root]), files[..3]);
        }
        let inert = br#"// use std::env;
            fn main() { let s = b"std::unused"; } /* std::env */"#;
        assert!(select_std(files, [inert.as_slice()]).is_empty());
        assert!(select_std(files, [b"use std::intrinsics;".as_slice()]).is_empty());
    }

    #[test]
    fn carried_collections_link_the_checked_string_owner() {
        let source = b"use std::collections::HashMap;";
        let files = select_std(crate::compiler::STD_FILES, [source.as_slice()]);
        let paths: Vec<_> = files.iter().map(|(name, _)| *name).collect();
        assert_eq!(paths, ["collections.mkt", "collections.proof.mkt", "collections.spec.mkt", "string.mkt", "string.proof.mkt", "string.spec.mkt"]);
        let mut closure = Closure::new();
        link_std(&files, "app", &[], &mut closure, &mut None).unwrap_or_else(|e| panic!("{}", messages(e)));
        let modules = &closure[crate::compiler::STD_NAME].modules;
        assert_eq!(modules, &["collections".to_owned(), "string".to_owned()].into());
    }

    #[test]
    fn comparison_derives_select_the_checked_library() {
        let files: &[(&str, &[u8])] = &[("cmp.mkt", b""), ("cmp.spec.mkt", b"")];
        for root in ["#[derive(Copy, Clone, Eq)]", "#[derive(Eq)]", "#[derive(Clone)]"] {
            assert_eq!(select_std(files, [root.as_bytes()]), files);
        }
        for inert in ["#[derive(Copy)]", "// #[derive(Clone)]", r##"let name = "#[derive(Eq)]";"##] {
            assert!(select_std(files, [inert.as_bytes()]).is_empty());
        }
    }

    const CMP: &[(&str, &[u8])] = &[("cmp.mkt", b"pub fn max(a: u64, b: u64) -> u64 {\n    if a < b {\n        b\n    } else {\n        a\n    }\n}\n")];

    fn edge(package: &str) -> graph::Edge {
        graph::Edge { package: package.into(), requested: graph::DependencyRequest::Path("../x".into()), line: 1, column: 1 }
    }

    fn messages(e: LoadError) -> String {
        e.diagnostics.iter().map(|d| d.message.clone()).collect::<Vec<_>>().join("\n")
    }

    fn consumer(main: &str, extra: &[(&str, &[u8])], libraries: &Closure) -> Result<Package, LoadError> {
        let manifest = "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2027\"\n\n[toolchain]\nmakoto = \"0.2.0\"\nproof_profile = \"makoto-linear/4\"\n";
        let mut files = vec![("Kamotsu.toml".into(), manifest.as_bytes().to_vec()), ("src/main.mkt".into(), main.as_bytes().to_vec())];
        files.extend(extra.iter().map(|(name, contents)| (name.to_string(), contents.to_vec())));
        let snapshot = Snapshot::from_files(files, None).unwrap();
        let manifest = ofuda::parse_manifest(manifest, makoto_base::FileId(0)).unwrap();
        link(Path::new("<test>/app"), &snapshot, &manifest, libraries, false)
    }

    #[test]
    fn trait_impl_requires_ownership_of_the_trait_or_the_type() {
        let mut closure = Closure::new();
        let sources: &[(&str, &[u8])] = &[("cmp.mkt", b"pub trait Marker {}
pub struct Key { pub x: u8 }
")];
        link_std(sources, "app", &[], &mut closure, &mut None).unwrap_or_else(|e| panic!("{}", messages(e)));
        let code = "use std::cmp::Marker; use std::cmp::Key; impl Marker for Key {} fn main() {}";
        let error = consumer(code, &[], &closure).err().expect("orphan implementation accepted");
        assert!(error.diagnostics.iter().any(|d| d.code == makoto_front::codes::ORPHAN_IMPL));
        for code in [
            "use std::cmp::Marker; struct Key { x: u8 } impl Marker for Key {} fn main() {}",
            "use std::cmp::Key; trait Marker {} impl Marker for Key {} fn main() {}",
        ] {
            consumer(code, &[], &closure).unwrap_or_else(|e| panic!("{}", messages(e)));
        }
    }

    #[test]
    fn qualified_paths_share_the_checked_modules_and_preserve_visibility() {
        let (mut closure, mut carried) = (Closure::new(), None);
        let sources: &[(&str, &[u8])] = &[
            CMP[0],
            ("cmp.spec.mkt", b"pub type Word = u64;\nconst PRIVATE: u8 = 1;\n"),
        ];
        link_std(sources, "app", &[], &mut closure, &mut carried).unwrap_or_else(|e| panic!("{}", messages(e)));
        let app = consumer(
            "use std::cmp; use std::cmp::max; fn main() { let x: std::cmp::Word = max(1, 2); let y = std::cmp::max(3, x); let z = cmp::max(x, y); }",
            &[("src/main.spec.mkt", b"use std::cmp::Word;")],
            &closure,
        ).unwrap_or_else(|e| panic!("{}", messages(e)));
        assert_eq!(app.modules, ["cmp"]);
        assert_eq!(app.front.interfaces[0].uses, ["cmp"]);
        assert_eq!(app.program().fns.iter().filter(|f| f.name.name == "max").count(), 1);
        consumer(
            "use std::cmp::{Word, max}; fn main() { let x: Word = max(1, 2); }",
            &[],
            &closure,
        ).unwrap_or_else(|e| panic!("{}", messages(e)));
        let err = consumer("use std::cmp; use std::cmp; fn main() {}", &[], &closure).err().expect("duplicate import was accepted");
        assert!(messages(err).contains("already defined or imported"));
        for main in ["use std::cmp::PRIVATE; fn main() {}", "fn main() -> u8 { std::cmp::PRIVATE }"] {
            let err = consumer(main, &[], &closure).err().expect("private item was accessible");
            assert!(messages(err).contains("private"));
        }
        let err = consumer("fn main() {}", &[("src/cmp.proof.mkt", b"")], &closure).err().expect("toolchain file accepted a companion");
        assert!(messages(err).contains("std::cmp"));
    }

    #[test]
    fn package_modules_cannot_impersonate_the_standard_library() {
        let fake: &[(&str, &[u8])] = &[("src/cmp.mkt", CMP[0].1)];
        for main in ["mod cmp; use std::cmp::max; fn main() {}", "mod cmp; fn main() { let x = std::cmp::max(1, 2); }"] {
            let err = consumer(main, fake, &Closure::new()).err().expect("a local module was resolved under std");
            assert!(messages(err).contains("std::cmp"));
        }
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
        let e = link_std(&[], "app", &[edge("dep")], &mut closure, &mut carried).unwrap_err();
        assert!(messages(e).contains("links a package named `std`"));
        let e = link_std(CMP, "app", &[edge("dep")], &mut closure, &mut carried).unwrap_err();
        assert!(messages(e).contains("links a package named `std`"));
    }
}
