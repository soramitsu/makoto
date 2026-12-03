//! Resolve relative path source libraries. Each package is read once and independently
//! type-checked with just its dependencies and its own capability grants. The final program
//! compiles the exact same source buffers, with flat, uniquely owned module names.

use super::*;
use makoto_base::{digest, DigestKind};
use std::rc::Rc;

struct Library {
    root: PathBuf,
    sources: Snapshot,
    dependency: Dependency,
    modules: BTreeSet<String>,
}

type Closure = BTreeMap<String, Rc<Library>>;

fn reject(message: impl Into<String>) -> LoadError {
    LoadError {
        diagnostics: crate::prove::one(codes::SOURCE, message),
        map: SourceMap::new(),
    }
}

fn without_map(diagnostics: Diagnostics) -> LoadError {
    LoadError {
        diagnostics,
        map: SourceMap::new(),
    }
}

fn read_manifest(snapshot: &Snapshot) -> Result<Manifest, LoadError> {
    let mut map = SourceMap::new();
    let mut errors = Diagnostics::new();
    let Some((text, id)) = decode(snapshot, "Kamotsu.toml", &mut map, &mut errors) else {
        return Err(LoadError {
            diagnostics: errors,
            map,
        });
    };
    ofuda::parse_manifest(&text, id).map_err(|diagnostics| LoadError { diagnostics, map })
}

#[derive(Default)]
struct Resolver {
    active: BTreeSet<PathBuf>,
    loaded: BTreeMap<PathBuf, Closure>,
}

impl Resolver {
    fn resolve(
        &mut self,
        root: &Path,
        expected: Option<&str>,
    ) -> Result<(Package, Closure), LoadError> {
        if !self.active.insert(root.to_owned()) {
            return Err(reject(format!(
                "local dependency cycle at {}",
                root.display()
            )));
        }
        let snapshot = ofuda::scan(root).map_err(without_map)?;
        let manifest = read_manifest(&snapshot)?;
        if let Some(expected) = expected {
            if expected != manifest.name || manifest.library.is_none() {
                return Err(reject(format!(
                    "dependency `{expected}` requires a [library] package with that name at {}",
                    root.display()
                )));
            }
        }
        let mut closure = Closure::new();
        for (name, relative) in &manifest.dependencies {
            let path = root.join(relative).canonicalize().map_err(|e| {
                reject(format!(
                    "cannot resolve dependency `{name}` at {relative}: {e}"
                ))
            })?;
            if !self.loaded.contains_key(&path) {
                let (_, libraries) = self.resolve(&path, Some(name))?;
                self.loaded.insert(path.clone(), libraries);
            }
            let dependencies = &self.loaded[&path];
            if dependencies.get(name).is_none_or(|lib| lib.root != path) {
                return Err(reject(format!(
                    "dependency key `{name}` does not match the package at {}",
                    path.display()
                )));
            }
            for (dep, lib) in dependencies {
                if let Some(previous) = closure.insert(dep.clone(), Rc::clone(lib)) {
                    if previous.root != lib.root {
                        return Err(reject(format!(
                            "dependency `{dep}` resolved to two different directories"
                        )));
                    }
                }
            }
        }
        if closure.contains_key(&manifest.name) {
            return Err(reject(format!(
                "package name `{}` is already used by a dependency",
                manifest.name
            )));
        }
        let pkg = if manifest.library.is_none() && closure.is_empty() {
            check_snapshot(root, snapshot, &[])?
        } else {
            let pkg = link(root, &snapshot, &manifest, &closure)?;
            if let Some(modules) = manifest.library {
                closure.insert(
                    manifest.name,
                    Rc::new(Library {
                        root: root.to_owned(),
                        sources: snapshot,
                        dependency: Dependency {
                            tree: pkg.inventory.tree,
                            policy: pkg.policy(),
                            modules: pkg.modules.iter().cloned().collect(),
                            capabilities: pkg.capabilities(),
                        },
                        modules,
                    }),
                );
            }
            pkg
        };
        self.active.remove(root);
        Ok((pkg, closure))
    }
}

pub(super) fn load(root: &Path) -> Result<Package, LoadError> {
    let root = root
        .canonicalize()
        .map_err(|e| reject(format!("cannot open package {}: {e}", root.display())))?;
    Resolver::default().resolve(&root, None).map(|(pkg, _)| pkg)
}

fn source_module(path: &str) -> Option<&str> {
    if let Some(file) = path.strip_prefix("src/") {
        return file.split('.').next();
    }
    path.strip_prefix("proofs/")?.split('/').next()
}

fn link(
    root: &Path,
    own: &Snapshot,
    manifest: &Manifest,
    libraries: &Closure,
) -> Result<Package, LoadError> {
    let mut owners = BTreeMap::new();
    let mut sources = Vec::new();
    let mut borrowed_scripts = BTreeSet::new();
    let mut records = Vec::new();
    for (name, lib) in libraries {
        for module in &lib.modules {
            if let Some(previous) = owners.insert(module.clone(), name.as_str()) {
                return Err(reject(format!(
                    "module `{module}` is owned by both `{name}` and `{previous}`"
                )));
            }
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
    let mut linked = owners.keys().cloned().collect::<Vec<_>>();
    for path in own.paths() {
        if let Some(module) = source_module(path) {
            if let Some(dep) = owners.get(module) {
                return Err(reject(format!(
                    "local `{path}` shadows module `{module}` owned by dependency `{dep}`"
                )));
            }
            if let Some(modules) = &manifest.library {
                if !modules.contains(module) {
                    return Err(reject(format!(
                        "source library `{}` does not declare module `{module}` from `{path}`",
                        manifest.name
                    )));
                }
            }
        }
        sources.push((
            path.to_owned(),
            own.get(path).expect("snapshot path").to_vec(),
        ));
    }
    if let Some(modules) = &manifest.library {
        for m in modules {
            if own.get(&format!("src/{m}.mkt")).is_none() {
                return Err(reject(format!(
                    "source library `{}` is missing src/{m}.mkt",
                    manifest.name
                )));
            }
        }
        linked.extend(modules.iter().cloned());
        sources.push(("src/main.mkt".into(), b"fn main() {}\n".to_vec()));
    }
    let merged =
        Snapshot::from_files(sources, own.lock().map(<[u8]>::to_vec)).map_err(without_map)?;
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
