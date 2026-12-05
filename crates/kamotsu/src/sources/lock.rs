//! Canonical source selection for a single rooted package. Manifest edges are recorded
//! verbatim and regenerated from independently rehashed source objects on every load.
use super::objects::{self, Pin};
use super::LOCK_FILE;
use crate::package::{graph, LoadError};
use makoto_base::{digest, Digest, DigestKind};
use serde::{Deserialize, Serialize};
use std::{collections::BTreeMap, fs, io, path::Path};

type Edges = BTreeMap<String, BTreeMap<String, graph::DependencyRequest>>;

#[derive(Clone, Debug, Serialize, Deserialize, Eq, PartialEq)]
#[serde(deny_unknown_fields)]
pub(crate) struct RegistrySelection {
    pub name: String,
    pub index_digest: Digest,
    pub root_requirement: String,
    pub versions: BTreeMap<String, String>,
}

impl RegistrySelection {
    fn check_range(&self, package: &str, requirement: &str) -> Result<(), String> {
        let version = self.versions.get(package).ok_or_else(|| {
            format!(
                "registry `{}` has no selected version for `{package}`",
                self.name
            )
        })?;
        if !ofuda::VersionRange::parse(requirement)?.matches(version) {
            return Err(format!(
                "{package} {version} does not satisfy `{requirement}` in registry `{}`",
                self.name
            ));
        }
        Ok(())
    }
}

#[derive(Clone, Debug, Serialize, Deserialize, Eq, PartialEq)]
#[serde(deny_unknown_fields)]
pub(crate) struct SourceLock {
    format: u32,
    pub root: String,
    pub packages: BTreeMap<String, Pin>,
    pub edges: Edges,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub registry: Option<RegistrySelection>,
}

impl SourceLock {
    pub(crate) fn new(
        root: &str,
        packages: BTreeMap<String, Pin>,
        edges: Edges,
        registry: Option<RegistrySelection>,
    ) -> Result<Self, String> {
        let lock = Self {
            format: if registry.is_some() { 2 } else { 1 },
            root: root.into(),
            packages,
            edges,
            registry,
        };
        lock.validate()?;
        Ok(lock)
    }

    pub fn resolve(
        root: &str,
        acquire: impl FnMut(&str) -> Result<(Pin, graph::Node), String>,
    ) -> Result<Self, String> {
        Self::resolve_with(root, None, acquire)
    }

    pub fn resolve_registry(
        root: &str,
        registry: RegistrySelection,
        acquire: impl FnMut(&str) -> Result<(Pin, graph::Node), String>,
    ) -> Result<Self, String> {
        Self::resolve_with(root, Some(&registry), acquire)
    }

    fn resolve_with(
        root: &str,
        registry: Option<&RegistrySelection>,
        acquire: impl FnMut(&str) -> Result<(Pin, graph::Node), String>,
    ) -> Result<Self, String> {
        if !ofuda::names::is_package_name(root) {
            return Err(format!("invalid root package name `{root}`"));
        }
        let graph = graph::pinned_graph(root, None, registry, acquire)
            .map_err(|e| e.diagnostics.render(&e.map))?;
        Ok(graph.source_lock.expect("a pinned graph has a source lock"))
    }

    pub fn bytes(&self) -> Result<Vec<u8>, String> {
        toml::to_string(self)
            .map(String::into_bytes)
            .map_err(|e| e.to_string())
    }

    pub fn digest(&self) -> Result<Digest, String> {
        Ok(digest(DigestKind::Source, &self.bytes()?))
    }

    pub fn parse(bytes: &[u8]) -> Result<Self, String> {
        let text = std::str::from_utf8(bytes).map_err(|e| format!("invalid {LOCK_FILE}: {e}"))?;
        let lock: Self = toml::from_str(text).map_err(|e| format!("invalid {LOCK_FILE}: {e}"))?;
        lock.validate()?;
        if bytes != lock.bytes()? {
            return Err(format!("{LOCK_FILE} is not canonical"));
        }
        Ok(lock)
    }

    fn validate(&self) -> Result<(), String> {
        match (self.format, &self.registry) {
            (1, None) => (),
            (2, Some(selection)) => {
                if !ofuda::names::is_package_name(&selection.name)
                    || selection.versions.keys().ne(self.packages.keys())
                    || selection
                        .versions
                        .values()
                        .any(|v| !ofuda::names::is_version(v))
                {
                    return Err(format!(
                        "{LOCK_FILE} requires a named registry and one exact version per package"
                    ));
                }
                selection.check_range(&self.root, &selection.root_requirement)?;
            }
            _ => {
                return Err(format!(
                    "unsupported source lock format {} or invalid registry fields",
                    self.format
                ))
            }
        }
        if !self.packages.contains_key(&self.root) || self.packages.keys().ne(self.edges.keys()) {
            return Err(format!(
                "{LOCK_FILE} must include the root pin and an edge table for each package"
            ));
        }
        for (name, pin) in &self.packages {
            pin.validate(name)?;
            for (target, requested) in &self.edges[name] {
                if !self.packages.contains_key(target) {
                    return Err(format!("{LOCK_FILE} has no pin for `{name} -> {target}`"));
                }
                if let graph::DependencyRequest::Registry(req) = requested {
                    let Some(selection) = &self.registry else {
                        return Err(format!(
                            "{LOCK_FILE} has a registry edge without a registry selection"
                        ));
                    };
                    if selection.name != req.registry {
                        return Err(format!(
                            "{name} requires {target} from registry `{}` but {LOCK_FILE} selects `{}`\n{}",
                            req.registry,
                            selection.name,
                            self.requests_for(target)
                        ));
                    }
                    selection
                        .check_range(target, &req.version)
                        .map_err(|e| format!("{name} -> {target}: {e}"))?;
                }
            }
        }
        Ok(())
    }

    /// Every recorded request for `target`, with its declaring manifest, requested
    /// registry and range or path, and a route from the root to the declarer.
    fn requests_for(&self, target: &str) -> String {
        let label = |name: &str| match self.registry.as_ref().and_then(|s| s.versions.get(name)) {
            Some(version) => format!("{name}@{version}"),
            None => name.to_owned(),
        };
        // Breadth first from the root: each reached package keeps its first parent.
        let mut parent: BTreeMap<&str, &str> = BTreeMap::from([(self.root.as_str(), "")]);
        let mut queue = std::collections::VecDeque::from([self.root.as_str()]);
        while let Some(name) = queue.pop_front() {
            for child in self.edges.get(name).into_iter().flat_map(BTreeMap::keys) {
                if !parent.contains_key(child.as_str()) {
                    parent.insert(child.as_str(), name);
                    queue.push_back(child.as_str());
                }
            }
        }
        let route = |start: &str| {
            let mut hops = Vec::new();
            let mut name = parent.get_key_value(start).map(|(name, _)| *name);
            while let Some(current) = name.filter(|n| !n.is_empty()) {
                hops.push(label(current));
                name = parent.get(current).copied();
            }
            if hops.is_empty() {
                hops.push(label(start));
            }
            hops.reverse();
            hops.join(" -> ")
        };
        let mut lines: Vec<_> = self
            .edges
            .iter()
            .filter_map(|(from, deps)| Some((from, deps.get(target)?)))
            .map(|(from, request)| {
                let declaration = match request {
                    graph::DependencyRequest::Path(path) => format!("path {path:?}"),
                    graph::DependencyRequest::Registry(req) => {
                        format!("version {:?} from registry {:?}", req.version, req.registry)
                    }
                };
                format!(
                    "  {}: {from}/Kamotsu.toml [dependencies.{target}] requires {declaration}",
                    route(from)
                )
            })
            .collect();
        lines.sort();
        lines.join("\n")
    }

    pub fn read_optional(control: &Path) -> Result<Option<Self>, String> {
        optional_file(&control.join(LOCK_FILE))?
            .as_deref()
            .map(Self::parse)
            .transpose()
    }

    pub fn read(control: &Path) -> Result<Self, String> {
        Self::read_optional(control)?
            .ok_or_else(|| format!("missing {}", control.join(LOCK_FILE).display()))
    }

    pub fn graph(&self, store: &Path, control: &Path) -> Result<graph::Graph, String> {
        self.checked_graph(store, Some(control))
            .map_err(|e| e.diagnostics.render(&e.map))
    }

    pub(crate) fn checked_graph(
        &self,
        store: &Path,
        control: Option<&Path>,
    ) -> Result<graph::Graph, LoadError> {
        let mut proof_lock = match control {
            Some(dir) => optional_file(&dir.join("Kamotsu.lock")).map_err(LoadError::source)?,
            None => None,
        };
        let graph = graph::pinned_graph(&self.root, Some(store), self.registry.as_ref(), |name| {
            let pin = self
                .packages
                .get(name)
                .ok_or_else(|| format!("{LOCK_FILE} has no pin for `{name}`"))?;
            let mut node = objects::load(store, name, pin)?.node(name)?;
            if name == self.root {
                if let Some(bytes) = proof_lock.take() {
                    node.snapshot = node.snapshot.with_lock(bytes);
                }
            }
            Ok((pin.clone(), node))
        })?;
        let actual = graph.source_lock.as_ref().expect("pinned graph");
        if actual.packages.keys().ne(self.packages.keys()) {
            return Err(LoadError::source(format!(
                "{LOCK_FILE} contains packages unreachable from `{}`",
                self.root
            )));
        }
        for (name, expected) in &self.edges {
            if actual.edges.get(name) != Some(expected) {
                return Err(LoadError::source(format!(
                    "{LOCK_FILE} edges for `{name}` differ from its pinned Kamotsu.toml"
                )));
            }
        }
        Ok(graph)
    }
}

fn optional_file(path: &Path) -> Result<Option<Vec<u8>>, String> {
    match fs::symlink_metadata(path) {
        Ok(meta) if meta.is_file() => fs::read(path)
            .map(Some)
            .map_err(|e| format!("cannot read {}: {e}", path.display())),
        Ok(_) => Err(format!("expected a regular file at {}", path.display())),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(format!("cannot inspect {}: {e}", path.display())),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;

    fn package(name: &str, deps: &[(&str, &str)]) -> (Pin, graph::Node) {
        let declarations: String = deps
            .iter()
            .map(|(to, path)| format!("{to} = {{path = \"{path}\"}}\n"))
            .collect();
        package_declaring(name, &declarations)
    }

    fn package_declaring(name: &str, declarations: &str) -> (Pin, graph::Node) {
        let pin = Pin {
            url: format!("https://github.com/example/{name}.git"),
            revision: "1".repeat(40),
            sha256: "2".repeat(64),
        };
        let text = format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2027\"\n[toolchain]\nmakoto = \"0.1.0\"\n[library]\nmodules = [\"{name}\"]\n[dependencies]\n{declarations}");
        let files = [
            ("Kamotsu.toml".to_owned(), text.into_bytes()),
            (format!("src/{name}.mkt"), vec![]),
        ];
        let snapshot = ofuda::Snapshot::from_files(files, None).unwrap();
        let node = graph::Node::from_snapshot(Path::new(name), snapshot, |_| {
            Err("this fixture has no auxiliary inputs".into())
        })
        .unwrap();
        (pin, node)
    }

    #[test]
    fn lock_round_trip_records_every_diamond_edge_and_fetches_leaf_once() {
        let mut visited = BTreeSet::new();
        let lock = SourceLock::resolve("root", |name| {
            assert!(visited.insert(name.to_owned()), "fetched {name} twice");
            let deps: &[(&str, &str)] = match name {
                "root" => &[("a", "../a"), ("b", "../b")],
                "a" | "b" => &[("leaf", "../leaf")],
                "leaf" => &[],
                _ => panic!("unexpected {name}"),
            };
            Ok(package(name, deps))
        })
        .unwrap();
        assert_eq!(lock.packages.len(), 4);
        let request = graph::DependencyRequest::Path("../leaf".into());
        assert_eq!(lock.edges["a"]["leaf"], request);
        assert_eq!(lock.edges["b"]["leaf"], request);
        let bytes = lock.bytes().unwrap();
        assert_eq!(SourceLock::parse(&bytes).unwrap(), lock);
        let mut noncanonical = bytes;
        noncanonical.extend_from_slice(b"\n");
        assert!(SourceLock::parse(&noncanonical)
            .unwrap_err()
            .contains("canonical"));
    }

    #[test]
    fn registry_graph_validates_every_manifest_constraint_and_locked_version() {
        let selection = RegistrySelection {
            name: "example".into(),
            index_digest: digest(DigestKind::Source, b"index"),
            root_requirement: "^0.1".into(),
            versions: BTreeMap::from([("a".into(), "0.1.0".into()), ("b".into(), "0.1.0".into())]),
        };
        let acquire = |name: &str| {
            let dep = if name == "a" {
                "b = { registry = \"example\", version = \"^0.1\" }\n"
            } else {
                ""
            };
            Ok(package_declaring(name, dep))
        };
        let lock = SourceLock::resolve_registry("a", selection.clone(), acquire).unwrap();
        assert_eq!(lock.format, 2);
        assert_eq!(lock.registry.as_ref(), Some(&selection));
        assert_eq!(lock, SourceLock::parse(&lock.bytes().unwrap()).unwrap());
        assert!(SourceLock::resolve("a", acquire)
            .unwrap_err()
            .contains("fetch --index"));
        let mut other = selection.clone();
        other.name = "other".into();
        let error = SourceLock::resolve_registry("a", other, acquire).unwrap_err();
        assert!(
            error.contains("requires b from registry `example`"),
            "{error}"
        );
        let mut wrong = selection;
        wrong.versions.insert("b".into(), "0.1.1".into());
        let error = SourceLock::resolve_registry("a", wrong, acquire).unwrap_err();
        assert!(
            error.contains("pinned Kamotsu.toml declares 0.1.0"),
            "{error}"
        );

        let mut out_of_range = lock;
        let graph::DependencyRequest::Registry(req) = out_of_range
            .edges
            .get_mut("a")
            .unwrap()
            .get_mut("b")
            .unwrap()
        else {
            panic!("expected a registry edge")
        };
        req.version = "^2".into();
        let error = SourceLock::parse(&out_of_range.bytes().unwrap()).unwrap_err();
        assert!(
            error.contains("a -> b") && error.contains("0.1.0") && error.contains("^2"),
            "{error}"
        );
    }

    #[test]
    fn lock_requires_manifest_name_and_a_real_logical_destination() {
        let wrong_name = SourceLock::resolve("a", |_| Ok(package("b", &[]))).unwrap_err();
        assert!(wrong_name.contains("contains package `b`"), "{wrong_name}");
        for path in ["../c", "../../b", "b"] {
            let error = SourceLock::resolve("a", |name| {
                assert_eq!(name, "a", "should reject the edge before acquisition");
                Ok(package("a", &[("b", path)]))
            })
            .unwrap_err();
            assert!(error.contains("cannot resolve dependency `b`"), "{error}");
        }
        let cycle = SourceLock::resolve("a", |name| {
            let (other, path) = if name == "a" {
                ("b", "../b")
            } else {
                ("a", "../a")
            };
            Ok(package(name, &[(other, path)]))
        })
        .unwrap_err();
        assert!(cycle.contains("cycle"), "{cycle}");
    }
}
