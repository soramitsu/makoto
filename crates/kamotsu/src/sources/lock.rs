//! Canonical source selection for a single rooted package. Manifest edges are recorded
//! as decoded source requests and checked against captured manifests on every load.
use super::objects::{self, Pin};
use super::LOCK_FILE;
use crate::package::{graph, LoadError};
use makoto_base::{digest, Digest, DigestKind};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::{fs, io, path::Path};

type Edges = BTreeMap<String, BTreeMap<String, graph::DependencyRequest>>;

#[derive(Clone, Debug, Serialize, Deserialize, Eq, PartialEq)]
#[serde(deny_unknown_fields)]
pub(crate) struct RegistrySelection {
    pub name: String,
    pub index_digest: Digest,
    #[serde(default, skip_serializing_if = "String::is_empty")]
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
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub editable: Vec<String>,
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
            editable: Vec::new(),
            packages,
            edges,
            registry,
        };
        lock.validate()?;
        Ok(lock)
    }

    pub(crate) fn new_editable(
        root: &str,
        editable: Vec<String>,
        packages: BTreeMap<String, Pin>,
        edges: Edges,
        registry: RegistrySelection,
    ) -> Result<Self, String> {
        let lock = Self {
            format: 3,
            root: root.into(),
            editable,
            packages,
            edges,
            registry: Some(registry),
        };
        lock.validate()?;
        Ok(lock)
    }

    pub(crate) fn is_editable(&self) -> bool {
        self.format == 3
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
        if self.is_editable() {
            return self.editable_bytes().map_err(|e| e.to_string());
        }
        toml::to_string(self)
            .map(String::into_bytes)
            .map_err(|e| e.to_string())
    }

    /// Format 3 gives every declarer an explicit table, including packages with
    /// no edges. Each request occupies one entry in that table.
    fn editable_bytes(&self) -> Result<Vec<u8>, toml::ser::Error> {
        #[derive(Serialize)]
        struct Header<'a> {
            format: u32,
            root: &'a str,
            editable: &'a [String],
            packages: &'a BTreeMap<String, Pin>,
        }

        let mut text = toml::to_string(&Header {
            format: self.format,
            root: &self.root,
            editable: &self.editable,
            packages: &self.packages,
        })?;
        for (name, requests) in &self.edges {
            // Validation restricts package names to bare TOML keys.
            text.push_str(&format!("\n[edges.{name}]\n"));
            for (target, request) in requests {
                text.push_str(target);
                text.push_str(" = ");
                request.serialize(toml::ser::ValueSerializer::new(&mut text))?;
                text.push('\n');
            }
        }
        text.push('\n');
        let registry = self.registry.as_ref().expect("validated format 3 registry");
        text.push_str(&toml::to_string(&BTreeMap::from([("registry", registry)]))?);
        Ok(text.into_bytes())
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
            (1, None) if self.editable.is_empty() => (),
            (2 | 3, Some(selection)) => {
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
                if self.is_editable() {
                    if !selection.root_requirement.is_empty() {
                        return Err(format!("{LOCK_FILE} format 3 has no root_requirement"));
                    }
                } else {
                    if !self.editable.is_empty() {
                        return Err(format!("{LOCK_FILE} format 2 cannot contain editable packages"));
                    }
                    selection.check_range(&self.root, &selection.root_requirement)?;
                }
            }
            _ => {
                return Err(format!(
                    "unsupported source lock format {} or invalid registry fields",
                    self.format
                ))
            }
        }
        if self.is_editable() {
            if self.editable.binary_search(&self.root).is_err()
                || self.editable.windows(2).any(|pair| pair[0] >= pair[1])
                || self.editable.iter().any(|name| !ofuda::names::is_package_name(name)
                    || self.packages.contains_key(name))
            {
                return Err(format!("{LOCK_FILE} requires sorted unique editable names including the root, disjoint from its pins"));
            }
            if self.edges.len() != self.editable.len() + self.packages.len()
                || self.editable.iter().chain(self.packages.keys()).any(|n| !self.edges.contains_key(n))
            {
                return Err(format!("{LOCK_FILE} requires one edge table per editable and pinned package"));
            }
        } else if !self.packages.contains_key(&self.root) || self.packages.keys().ne(self.edges.keys()) {
            return Err(format!(
                "{LOCK_FILE} must include the root pin and an edge table for each package"
            ));
        }
        for (name, pin) in &self.packages {
            pin.validate(name)?;
        }
        for (name, edges) in &self.edges {
            for (target, requested) in edges {
                if self.is_editable() && matches!(requested, graph::DependencyRequest::Path(_)) {
                    if !self.edges.contains_key(target)
                        || self.packages.contains_key(name) != self.packages.contains_key(target)
                    {
                        return Err(format!("{LOCK_FILE} has invalid path edge `{name} -> {target}` across source closures or to an absent package"));
                    }
                } else if !self.packages.contains_key(target) {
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
        if self.is_editable() {
            // Reject surplus records before a replaying fetch acquires their objects.
            let mut reached = BTreeSet::new();
            let mut pending = vec![&self.root];
            while let Some(name) = pending.pop() {
                if reached.insert(name) {
                    pending.extend(self.edges[name].keys());
                }
            }
            if let Some(name) = self.edges.keys().find(|name| !reached.contains(name)) {
                return Err(format!("{LOCK_FILE} contains package `{name}` unreachable from `{}`", self.root));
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

    pub(crate) fn check_layout(&self, control: &Path) -> Result<(), String> {
        let path = control.join("Kamotsu.toml");
        match fs::symlink_metadata(&path) {
            Ok(_) if !self.is_editable() => Err(format!(
                "ambiguous package directory: {} is beside a format {} {LOCK_FILE}",
                path.display(), self.format
            )),
            Ok(meta) if meta.is_file() => Ok(()),
            Ok(_) => Err(format!("expected a regular file at {}", path.display())),
            Err(e) if e.kind() == io::ErrorKind::NotFound => {
                if self.is_editable() {
                    Err(format!("format 3 {LOCK_FILE} requires an editable {}", path.display()))
                } else {
                    Ok(())
                }
            }
            Err(e) => Err(format!("cannot inspect {}: {e}", path.display())),
        }
    }

    pub fn read_optional(control: &Path) -> Result<Option<Self>, String> {
        let lock = Self::read_at(control)?;
        if let Some(lock) = &lock {
            lock.check_layout(control)?;
        }
        Ok(lock)
    }

    pub(crate) fn read_at(control: &Path) -> Result<Option<Self>, String> {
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
        if self.is_editable() {
            let directory = control.ok_or_else(|| LoadError::source("format 3 requires an editable root directory"))?;
            return graph::mixed_graph(self, store, directory);
        }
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

    /// [`Self::checked_graph`] of a pinned lock (format 1 or 2) whose root proof lock is
    /// given as bytes instead of read from a control directory: `test --bounds` gives every
    /// case the bytes it captured once.
    pub(crate) fn checked_pinned_graph(
        &self,
        store: &Path,
        proof_lock: Option<&[u8]>,
    ) -> Result<graph::Graph, LoadError> {
        if self.is_editable() {
            return Err(LoadError::source("format 3 requires an editable root directory"));
        }
        let mut graph = self.checked_graph(store, None)?;
        if let Some(bytes) = proof_lock {
            let root = graph.nodes.get_mut(&self.root).expect("a pinned graph holds its root");
            root.snapshot = root.snapshot.clone().with_lock(bytes.to_vec());
        }
        Ok(graph)
    }
}

fn optional_file(path: &Path) -> Result<Option<Vec<u8>>, String> {
    match fs::symlink_metadata(path) {
        Ok(meta) if meta.is_file() => objects::open_input(path)
            .and_then(|file| ofuda::inventory::read_regular(&file))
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
