//! Canonical source selection for a single rooted package. Manifest edges are recorded
//! verbatim and regenerated from independently rehashed source objects on every load.
use super::objects::{self, Pin};
use super::LOCK_FILE;
use crate::package::{graph, LoadError};
use makoto_base::{digest, Digest, DigestKind};
use serde::{Deserialize, Serialize};
use std::{collections::BTreeMap, fs, io, path::Path};

type Edges = BTreeMap<String, BTreeMap<String, String>>;

#[derive(Clone, Debug, Serialize, Deserialize, Eq, PartialEq)]
#[serde(deny_unknown_fields)]
pub(crate) struct SourceLock {
    format: u32,
    pub root: String,
    pub packages: BTreeMap<String, Pin>,
    pub edges: Edges,
}

impl SourceLock {
    pub(crate) fn new(root: &str, packages: BTreeMap<String, Pin>, edges: Edges) -> Self {
        Self {
            format: 1,
            root: root.into(),
            packages,
            edges,
        }
    }

    pub fn resolve(
        root: &str,
        acquire: impl FnMut(&str) -> Result<(Pin, graph::Node), String>,
    ) -> Result<Self, String> {
        if !ofuda::names::is_package_name(root) {
            return Err(format!("invalid root package name `{root}`"));
        }
        let graph =
            graph::pinned_graph(root, None, acquire).map_err(|e| e.diagnostics.render(&e.map))?;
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
        if lock.format != 1 {
            return Err(format!("unsupported source lock format {}", lock.format));
        }
        if !lock.packages.contains_key(&lock.root) || lock.packages.keys().ne(lock.edges.keys()) {
            return Err(format!(
                "{LOCK_FILE} must include the root pin and an edge table for each package"
            ));
        }
        for (name, pin) in &lock.packages {
            pin.validate(name)?;
            for target in lock.edges[name].keys() {
                if !lock.packages.contains_key(target) {
                    return Err(format!("{LOCK_FILE} has no pin for `{name} -> {target}`"));
                }
            }
        }
        if bytes != lock.bytes()? {
            return Err(format!("{LOCK_FILE} is not canonical"));
        }
        Ok(lock)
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
        let graph = graph::pinned_graph(&self.root, Some(store), |name| {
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
        let pin = Pin {
            url: format!("https://github.com/example/{name}.git"),
            revision: "1".repeat(40),
            sha256: "2".repeat(64),
        };
        let mut text = format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2027\"\n[toolchain]\nmakoto = \"0.1.0\"\n[library]\nmodules = [\"{name}\"]\n[dependencies]\n");
        for (to, request) in deps {
            text.push_str(&format!("{to} = {{path = \"{request}\"}}\n"));
        }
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
        assert_eq!(lock.edges["a"]["leaf"], "../leaf");
        assert_eq!(lock.edges["b"]["leaf"], "../leaf");
        let bytes = lock.bytes().unwrap();
        assert_eq!(SourceLock::parse(&bytes).unwrap(), lock);
        let mut noncanonical = bytes;
        noncanonical.extend_from_slice(b"\n");
        assert!(SourceLock::parse(&noncanonical)
            .unwrap_err()
            .contains("canonical"));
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
