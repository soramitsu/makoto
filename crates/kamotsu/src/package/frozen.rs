//! Frozen closures: one rooted source graph, captured once, with an identity over exactly
//! what the compiler reads (`kotowari/05-toolchain.md` §2.4).
//!
//! A frozen closure is what one side of a compatibility claim or one case of
//! `kamotsu test --bounds` compiles. [`freeze`] captures a local directory: an editable
//! root with or without a format 3 selection, a pinned control directory, a portable bundle
//! or a release's `<name>.sources` sidecar. [`project`] takes the subgraph of a source lock
//! reachable from one pinned package, rooted at that package.
//!
//! The closure record is `{root, kind, version, nodes}`, each node
//! `{name, version, source, policy, modules, edges}`, where `source` is the per-node source
//! digest of the package plan (`plan::source_digest`, generator tool and inputs included),
//! `policy` the digest of the resolved package policy, `modules` the sorted owned modules
//! and `edges` the decoded requests: `["path", target]` without the path text, or
//! `["registry", range]` without the registry name. The identity is
//! `H("makoto.compat-closure.v1", record)` with `H(tag, v) = digest(Source, canonical([tag, v]))`.
//! No lock digest, index digest, registry name, lock format, Git pin, proof lock or path
//! enters it, so the same compiled subgraph has one identity whichever lock, index or
//! directory supplied it.

use super::graph::{self, DependencyRequest, Graph};
use super::{local, plan, LoadError, Package};
use crate::codes;
use crate::sources::{self, objects, RegistrySelection, SourceLock};
use makoto_base::{digest, to_canonical, Diagnostic, Diagnostics, Digest, DigestKind, Span};
use ofuda::{Capability, Manifest, Policy};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

/// The domain tag of a closure identity.
pub(crate) const CLOSURE_TAG: &str = "makoto.compat-closure.v1";

/// Whether a package is a binary (it has `src/main.mkt` and no `[library]`) or a source
/// library.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub(crate) enum Kind {
    Binary,
    Library,
}

impl Kind {
    pub(crate) fn of(manifest: &Manifest) -> Kind {
        if manifest.library.is_some() {
            Kind::Library
        } else {
            Kind::Binary
        }
    }
}

/// One decoded dependency request, as the closure record encodes it.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(into = "(String, String)", try_from = "(String, String)")]
pub(crate) enum ClosureEdge {
    /// `["path", target]`: a path declaration, by the name of the package it selects.
    Path(String),
    /// `["registry", range]`: a registry declaration's version range.
    Registry(String),
}

impl From<ClosureEdge> for (String, String) {
    fn from(edge: ClosureEdge) -> Self {
        match edge {
            ClosureEdge::Path(target) => ("path".into(), target),
            ClosureEdge::Registry(range) => ("registry".into(), range),
        }
    }
}

impl TryFrom<(String, String)> for ClosureEdge {
    type Error = String;

    fn try_from((kind, value): (String, String)) -> Result<Self, String> {
        match kind.as_str() {
            "path" => Ok(Self::Path(value)),
            "registry" => Ok(Self::Registry(value)),
            other => Err(format!("unknown closure edge kind `{other}`")),
        }
    }
}

/// One package of a closure record.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct ClosureNode {
    pub name: String,
    pub version: String,
    pub source: Digest,
    pub policy: Digest,
    pub modules: BTreeSet<String>,
    pub edges: BTreeMap<String, ClosureEdge>,
}

/// The closure record: the root and every package it reaches, sorted by name.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct ClosureRecord {
    pub root: String,
    pub kind: Kind,
    pub version: String,
    pub nodes: Vec<ClosureNode>,
}

impl ClosureRecord {
    /// The record of a captured graph.
    pub(crate) fn of(graph: &Graph) -> ClosureRecord {
        let root = &graph.nodes[&graph.root].manifest;
        let nodes = graph
            .nodes
            .iter()
            .map(|(name, node)| ClosureNode {
                name: name.clone(),
                version: node.manifest.version.clone(),
                source: plan::source_digest(node),
                policy: node.policy.digest(),
                modules: node.owned_modules(),
                edges: node
                    .edges
                    .iter()
                    .map(|edge| {
                        let encoded = match &edge.requested {
                            DependencyRequest::Path(_) => ClosureEdge::Path(edge.package.clone()),
                            DependencyRequest::Registry(request) => {
                                ClosureEdge::Registry(request.version.clone())
                            }
                        };
                        (edge.package.clone(), encoded)
                    })
                    .collect(),
            })
            .collect();
        ClosureRecord {
            root: graph.root.clone(),
            kind: Kind::of(root),
            version: root.version.clone(),
            nodes,
        }
    }

    /// The record in Makoto canonical JSON.
    #[allow(dead_code, reason = "read by compatibility certificates (package C)")]
    pub(crate) fn canonical(&self) -> String {
        to_canonical(&serde_json::to_value(self).expect("serializable closure record"))
            .expect("closure records have canonical JSON encodings")
    }

    /// `H("makoto.compat-closure.v1", record)`.
    pub(crate) fn id(&self) -> Digest {
        let value = serde_json::json!([CLOSURE_TAG, self]);
        let canonical = to_canonical(&value).expect("closure records have canonical JSON encodings");
        digest(DigestKind::Source, canonical.as_bytes())
    }
}

/// The captured source graph of a frozen closure: every node's snapshot, manifest, policy,
/// decoded edges and generator inputs, and the source lock it came with.
pub(crate) type CapturedGraph = Graph;

/// A captured closure, its record and its identity. The graph holds the buffers that were
/// read; compiling it never reads the directories again.
pub(crate) struct Frozen {
    pub closure: ClosureRecord,
    pub id: Digest,
    pub graph: CapturedGraph,
}

/// The manifest facts of one owner of a frozen closure.
#[derive(Clone, Debug, PartialEq, Eq)]
#[allow(dead_code, reason = "read by the manifest-level comparison (package C)")]
pub(crate) struct Owner {
    pub version: String,
    pub kind: Kind,
    /// `[capabilities]`: the granted set.
    pub granted: BTreeSet<Capability>,
    /// The resolved package policy: the manifest shorthand composed with `Kotowari.toml`.
    pub policy: Policy,
    /// `[package] strict_dependencies`.
    pub strict_dependencies: bool,
    /// The dependencies declared with `visibility = "public"`.
    pub public_edges: BTreeSet<String>,
    /// The modules the package owns: its `[library]` modules, or a binary's local modules.
    pub modules: BTreeSet<String>,
}

impl Frozen {
    /// Record and identify a captured graph.
    pub(crate) fn new(graph: Graph) -> Frozen {
        let closure = ClosureRecord::of(&graph);
        Frozen { id: closure.id(), closure, graph }
    }

    /// The manifest facts of every owner, by package name.
    #[allow(dead_code, reason = "read by the manifest-level comparison (package C)")]
    pub(crate) fn owners(&self) -> BTreeMap<String, Owner> {
        self.graph
            .nodes
            .iter()
            .map(|(name, node)| {
                let owner = Owner {
                    version: node.manifest.version.clone(),
                    kind: Kind::of(&node.manifest),
                    granted: node.manifest.capabilities.clone(),
                    policy: node.policy.clone(),
                    strict_dependencies: node.manifest.strict_dependencies,
                    public_edges: node.manifest.public_dependencies.clone(),
                    modules: node.owned_modules(),
                };
                (name.clone(), owner)
            })
            .collect()
    }

    /// Compile the captured buffers through the ordinary linked compilation: every package
    /// checked with its own dependencies and grants, generators replayed from their captured
    /// inputs, one owner per module. `control` becomes the package root when the closure
    /// came with a source lock. The result is the checked package that
    /// [`crate::compiler::check`] admits or refuses; nothing is proved here.
    #[allow(dead_code, reason = "used by `compat` and the preview labels (packages C and D)")]
    pub(crate) fn compile(&self, control: &Path) -> Result<Package, LoadError> {
        compile(control, self.graph.clone())
    }
}

/// Compile a captured or reconstructed graph through the ordinary linked compilation.
pub(crate) fn compile(control: &Path, graph: Graph) -> Result<Package, LoadError> {
    local::compile_graph(control, graph)
}

/// Freeze the closure of a local directory, or with `subject` the subgraph of its source
/// lock reachable from that pinned package (see [`project`]).
///
/// | Directory | Captured |
/// | --- | --- |
/// | editable, no source lock | the root and every package reachable by path declarations, each read once; a registry declaration needs a selection |
/// | editable, format 3 lock | the editable closure checked against the lock's records, and every selected object rehashed with its version and edges |
/// | pinned control directory, bundle or `<name>.sources` | the canonical format 1 or 2 lock and its authenticated objects |
///
/// A URL, bare coordinates, a registry range, a file (an artifact, an Ofuda), a path in or
/// under an object store entry, a manifest beside a pinned lock, an object store that is not
/// an ordinary directory, missing or inconsistent sources and an unsupported edition are
/// refused. A format 3 lock with a subject needs only the lock and its pinned subgraph, not
/// the editable root. Each refusal is one error diagnostic whose message is the reason; a
/// caller that names the side and the input wraps it (`K0010`). A diagnostic from the front
/// end or the manifest parser keeps its own code, with its location as a note.
pub(crate) fn freeze(dir: &Path, subject: Option<&str>) -> Result<Frozen, Diagnostics> {
    let directory = input_directory(dir).map_err(refusal)?;
    match subject {
        None => {
            // The pinned objects come from an ordinary store, as for `bundle verify`.
            let lock = SourceLock::read_optional(&directory).map_err(refusal)?;
            if lock.is_some_and(|lock| !lock.packages.is_empty()) {
                sources::check_store(&sources::store(&directory)).map_err(refusal)?;
            }
            graph::discover(&directory).map(Frozen::new).map_err(detach)
        }
        Some(name) => {
            let lock = SourceLock::read_at(&directory).map_err(refusal)?.ok_or_else(|| {
                refusal(format!(
                    "{} has no {}, so it selects no pinned package `{name}`",
                    directory.display(),
                    sources::LOCK_FILE
                ))
            })?;
            if !lock.is_editable() {
                lock.check_layout(&directory).map_err(refusal)?;
            }
            project(&lock, &sources::store(&directory), name)
        }
    }
}

/// The subgraph of `lock` reachable from the pinned package `subject`, rooted at it, with
/// the lock's exact pins and versions and each object rehashed from `objects`. The subject
/// must be reachable along the lock's recorded edges from its root or, in a format 3 lock,
/// from one of its editable packages, which root its pinned subgraphs. The lock's format,
/// index, registry name and the pins outside the subgraph play no part, and no editable
/// directory is opened: a format 3 lock needs only its pinned subgraph.
pub(crate) fn project(lock: &SourceLock, objects: &Path, subject: &str) -> Result<Frozen, Diagnostics> {
    projected_graph(lock, objects, subject).map(Frozen::new).map_err(detach)
}

/// The names reachable from `starts` along the recorded edges of `lock`; nothing is opened.
fn recorded_reach<'a>(lock: &SourceLock, starts: impl IntoIterator<Item = &'a str>) -> Result<BTreeSet<String>, LoadError> {
    let mut reached = BTreeSet::new();
    let mut pending: Vec<String> = starts.into_iter().map(str::to_owned).collect();
    while let Some(name) = pending.pop() {
        if reached.contains(&name) {
            continue;
        }
        let edges = lock.edges.get(&name).ok_or_else(|| {
            LoadError::source(format!("{} has no edge table for `{name}`", sources::LOCK_FILE))
        })?;
        pending.extend(edges.keys().filter(|target| !reached.contains(*target)).cloned());
        reached.insert(name);
    }
    Ok(reached)
}

fn projected_graph(lock: &SourceLock, objects: &Path, subject: &str) -> Result<Graph, LoadError> {
    if !lock.packages.contains_key(subject) {
        let why = if lock.editable.iter().any(|name| name == subject) {
            "is editable in this selection; a subject names a pinned package"
        } else {
            "is not a package of this selection"
        };
        return Err(LoadError::source(format!("`{subject}` {why}")));
    }
    let roots = std::iter::once(lock.root.as_str()).chain(lock.editable.iter().map(String::as_str));
    if !recorded_reach(lock, roots)?.contains(subject) {
        return Err(LoadError::source(format!(
            "`{subject}` is not reachable from the root `{}` of this selection along the edges {} records",
            lock.root,
            sources::LOCK_FILE
        )));
    }
    let reached = recorded_reach(lock, [subject])?;
    // The projection has no lock of its own. A registry selection restricted to the
    // subgraph, with the subject's exact version as its request, lets the ordinary pinned
    // traversal check every selected version and range.
    let selection = match &lock.registry {
        None => None,
        Some(selection) => {
            let version = selection.versions.get(subject).ok_or_else(|| {
                LoadError::source(format!("registry selection has no version for `{subject}`"))
            })?;
            Some(RegistrySelection {
                name: selection.name.clone(),
                index_digest: selection.index_digest,
                root_requirement: format!("={version}"),
                versions: selection
                    .versions
                    .iter()
                    .filter(|(name, _)| reached.contains(*name))
                    .map(|(name, version)| (name.clone(), version.clone()))
                    .collect(),
            })
        }
    };
    sources::check_store(objects).map_err(LoadError::source)?;
    let mut graph = graph::pinned_graph(subject, Some(objects), selection.as_ref(), |name| {
        let pin = lock
            .packages
            .get(name)
            .ok_or_else(|| format!("{} has no pin for `{name}`", sources::LOCK_FILE))?;
        let recorded = lock
            .edges
            .get(name)
            .ok_or_else(|| format!("{} has no edge table for `{name}`", sources::LOCK_FILE))?;
        let node = objects::load(objects, name, pin)?.node(name)?;
        if graph::source_requests(&node.manifest) != *recorded {
            return Err(format!(
                "{} edges for `{name}` differ from its pinned Kamotsu.toml",
                sources::LOCK_FILE
            ));
        }
        Ok((pin.clone(), node))
    })?;
    if graph.nodes.keys().ne(reached.iter()) {
        return Err(LoadError::source(format!(
            "the packages reachable from `{subject}` differ from the edges {} records",
            sources::LOCK_FILE
        )));
    }
    graph.source_lock = None;
    Ok(graph)
}

/// The canonical directory a frozen input names, after the refusals that need no package.
fn input_directory(dir: &Path) -> Result<PathBuf, String> {
    let text = dir.to_string_lossy();
    if text.contains("://") {
        return Err(format!("`{text}` is a URL; name a local package directory, source bundle or release sidecar"));
    }
    let meta = match std::fs::metadata(dir) {
        Ok(meta) => meta,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            return Err(format!(
                "`{text}` is not a local directory; bare coordinates and registry ranges are not frozen inputs"
            ))
        }
        Err(e) => return Err(format!("cannot inspect {}: {e}", dir.display())),
    };
    if !meta.is_dir() {
        return Err(format!(
            "{} is a file; an artifact or an Ofuda is not a source closure",
            dir.display()
        ));
    }
    let directory = dir
        .canonicalize()
        .map_err(|e| format!("cannot open {}: {e}", dir.display()))?;
    // An object is read only through the lock that pins it, whether or not a lock is beside
    // its store: `objects/<64 lowercase hex digits>` and everything under it are refused.
    let entry = directory.ancestors().find(|path| {
        let digest = path.file_name().and_then(|name| name.to_str()).is_some_and(|name| {
            name.len() == 64 && name.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
        });
        digest && path.parent().and_then(Path::file_name).is_some_and(|name| name == "objects")
    });
    if let Some(entry) = entry {
        return Err(format!(
            "{} is in an entry of an object store ({}); name its control directory, source bundle or release sidecar",
            directory.display(),
            entry.display()
        ));
    }
    Ok(directory)
}

fn refusal(reason: String) -> Diagnostics {
    let mut diagnostics = Diagnostics::new();
    diagnostics.push(Diagnostic::error(codes::SOURCE, Span::DUMMY, reason));
    diagnostics
}

/// The diagnostics of a failed capture without its source map: each location becomes a
/// note, so the reasons render anywhere.
fn detach(error: LoadError) -> Diagnostics {
    let mut out = Diagnostics::new();
    for mut d in error.diagnostics.into_vec() {
        let mut notes = Vec::new();
        if !d.span.is_dummy() && error.map.file(d.span.file).is_some() {
            notes.push(format!("at {}", error.map.location(d.span)));
        }
        for (span, text) in std::mem::take(&mut d.labels) {
            if !span.is_dummy() && error.map.file(span.file).is_some() {
                notes.push(format!("{text} at {}", error.map.location(span)));
            } else {
                notes.push(text);
            }
        }
        notes.append(&mut d.notes);
        d.notes = notes;
        d.span = Span::DUMMY;
        out.push(d);
    }
    out
}

#[cfg(test)]
pub(super) mod tests {
    use super::*;
    use crate::native::WorkDir;
    use crate::package::graph::RegistryRequest;
    use objects::Pin;
    use std::fs;

    pub(in crate::package) fn manifest(name: &str, version: &str, modules: &[&str], deps: &str) -> String {
        let modules: Vec<_> = modules.iter().map(|m| format!("{m:?}")).collect();
        format!(
            "[package]\nname = \"{name}\"\nversion = \"{version}\"\nedition = \"2027\"\n\n\
             [toolchain]\nmakoto = \"0.1.0\"\n\n[library]\nmodules = [{}]\n\n[dependencies]\n{deps}",
            modules.join(", ")
        )
    }

    pub(in crate::package) fn write(dir: &Path, files: &[(&str, String)]) {
        for (path, text) in files {
            let file = dir.join(path);
            fs::create_dir_all(file.parent().unwrap()).unwrap();
            fs::write(file, text).unwrap();
        }
    }

    /// Publish tracked files under the store with the tracked-file digest of
    /// `libraries/checkout.py`, as an acquisition would.
    pub(in crate::package) fn object(store: &Path, name: &str, origin: &str, files: &[(&str, String)]) -> Pin {
        use sha2::{Digest as _, Sha256};
        let sorted: BTreeMap<&str, &str> = files.iter().map(|(p, t)| (*p, t.as_str())).collect();
        let mut hash = Sha256::new();
        for (path, text) in &sorted {
            hash.update(b"100644 ");
            hash.update(path.as_bytes());
            hash.update([0]);
            hash.update(Sha256::digest(text.as_bytes()));
        }
        let sha256 = format!("{:x}", hash.finalize());
        let dir = store.join(&sha256);
        if !dir.exists() {
            write(&dir, files);
        }
        Pin { url: format!("https://github.com/{origin}/{name}.git"), revision: "a".repeat(40), sha256 }
    }

    pub(in crate::package) fn leaf_files(version: &str) -> Vec<(&'static str, String)> {
        vec![
            ("Kamotsu.toml", manifest("leaf", version, &["leaf"], "")),
            ("src/leaf.mkt", "pub fn value() -> u8 { 1 }\n".into()),
        ]
    }

    pub(in crate::package) fn util_files() -> Vec<(&'static str, String)> {
        vec![
            ("Kamotsu.toml", manifest("util", "2.0.0", &["util"], "leaf = { path = \"../leaf\" }\n")),
            ("src/util.mkt", "pub fn twice(x: u8) -> u8 { x }\n".into()),
        ]
    }

    pub(in crate::package) fn registry(range: &str) -> DependencyRequest {
        DependencyRequest::Registry(RegistryRequest { registry: "example".into(), version: range.into() })
    }

    pub(in crate::package) fn selection(index: &[u8], root_requirement: &str, versions: &[(&str, &str)]) -> RegistrySelection {
        RegistrySelection {
            name: "example".into(),
            index_digest: digest(DigestKind::Source, index),
            root_requirement: root_requirement.into(),
            versions: versions.iter().map(|(n, v)| (n.to_string(), v.to_string())).collect(),
        }
    }

    pub(in crate::package) fn edges(rows: &[(&str, &[(&str, DependencyRequest)])]) -> BTreeMap<String, BTreeMap<String, DependencyRequest>> {
        rows.iter()
            .map(|(name, deps)| {
                (name.to_string(), deps.iter().map(|(t, r)| (t.to_string(), r.clone())).collect())
            })
            .collect()
    }

    fn message(result: Result<Frozen, Diagnostics>) -> String {
        match result {
            Ok(frozen) => panic!("expected a refusal, froze {}", frozen.closure.canonical()),
            Err(d) => d.iter().map(|d| format!("{} {} {:?}", d.code, d.message, d.notes)).collect::<Vec<_>>().join("\n"),
        }
    }

    /// One subgraph has one identity whichever lock format, index or Git origin supplied it.
    #[test]
    fn projection_identity_ignores_lock_format_index_and_pins() {
        let tmp = WorkDir::create(&std::env::temp_dir()).unwrap();
        let store = tmp.path().join("objects");
        let sha2_files = vec![
            ("Kamotsu.toml", manifest("sha2", "1.1.0", &["sha256"], "leaf = { registry = \"example\", version = \"^1\" }\n")),
            ("src/sha256.mkt", "pub fn schema_hash(x: u8) -> u8 { x }\n".into()),
            ("README", "tracked, not compiled\n".into()),
        ];
        let sha2 = object(&store, "sha2", "example", &sha2_files);
        let leaf = object(&store, "leaf", "example", &leaf_files("1.0.0"));
        let app = Pin { url: "https://github.com/example/app.git".into(), revision: "b".repeat(40), sha256: "c".repeat(64) };
        let table = edges(&[
            ("app", &[("sha2", registry("^1.0"))]),
            ("sha2", &[("leaf", registry("^1"))]),
            ("leaf", &[]),
        ]);
        let format2 = SourceLock::new(
            "app",
            BTreeMap::from([("app".into(), app), ("sha2".into(), sha2.clone()), ("leaf".into(), leaf.clone())]),
            table.clone(),
            Some(selection(b"first index", "^1", &[("app", "1.0.0"), ("sha2", "1.1.0"), ("leaf", "1.0.0")])),
        )
        .unwrap();
        let format3 = SourceLock::new_editable(
            "app",
            vec!["app".into()],
            BTreeMap::from([("sha2".into(), sha2.clone()), ("leaf".into(), leaf.clone())]),
            table.clone(),
            selection(b"second index", "", &[("sha2", "1.1.0"), ("leaf", "1.0.0")]),
        )
        .unwrap();
        let mirror = |pin: &Pin| Pin { url: pin.url.replace("/example/", "/mirror/"), revision: "d".repeat(40), ..pin.clone() };
        let elsewhere = SourceLock::new(
            "sha2",
            BTreeMap::from([("sha2".into(), mirror(&sha2)), ("leaf".into(), mirror(&leaf))]),
            edges(&[("sha2", &[("leaf", registry("^1"))]), ("leaf", &[])]),
            Some(selection(b"another index", "^1.1", &[("sha2", "1.1.0"), ("leaf", "1.0.0")])),
        )
        .unwrap();
        let ids: Vec<_> = [&format2, &format3, &elsewhere]
            .into_iter()
            .map(|lock| project(lock, &store, "sha2").unwrap_or_else(|d| panic!("{d:?}")))
            .collect();
        assert!(ids.iter().all(|f| f.id == ids[0].id && f.closure == ids[0].closure));
        let record = &ids[0].closure;
        assert_eq!((record.root.as_str(), record.kind, record.version.as_str()), ("sha2", Kind::Library, "1.1.0"));
        assert_eq!(record.nodes.iter().map(|n| n.name.as_str()).collect::<Vec<_>>(), ["leaf", "sha2"]);
        assert_eq!(record.nodes[1].edges["leaf"], ClosureEdge::Registry("^1".into()));
        assert_eq!(record.nodes[1].modules, BTreeSet::from(["sha256".to_owned()]));
        let canonical = record.canonical();
        for absent in ["example", "github", "mirror", &sha2.sha256, &format2.digest().unwrap().to_hex()] {
            assert!(!canonical.contains(absent), "{absent} in {canonical}");
        }
        assert_eq!(ids[0].id, record.id());
        assert!(ids.iter().all(|f| f.graph.source_lock.is_none()));

        let leaf_alone = project(&format2, &store, "leaf").unwrap();
        assert_ne!(leaf_alone.id, ids[0].id);
        assert!(message(project(&format3, &store, "app")).contains("editable in this selection"));
        assert!(message(project(&format2, &store, "absent")).contains("not a package of this selection"));
        // The objects are rehashed: a changed tracked byte is refused.
        fs::write(store.join(&leaf.sha256).join("src/leaf.mkt"), "pub fn value() -> u8 { 2 }\n").unwrap();
        assert!(message(project(&format2, &store, "sha2")).contains("SHA-256 mismatch"));
    }

    /// An editable directory holding the files of a pinned object compiles the same bytes,
    /// so it has the same source digests and the same identity, wherever it lives.
    #[test]
    fn editable_and_pinned_closures_with_equal_files_share_identity() {
        let tmp = WorkDir::create(&std::env::temp_dir()).unwrap();
        let control = tmp.path().join("control");
        let store = sources::store(&control);
        let mut pinned_util = util_files();
        pinned_util.push(("README", "only in the object\n".into()));
        let util = object(&store, "util", "example", &pinned_util);
        let leaf = object(&store, "leaf", "example", &leaf_files("1.0.0"));
        let lock = SourceLock::new(
            "util",
            BTreeMap::from([("util".into(), util), ("leaf".into(), leaf)]),
            edges(&[("util", &[("leaf", DependencyRequest::Path("../leaf".into()))]), ("leaf", &[])]),
            None,
        )
        .unwrap();
        fs::write(control.join(sources::LOCK_FILE), lock.bytes().unwrap()).unwrap();

        let project_dir = tmp.path().join("checkout");
        write(&project_dir.join("util"), &util_files());
        write(&project_dir.join("leaf"), &leaf_files("1.0.0"));
        write(&project_dir.join("util"), &[("notes.txt", "not a source\n".into()), ("target/build.log", "x\n".into())]);

        let editable = freeze(&project_dir.join("util"), None).unwrap_or_else(|d| panic!("{d:?}"));
        let projected = project(&lock, &store, "util").unwrap_or_else(|d| panic!("{d:?}"));
        let control_frozen = freeze(&control, None).unwrap_or_else(|d| panic!("{d:?}"));
        let subject = freeze(&control, Some("leaf")).unwrap_or_else(|d| panic!("{d:?}"));
        for name in ["util", "leaf"] {
            assert_eq!(
                plan::source_digest(&editable.graph.nodes[name]),
                plan::source_digest(&projected.graph.nodes[name]),
                "source digest of {name}"
            );
        }
        assert_eq!(editable.id, projected.id);
        assert_eq!(editable.id, control_frozen.id);
        assert_eq!(subject.closure.root, "leaf");
        assert_eq!(subject.id, freeze(&project_dir.join("leaf"), None).unwrap().id);
        assert_eq!(editable.closure.nodes[1].edges["leaf"], ClosureEdge::Path("leaf".into()));

        let owners = editable.owners();
        assert_eq!(owners["util"].kind, Kind::Library);
        assert_eq!(owners["util"].modules, BTreeSet::from(["util".to_owned()]));
        assert!(!owners["util"].strict_dependencies && owners["util"].public_edges.is_empty());
        assert!(owners["leaf"].granted.is_empty());
        for frozen in [&editable, &projected] {
            let package = frozen.compile(&control).unwrap_or_else(|e| panic!("{}", e.diagnostics.render(&e.map)));
            assert_eq!(package.name(), "util");
            assert!(package.dependencies.contains_key("leaf"));
        }

        // Relocating the tree changes no identity.
        let moved = tmp.path().join("moved");
        fs::rename(&project_dir, &moved).unwrap();
        assert_eq!(freeze(&moved.join("util"), None).unwrap().id, editable.id);
    }

    /// Every input of the record moves the identity, also when it is transitive.
    #[test]
    fn transitive_changes_move_the_identity() {
        let tmp = WorkDir::create(&std::env::temp_dir()).unwrap();
        let util = tmp.path().join("util");
        let leaf = tmp.path().join("leaf");
        write(&util, &util_files());
        write(&leaf, &leaf_files("1.0.0"));
        let id = || freeze(&util, None).unwrap_or_else(|d| panic!("{d:?}")).id;
        let base = id();
        let source = leaf.join("src/leaf.mkt");
        let manifest_path = leaf.join("Kamotsu.toml");
        let original = fs::read_to_string(&manifest_path).unwrap();

        fs::write(&source, "pub fn value() -> u8 { 2 }\n").unwrap();
        assert_ne!(id(), base, "transitive source");
        fs::write(&source, "pub fn value() -> u8 { 1 }\n").unwrap();
        assert_eq!(id(), base);

        fs::write(&manifest_path, original.replace("1.0.0", "1.0.1")).unwrap();
        assert_ne!(id(), base, "transitive version");
        fs::write(&manifest_path, &original).unwrap();

        fs::write(leaf.join("Kotowari.toml"), "[specification]\npositive_examples = 2\n").unwrap();
        let with_policy = freeze(&util, None).unwrap();
        assert_ne!(with_policy.id, base, "transitive policy");
        assert_eq!(with_policy.owners()["leaf"].policy.positive_examples, 2);
        fs::remove_file(leaf.join("Kotowari.toml")).unwrap();
        assert_eq!(id(), base);

        fs::write(&manifest_path, original.replace("[\"leaf\"]", "[\"leaf\", \"extra\"]")).unwrap();
        fs::write(leaf.join("src/extra.mkt"), "").unwrap();
        assert_ne!(id(), base, "transitive owned module");
        fs::write(&manifest_path, &original).unwrap();
        fs::remove_file(leaf.join("src/extra.mkt")).unwrap();
        assert_eq!(id(), base);

        write(&tmp.path().join("other"), &[
            ("Kamotsu.toml", manifest("other", "1.0.0", &["other"], "")),
            ("src/other.mkt", String::new()),
        ]);
        let leaf_manifest = original.clone() + "other = { path = \"../other\" }\n";
        fs::write(&manifest_path, leaf_manifest).unwrap();
        assert_ne!(id(), base, "transitive edge");
        fs::write(&manifest_path, &original).unwrap();
        assert_eq!(id(), base);

        // Each field of the record is bound on its own, not only through the source digest.
        let record = freeze(&util, None).unwrap().closure;
        let mut changes: Vec<ClosureRecord> = Vec::new();
        let mut edit = |f: &dyn Fn(&mut ClosureRecord)| {
            let mut changed = record.clone();
            f(&mut changed);
            changes.push(changed);
        };
        edit(&|r| r.root = "leaf".into());
        edit(&|r| r.kind = Kind::Binary);
        edit(&|r| r.version = "9.0.0".into());
        edit(&|r| r.nodes[0].version = "1.0.1".into());
        edit(&|r| r.nodes[0].source = digest(DigestKind::SourceTree, b"other"));
        edit(&|r| r.nodes[0].policy = digest(DigestKind::Policy, b"other"));
        edit(&|r| { r.nodes[0].modules.insert("extra".into()); });
        edit(&|r| { r.nodes[0].edges.insert("other".into(), ClosureEdge::Path("other".into())); });
        edit(&|r| { r.nodes[1].edges.insert("leaf".into(), ClosureEdge::Registry("^1".into())); });
        edit(&|r| r.nodes.truncate(1));
        let mut seen = BTreeSet::from([record.id()]);
        for changed in &changes {
            assert!(seen.insert(changed.id()), "{}", changed.canonical());
        }
        // The canonical record decodes strictly back to itself.
        let decoded: ClosureRecord = serde_json::from_str(&record.canonical()).unwrap();
        assert_eq!(decoded, record);
        let mut extra: serde_json::Value = serde_json::from_str(&record.canonical()).unwrap();
        extra["source_lock"] = serde_json::Value::Null;
        assert!(serde_json::from_value::<ClosureRecord>(extra).is_err());
    }

    #[test]
    fn inputs_that_are_not_closures_are_refused() {
        let tmp = WorkDir::create(&std::env::temp_dir()).unwrap();
        assert!(message(freeze(Path::new("https://github.com/example/leaf.git"), None)).contains("URL"));
        assert!(message(freeze(&tmp.path().join("leaf@1.0.0"), None)).contains("bare coordinates"));
        let file = tmp.path().join("app.ofuda");
        fs::write(&file, "{}").unwrap();
        assert!(message(freeze(&file, None)).contains("is a file"));

        let leaf = tmp.path().join("leaf");
        write(&leaf, &leaf_files("1.0.0"));
        assert!(message(freeze(&leaf, Some("leaf"))).contains("selects no pinned package"));

        let control = tmp.path().join("control");
        let pin = object(&sources::store(&control), "leaf", "example", &leaf_files("1.0.0"));
        let lock = SourceLock::new("leaf", BTreeMap::from([("leaf".into(), pin.clone())]), edges(&[("leaf", &[])]), None).unwrap();
        fs::write(control.join(sources::LOCK_FILE), lock.bytes().unwrap()).unwrap();
        assert_eq!(freeze(&control, None).unwrap().id, freeze(&leaf, None).unwrap().id);
        let entry = sources::store(&control).join(&pin.sha256);
        assert!(message(freeze(&entry, None)).contains("entry of an object store"));

        fs::copy(leaf.join("Kamotsu.toml"), control.join("Kamotsu.toml")).unwrap();
        assert!(message(freeze(&control, None)).contains("ambiguous"));

        let consumer = tmp.path().join("consumer");
        write(&consumer, &[
            ("Kamotsu.toml", manifest("consumer", "1.0.0", &["consumer"], "leaf = { registry = \"example\", version = \"^1\" }\n")),
            ("src/consumer.mkt", String::new()),
        ]);
        assert!(message(freeze(&consumer, None)).contains("registry selection"));

        let broken = tmp.path().join("broken");
        write(&broken, &[("Kamotsu.toml", manifest("broken", "1.0.0", &["broken"], "").replace("2027", "2030"))]);
        fs::create_dir_all(broken.join("src")).unwrap();
        fs::write(broken.join("src/broken.mkt"), "").unwrap();
        assert!(!message(freeze(&broken, None)).is_empty());
    }

    fn other_files() -> Vec<(&'static str, String)> {
        vec![
            ("Kamotsu.toml", manifest("other", "1.0.0", &["other"], "")),
            ("src/other.mkt", "pub fn value() -> u8 { 3 }\n".into()),
        ]
    }

    /// A subject must be reachable along the lock's own edges from its root (or, in format 3,
    /// from an editable package). The check reads only the lock.
    #[test]
    fn a_subject_the_lock_root_does_not_reach_is_refused() {
        let tmp = WorkDir::create(&std::env::temp_dir()).unwrap();
        let control = tmp.path().join("control");
        let store = sources::store(&control);
        let leaf = object(&store, "leaf", "example", &leaf_files("1.0.0"));
        let other = object(&store, "other", "example", &other_files());
        let lock = SourceLock::new(
            "leaf",
            BTreeMap::from([("leaf".into(), leaf.clone()), ("other".into(), other.clone())]),
            edges(&[("leaf", &[]), ("other", &[])]),
            Some(selection(b"index", "^1", &[("leaf", "1.0.0"), ("other", "1.0.0")])),
        )
        .unwrap();
        fs::write(control.join(sources::LOCK_FILE), lock.bytes().unwrap()).unwrap();
        // The whole root refuses the surplus record (here through the selection's versions).
        let whole = message(freeze(&control, None));
        assert!(whole.contains(sources::LOCK_FILE), "{whole}");
        let refused = "`other` is not reachable from the root `leaf` of this selection";
        assert!(message(freeze(&control, Some("other"))).contains(refused));
        assert!(message(project(&lock, &store, "other")).contains(refused));
        assert_eq!(freeze(&control, Some("leaf")).unwrap().closure.root, "leaf");
        // No object is opened for the refusal.
        fs::remove_dir_all(store.join(&other.sha256)).unwrap();
        assert!(message(project(&lock, &store, "other")).contains(refused));

        // In format 3 the editable packages root the pinned subgraphs.
        let editable = SourceLock::new_editable(
            "app",
            vec!["app".into()],
            BTreeMap::from([("leaf".into(), leaf)]),
            edges(&[("app", &[("leaf", registry("^1"))]), ("leaf", &[])]),
            selection(b"index", "", &[("leaf", "1.0.0")]),
        )
        .unwrap();
        assert_eq!(project(&editable, &store, "leaf").unwrap().closure.root, "leaf");
    }

    /// An in-memory lock that lacks a record is refused with a diagnostic, not a panic.
    #[test]
    fn a_lock_without_the_subject_records_is_refused() {
        let tmp = WorkDir::create(&std::env::temp_dir()).unwrap();
        let store = tmp.path().join("objects");
        let leaf = object(&store, "leaf", "example", &leaf_files("1.0.0"));
        let lock = SourceLock::new(
            "leaf",
            BTreeMap::from([("leaf".into(), leaf)]),
            edges(&[("leaf", &[])]),
            Some(selection(b"index", "^1", &[("leaf", "1.0.0")])),
        )
        .unwrap();
        assert!(project(&lock, &store, "leaf").is_ok());
        let mut versionless = lock.clone();
        versionless.registry.as_mut().unwrap().versions.clear();
        assert!(message(project(&versionless, &store, "leaf")).contains("registry selection has no version for `leaf`"));
        let mut edgeless = lock;
        edgeless.edges.clear();
        assert!(message(project(&edgeless, &store, "leaf")).contains("has no edge table for `leaf`"));
    }

    /// Nothing in or under `objects/<digest>` is frozen as a package, with or without a
    /// lock beside the store.
    #[test]
    fn paths_inside_object_store_entries_are_refused() {
        let tmp = WorkDir::create(&std::env::temp_dir()).unwrap();
        let control = tmp.path().join("control");
        let pin = object(&sources::store(&control), "leaf", "example", &leaf_files("1.0.0"));
        let lock = SourceLock::new("leaf", BTreeMap::from([("leaf".into(), pin.clone())]), edges(&[("leaf", &[])]), None).unwrap();
        fs::write(control.join(sources::LOCK_FILE), lock.bytes().unwrap()).unwrap();
        let entry = sources::store(&control).join(&pin.sha256);
        write(&entry.join("inner"), &[
            ("Kamotsu.toml", manifest("inner", "1.0.0", &["inner"], "")),
            ("src/inner.mkt", String::new()),
        ]);
        for path in [entry.clone(), entry.join("inner"), entry.join("inner/src")] {
            assert!(message(freeze(&path, None)).contains("entry of an object store"), "{}", path.display());
        }
        fs::remove_file(control.join(sources::LOCK_FILE)).unwrap();
        assert!(message(freeze(&entry, None)).contains("entry of an object store"));
        assert!(message(freeze(&entry.join("inner"), None)).contains("entry of an object store"));
        // A directory that is not a digest is not an entry.
        let plain = tmp.path().join("objects/inner");
        write(&plain, &[("Kamotsu.toml", manifest("inner", "1.0.0", &["inner"], "")), ("src/inner.mkt", String::new())]);
        assert_eq!(freeze(&plain, None).unwrap().closure.root, "inner");
    }

    /// A pinned directory's object store must be an ordinary directory for the whole root,
    /// as for a subject and for `bundle verify`.
    #[cfg(unix)]
    #[test]
    fn a_symlinked_object_store_is_refused() {
        let tmp = WorkDir::create(&std::env::temp_dir()).unwrap();
        let control = tmp.path().join("control");
        let elsewhere = tmp.path().join("elsewhere");
        let pin = object(&elsewhere, "leaf", "example", &leaf_files("1.0.0"));
        fs::create_dir_all(&control).unwrap();
        std::os::unix::fs::symlink(&elsewhere, sources::store(&control)).unwrap();
        let lock = SourceLock::new("leaf", BTreeMap::from([("leaf".into(), pin)]), edges(&[("leaf", &[])]), None).unwrap();
        fs::write(control.join(sources::LOCK_FILE), lock.bytes().unwrap()).unwrap();
        for subject in [None, Some("leaf")] {
            assert!(message(freeze(&control, subject)).contains("ordinary object store"), "{subject:?}");
        }
        fs::remove_file(sources::store(&control)).unwrap();
        fs::rename(&elsewhere, sources::store(&control)).unwrap();
        assert!(freeze(&control, None).is_ok());
    }

    /// A format 3 subject needs the validated lock and its pinned subgraph, not the editable
    /// root; a manifest beside a format 1 or 2 lock is still refused.
    #[test]
    fn a_format_3_subject_needs_no_editable_manifest() {
        let tmp = WorkDir::create(&std::env::temp_dir()).unwrap();
        let control = tmp.path().join("control");
        let store = sources::store(&control);
        let leaf = object(&store, "leaf", "example", &leaf_files("1.0.0"));
        let lock = SourceLock::new_editable(
            "app",
            vec!["app".into()],
            BTreeMap::from([("leaf".into(), leaf.clone())]),
            edges(&[("app", &[("leaf", registry("^1"))]), ("leaf", &[])]),
            selection(b"index", "", &[("leaf", "1.0.0")]),
        )
        .unwrap();
        fs::write(control.join(sources::LOCK_FILE), lock.bytes().unwrap()).unwrap();
        assert!(!control.join("Kamotsu.toml").exists());
        let subject = freeze(&control, Some("leaf")).unwrap_or_else(|d| panic!("{d:?}"));
        assert_eq!(subject.id, project(&lock, &store, "leaf").unwrap().id);
        assert!(message(freeze(&control, None)).contains("requires an editable"));

        let pinned = tmp.path().join("pinned");
        object(&sources::store(&pinned), "leaf", "example", &leaf_files("1.0.0"));
        let lock = SourceLock::new("leaf", BTreeMap::from([("leaf".into(), leaf)]), edges(&[("leaf", &[])]), None).unwrap();
        fs::write(pinned.join(sources::LOCK_FILE), lock.bytes().unwrap()).unwrap();
        assert!(freeze(&pinned, Some("leaf")).is_ok());
        fs::write(pinned.join("Kamotsu.toml"), manifest("leaf", "1.0.0", &["leaf"], "")).unwrap();
        assert!(message(freeze(&pinned, Some("leaf"))).contains("ambiguous"));
    }
}
