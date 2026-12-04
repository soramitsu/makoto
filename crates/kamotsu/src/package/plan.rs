//! Content identities for an individual root, derived before linking from the compiler's
//! immutable graph. Display paths, selected siblings, file timestamps and cache outcomes
//! never enter a root's plan.

use super::graph::{Graph, Node};
use crate::proof_profile::Profile;
use makoto_base::{digest, to_canonical, Digest, DigestKind};
use serde_json::{json, Value};
use std::collections::BTreeMap;

fn record_digest(kind: DigestKind, record: Value) -> Digest {
    let canonical = to_canonical(&record).expect("plan inputs have canonical JSON encodings");
    digest(kind, canonical.as_bytes())
}

fn file_digests(node: &Node) -> Vec<(&str, Digest)> {
    let mut files: Vec<_> = node
        .snapshot
        .paths()
        .map(|path| {
            let bytes = node
                .snapshot
                .get(path)
                .expect("path from the same immutable snapshot");
            (path, digest(DigestKind::Source, bytes))
        })
        .collect();
    if let (Some(recipe), Some(captured)) = (&node.manifest.generator, &node.generator_files) {
        let tool = (recipe.tool.as_str(), captured.tool.as_slice());
        for (path, bytes) in std::iter::once(tool).chain(
            captured
                .inputs
                .iter()
                .map(|(path, bytes)| (path.as_str(), bytes.as_slice())),
        ) {
            if node.snapshot.get(path).is_none() {
                files.push((path, digest(DigestKind::Source, bytes)));
            }
        }
        files.sort_unstable_by_key(|(path, _)| *path);
    }
    files
}

fn snapshot_digest(files: &[(&str, Digest)]) -> Digest {
    record_digest(
        DigestKind::SourceTree,
        json!(["makoto.package-snapshot.v1", files]),
    )
}

pub(crate) fn source_digest(node: &Node) -> Digest {
    snapshot_digest(&file_digests(node))
}

#[derive(Debug)]
pub(crate) struct PlanInputs {
    /// File names are logical paths relative to this root. Imported files carry their owner.
    pub files: BTreeMap<String, Digest>,
    pub sources: BTreeMap<String, Digest>,
    graph: Digest,
    pub profile: Profile,
    pub profile_origin: &'static str,
    library: bool,
    pub lock: Option<Digest>,
    pub source_lock: Option<Digest>,
}

impl PlanInputs {
    pub fn from_graph(graph: &Graph) -> Self {
        let root = &graph.nodes[&graph.root];
        let (profile, profile_origin) = Profile::from_inputs(&root.snapshot, &root.manifest);
        let mut files = BTreeMap::new();
        let mut sources = BTreeMap::new();
        let mut packages = Vec::new();
        for (name, node) in &graph.nodes {
            let inputs = file_digests(node);
            let source = snapshot_digest(&inputs);
            let edges: Vec<_> = node
                .edges
                .iter()
                .map(|e| (&e.package, &e.requested))
                .collect();
            packages.push(json!([name, source, node.policy.digest(), edges]));
            sources.insert(name.clone(), source);
            for (path, digest) in inputs {
                let logical = if *name == graph.root {
                    path.to_owned()
                } else {
                    format!("dependencies/{name}/{path}")
                };
                files.insert(logical, digest);
            }
        }
        let source_lock = graph
            .source_lock
            .as_ref()
            .map(|lock| lock.digest().expect("canonical source lock"));
        let mut graph_record = vec![
            json!("makoto.package-graph.v1"),
            json!(graph.root),
            json!(packages),
        ];
        if let Some(lock_digest) = source_lock {
            graph_record.push(json!(["source-lock", lock_digest]));
            files.insert(crate::sources::LOCK_FILE.to_owned(), lock_digest);
        }
        Self {
            files,
            sources,
            graph: record_digest(DigestKind::SourceTree, Value::Array(graph_record)),
            source_lock,
            profile,
            profile_origin,
            library: root.manifest.library.is_some(),
            lock: root
                .snapshot
                .lock()
                .map(|bytes| digest(DigestKind::Source, bytes)),
        }
    }

    /// Identity of the source plan. The release separately resolves and checks installed
    /// tools. A locked release also binds the exact lock bytes it is asked to enforce.
    pub fn digest(&self, release: bool, requested: Option<Profile>, locked: bool) -> Digest {
        let recipe = (!self.library).then(|| {
            [
                makoto_cgen::recipe::RECIPE_ID,
                makoto_cgen::recipe::TARGET_NAME,
            ]
        });
        record_digest(
            DigestKind::Recipe,
            json!({
                "schema": "makoto.package-plan.v1",
                "graph": self.graph,
                "operation": if release { "release" } else { "build" },
                "profile": requested.unwrap_or(self.profile).as_str(),
                "toolchain": crate::identity::build_digest(),
                "recipe": recipe,
                "locked": locked,
                "lock_input": if locked { self.lock } else { None },
            }),
        )
    }
}
