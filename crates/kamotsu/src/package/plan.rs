//! Content identities for an individual root, derived before linking from the compiler's
//! immutable graph. Display paths, selected siblings, file timestamps and cache outcomes
//! never enter a root's plan.
//!
//! A [`PlanRecord`] holds every value the plan digest is computed from, down to each
//! file digest, and the identities of the external tools one command class may run.
//! `plan --emit` writes it, and an executing command recomputes both digests of a
//! supplied record instead of trusting any digest written inside it.
//!
//! Two digests exist. The source plan digest is portable: it identifies the sources,
//! selections, operation, profile and toolchain build. The approval digest binds the
//! source plan digest to the measured native tools and Lean kernel a command may run,
//! with an explicit null for each tool the command never runs. `--expect-plan` compares
//! only approval digests.

use super::graph::{DependencyRequest, Graph, Node};
use crate::history::Step;
use crate::proof_profile::Profile;
use makoto_base::{digest, to_canonical, Digest, DigestKind};
use makoto_cgen::HostNeeds;
use makoto_core::HostOp;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::BTreeMap;

/// Merge two ordered inventories once, visiting each name in byte order.
/// Plans and build history both compare the captured values, including removals.
pub(crate) fn visit_inputs<T>(
    old: &BTreeMap<String, T>,
    new: &BTreeMap<String, T>,
    mut visit: impl FnMut(&str, Option<&T>, Option<&T>),
) {
    let mut remaining = new.iter().peekable();
    for (name, before) in old {
        while let Some((added, value)) = remaining.next_if(|(key, _)| *key < name) {
            visit(added, None, Some(value));
        }
        let after = remaining.next_if(|(key, _)| *key == name).map(|(_, value)| value);
        visit(name, Some(before), after);
    }
    for (added, value) in remaining {
        visit(added, None, Some(value));
    }
}

/// The schema of the record written by `plan --emit`.
pub(crate) const RECORD_SCHEMA: &str = "makoto.package-plan.record.v1";
const PLAN_SCHEMA: &str = "makoto.package-plan.v1";
const APPROVAL_SCHEMA: &str = "makoto.package-plan.approval.v1";

fn record_digest(kind: DigestKind, record: Value) -> Digest {
    let canonical = to_canonical(&record).expect("plan inputs have canonical JSON encodings");
    digest(kind, canonical.as_bytes())
}

fn file_digests(node: &Node) -> Vec<(&str, Digest)> {
    let mut files: Vec<_> = node
        .snapshot
        .files()
        .map(|(path, file)| (path, file.source_digest()))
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

fn snapshot_digest<P: Serialize>(files: &[(P, Digest)]) -> Digest {
    record_digest(
        DigestKind::SourceTree,
        json!(["makoto.package-snapshot.v1", files]),
    )
}

pub(crate) fn source_digest(node: &Node) -> Digest {
    snapshot_digest(&file_digests(node))
}

/// One package of the graph as its plan identifies it. Files are sorted by path.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct PackageInputs {
    pub name: String,
    pub files: BTreeMap<String, Digest>,
    pub policy: Digest,
    pub edges: Vec<(String, DependencyRequest)>,
}

impl PackageInputs {
    fn source(&self) -> Digest {
        let files: Vec<_> = self.files.iter().map(|(p, d)| (p.as_str(), *d)).collect();
        snapshot_digest(&files)
    }
}

/// One installed library a checked native build links (`kamotsu::native::host_libraries`),
/// identified by content alone. The directory that supplied the files is not recorded:
/// the build links verified copies, so the same bytes under two prefixes build the same
/// program and different bytes under one prefix do not.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct HostLibraryIdentity {
    pub name: String,
    /// Digest of the sorted `(path, content digest)` list of the headers a build may read.
    pub headers: Digest,
    /// The content digest of each linked archive, by its path below the library's prefix.
    pub libraries: BTreeMap<String, Digest>,
}

impl HostLibraryIdentity {
    pub fn measured(library: &makoto_cgen::HostLibrary) -> Self {
        Self { name: library.name.to_owned(), headers: library.headers, libraries: library.libraries.clone() }
    }
}

/// What a checked native build reads beyond the recipe when its sources name an
/// operation of the external host runtime, as `kamotsu::native::host_libraries` measured
/// it: the installed libraries it links, and the SDK and compiler headers the sources of
/// the host runtime read.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct HostInputs {
    pub libraries: Vec<HostLibraryIdentity>,
    /// `makoto_cgen::HostLibraries::runtime_headers`.
    pub runtime: Digest,
}

impl HostInputs {
    /// A measurement that inventoried no header of the runtime is an error, and never
    /// an identity without the headers.
    pub fn measured(measured: &makoto_cgen::HostLibraries) -> Result<Self, makoto_base::Diagnostics> {
        let runtime = measured.runtime_headers().ok_or_else(|| {
            crate::prove::one(crate::codes::NATIVE_UNAVAILABLE, "the headers of the host runtime of the checked native build were not inventoried")
        })?;
        Ok(Self { libraries: measured.libraries().iter().map(HostLibraryIdentity::measured).collect(), runtime })
    }
}

/// Tool identities measured by `kamotsu::native::recipe()`. The recipe digest already
/// binds every other tool field; the individual digests let a mismatch name the changed
/// tool. The two host fields belong to a checked build whose sources name an operation
/// of the external host runtime: `host_runtime` is the identity of the SDK and compiler
/// headers that runtime's sources read, and `host_libraries` holds the installed
/// libraries of the TLS and cryptographic operations, if the sources name one. Both are
/// absent from the record and its digest for every other plan, so those approval
/// digests did not change when the fields were added.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct NativeTools {
    pub recipe: Digest,
    pub compiler: Digest,
    pub linker: Digest,
    pub sdk: Digest,
    pub inspector: Digest,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub host_libraries: Vec<HostLibraryIdentity>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub host_runtime: Option<Digest>,
}

impl NativeTools {
    pub fn measured(recipe: &makoto_cgen::Recipe) -> Self {
        let tools = recipe.tools();
        Self {
            recipe: recipe.digest(),
            compiler: tools.cc.digest,
            linker: tools.linker.digest,
            sdk: tools.sdk.digest,
            inspector: tools.inspector,
            host_libraries: Vec::new(),
            host_runtime: None,
        }
    }

    /// Bind what a checked host build reads beyond the recipe.
    pub fn bind_host(&mut self, host: HostInputs) {
        self.host_libraries = host.libraries;
        self.host_runtime = Some(host.runtime);
    }
}

/// What the host operations named in one module source require of a checked native
/// build: the host runtime, and the installed libraries of some operations.
///
/// Approval precedes the front end, so the need is decided from source text. A host
/// operation is an intrinsic called by its fixed name, so a program that uses one holds
/// that name as an identifier token in a module of its graph. The words of the raw bytes
/// include every identifier token. For a text the lexer accepts, comments and literals
/// are then set aside. The result can name a library the compiled program does not link
/// (an unused function, a local with an operation's name) and never misses one it does.
fn source_host_needs(bytes: &[u8], services: bool) -> HostNeeds {
    // Most modules name no host operation. Only skip the word scan while the
    // entire operation table shares this prefix. A new spelling automatically
    // disables the shortcut. The heap operation has its own spelling in 0.2.
    const PREFIX: &str = "os_";
    static PREFIXED: std::sync::LazyLock<bool> =
        std::sync::LazyLock::new(|| HostOp::ALL.iter().all(|op| op.name().starts_with(PREFIX)));
    let text = std::str::from_utf8(bytes);
    if let Ok(text) = text {
        if *PREFIXED
            && !text.contains(PREFIX)
            && (!services || !text.contains(makoto_core::HeapOp::VecEnvCopy.name()))
        {
            return HostNeeds::default();
        }
    }
    let of_words = |words: &mut dyn Iterator<Item = &str>| {
        words.filter_map(|name| {
            if services && name == makoto_core::HeapOp::VecEnvCopy.name() {
                return Some(HostNeeds::thread());
            }
            let op = if services { HostOp::named_02(name) } else { HostOp::named(name) };
            op.map(HostNeeds::of)
        }).fold(HostNeeds::default(), HostNeeds::with)
    };
    let word = |b: &u8| b.is_ascii_alphanumeric() || *b == b'_';
    let mut words = bytes.split(|b| !word(b)).filter(|w| !w.is_empty()).filter_map(|w| std::str::from_utf8(w).ok());
    let raw = of_words(&mut words);
    let Ok(text) = text else { return raw };
    if raw.is_empty() {
        return raw;
    }
    let lexed = makoto_syntax::lexer::lex(makoto_base::FileId(0), text);
    if lexed.diags.has_errors() {
        return raw;
    }
    of_words(&mut lexed.tokens.iter().filter_map(|token| match &token.kind {
        makoto_syntax::lexer::TokenKind::Ident(name) => Some(name.as_str()),
        _ => None,
    }))
}

/// What a checked native build of this graph may need of the host runtime and of the
/// installed libraries.
fn host_needs(graph: &Graph) -> HostNeeds {
    let mut needs = HostNeeds::default();
    // A caller can reach a host operation by importing its standard module
    // without spelling the underlying operation anywhere in its own source.
    for (_, bytes) in super::local::carried_sources(graph) {
        needs = needs.with(source_host_needs(bytes, true));
    }
    for node in graph.nodes.values() {
        for (_, file) in node.snapshot.files().filter(|(path, _)| path.starts_with("src/") && path.ends_with(".mkt")) {
            needs = needs.with(source_host_needs(file.bytes(), node.manifest.language.is_02()));
        }
        needs = needs.with(manifest_host_needs(&node.manifest));
    }
    needs
}

/// [0.2] What a package's grant requires of a checked host build before its source is
/// compiled: a package granted `thread` may start tasks, and a program that does starts
/// through the host runtime (`HostNeeds::thread`). Every function is checked under the
/// grant of its own package, so a program that uses `thread` has such a package in its
/// graph; a grant that no reachable code uses binds the runtime's units needlessly, never
/// too few. A 0.1 manifest cannot grant `thread`, so a 0.1 plan is unchanged.
fn manifest_host_needs(manifest: &ofuda::Manifest) -> HostNeeds {
    if manifest.capabilities.contains(&ofuda::Capability::Thread) {
        HostNeeds::thread()
    } else {
        HostNeeds::default()
    }
}

/// The measured identity of the Lean kernel (`identity::locate`), as an Ofuda records it.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct KernelIdentity {
    pub name: String,
    pub version: String,
    pub build: Digest,
}

impl KernelIdentity {
    pub fn measured(record: &ofuda::ofuda::Toolchain) -> Self {
        Self {
            name: record.kernel.name.clone(),
            version: record.kernel.version.clone(),
            build: record.kernel.build,
        }
    }
}

/// One local replacement: the package, the source identity it displaced (`None` when the
/// unreplaced graph selects no such package) and the replacement's source identity.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct ReplacedInput {
    pub package: String,
    pub displaced: Option<Digest>,
    pub replacement: Digest,
}

/// Everything the source plan digest is computed from and, with `native` and `kernel`,
/// the approval digest of one command class. `None` for a tool means the class never runs
/// it. Nothing in the record is trusted: both digests are recomputed.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct PlanRecord {
    pub schema: String,
    pub root: String,
    pub operation: String,
    pub profile: String,
    pub toolchain: Digest,
    pub recipe: Option<(String, String)>,
    pub locked: bool,
    pub lock_input: Option<Digest>,
    pub source_lock: Option<Digest>,
    pub replaced: Vec<ReplacedInput>,
    pub packages: Vec<PackageInputs>,
    pub native: Option<NativeTools>,
    pub kernel: Option<KernelIdentity>,
}

/// One named input whose value differs between two plan records.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub(crate) struct PlanChange {
    pub input: String,
    pub old: Option<String>,
    pub new: Option<String>,
    pub first_affected_step: Step,
}

impl PlanRecord {
    fn graph(&self) -> Digest {
        let packages: Vec<_> = self
            .packages
            .iter()
            .map(|p| json!([p.name, p.source(), p.policy, p.edges]))
            .collect();
        let mut record = vec![
            json!("makoto.package-graph.v1"),
            json!(self.root),
            json!(packages),
        ];
        if let Some(lock) = self.source_lock {
            record.push(json!(["source-lock", lock]));
        }
        // A replaced graph never shares a digest with the graph its lock or manifests
        // select, even when the replacement bytes are identical to the displaced ones.
        if !self.replaced.is_empty() {
            let replaced: Vec<_> = self
                .replaced
                .iter()
                .map(|r| {
                    let displaced = r.displaced.map_or(json!("absent"), |d| json!(d));
                    json!([r.package, displaced, r.replacement])
                })
                .collect();
            record.push(json!(["replaced", replaced]));
        }
        record_digest(DigestKind::SourceTree, Value::Array(record))
    }

    /// The portable source plan digest: identical on every host for the same inputs.
    pub fn digest(&self) -> Digest {
        record_digest(
            DigestKind::Recipe,
            json!({
                "schema": PLAN_SCHEMA,
                "graph": self.graph(),
                "operation": self.operation,
                "profile": self.profile,
                "toolchain": self.toolchain,
                "recipe": self.recipe,
                "locked": self.locked,
                "lock_input": self.lock_input,
            }),
        )
    }

    /// The approval digest: the source plan digest bound to the identity of every external
    /// tool this record's command class may run, with null for each tool it never runs.
    pub fn approval_digest(&self) -> Digest {
        self.display_approval(self.digest())
    }

    /// Command classes shown in one report share the source plan. Only the
    /// measured tool fields differ. Approval checks always recompute the plan.
    pub(crate) fn display_approval(&self, plan: Digest) -> Digest {
        record_digest(
            DigestKind::Recipe,
            json!({
                "schema": APPROVAL_SCHEMA,
                "plan": plan,
                "native": self.native,
                "kernel": self.kernel,
            }),
        )
    }

    pub fn services_recipe(&self) -> bool {
        self.unix_provider_recipe()
            || self.recipe.as_ref().is_some_and(|(id, _)| id == makoto_cgen::recipe::SERVICES_RECIPE_ID
                || cfg!(windows) && id == makoto_cgen::recipe::WINDOWS_CRYPTO_RECIPE_ID)
    }

    /// Whether this is a macOS or Linux release with the static OpenSSL provider.
    fn unix_provider_recipe(&self) -> bool {
        self.recipe.as_ref().is_some_and(|(id, _)| id == makoto_cgen::recipe::UNIX_CRYPTO_RECIPE_ID)
    }

    pub fn release(&self) -> bool {
        self.operation == "release"
    }

    /// What the native identity of this record binds for sources that name `needs`. The
    /// words of a source can name BLS signing that the program never calls, and the static
    /// OpenSSL provider holds none. A program that calls it is refused when its release
    /// recipe is selected (`native::release_recipe`).
    pub fn bound_needs(&self, needs: HostNeeds) -> HostNeeds {
        if self.unix_provider_recipe() { needs.without_bls() } else { needs }
    }

    /// Bind runtime headers for checked builds and the 0.2 services releases. A
    /// development build can link installed archives, a release only a static provider.
    pub fn links_host_libraries(&self) -> bool {
        !self.release() || self.services_recipe()
    }

    /// Parse a record written by `plan --emit`. Any JSON layout is accepted; the digests
    /// are recomputed from the values.
    pub fn parse(bytes: &[u8]) -> Result<Self, String> {
        let record: Self = serde_json::from_slice(bytes).map_err(|e| e.to_string())?;
        if record.schema != RECORD_SCHEMA {
            return Err(format!(
                "unsupported plan record schema `{}` (expected `{RECORD_SCHEMA}`)",
                record.schema
            ));
        }
        Ok(record)
    }

    pub fn canonical(&self) -> String {
        to_canonical(&serde_json::to_value(self).expect("serializable plan record"))
            .expect("canonical plan record")
    }

    /// Every named input with its displayed value and the first step it affects.
    fn named(&self) -> BTreeMap<String, (String, Step)> {
        let mut out = BTreeMap::new();
        let mut add = |name: String, value: String, step: Step| {
            out.insert(name, (value, step));
        };
        add("root".into(), self.root.clone(), Step::Check);
        add("operation".into(), self.operation.clone(), Step::Check);
        add("Makoto toolchain".into(), self.toolchain.to_string(), Step::Check);
        add("proof profile".into(), self.profile.clone(), Step::Goals);
        add("locked mode".into(), self.locked.to_string(), Step::Goals);
        if let Some(lock) = self.lock_input {
            add("Kamotsu.lock".into(), lock.to_string(), Step::Goals);
        }
        if let Some(lock) = self.source_lock {
            add(crate::sources::LOCK_FILE.into(), lock.to_string(), Step::Check);
        }
        for r in &self.replaced {
            let displaced = r.displaced.map_or_else(|| "absent".to_owned(), |d| d.to_string());
            add(
                format!("replacement of {}", r.package),
                format!("{displaced} → {}", r.replacement),
                Step::Check,
            );
        }
        if let Some((id, target)) = &self.recipe {
            add("target recipe".into(), format!("{id} for {target}"), Step::Native);
        }
        if let Some(n) = &self.native {
            for (name, value) in [
                ("native recipe", n.recipe),
                ("compiler", n.compiler),
                ("linker", n.linker),
                ("SDK", n.sdk),
                ("native import inspector", n.inspector),
            ] {
                add(name.into(), value.to_string(), Step::Native);
            }
            for library in &n.host_libraries {
                add(format!("host library {} headers", library.name), library.headers.to_string(), Step::Native);
                for (path, digest) in &library.libraries {
                    add(format!("host library {} {path}", library.name), digest.to_string(), Step::Native);
                }
            }
            if let Some(headers) = n.host_runtime {
                add("host runtime headers".into(), headers.to_string(), Step::Native);
            }
        }
        if let Some(k) = &self.kernel {
            add("Lean kernel".into(), format!("{} {} {}", k.name, k.version, k.build), Step::Goals);
        }
        for p in &self.packages {
            for (path, file) in &p.files {
                let name = if p.name == self.root {
                    path.clone()
                } else {
                    format!("dependencies/{}/{path}", p.name)
                };
                let step = if name.starts_with("proofs/") || name.contains("/proofs/") {
                    Step::Search
                } else {
                    Step::Check
                };
                add(name, file.to_string(), step);
            }
            add(format!("policy of {}", p.name), p.policy.to_string(), Step::Check);
            for (to, requested) in &p.edges {
                add(format!("dependency {} → {to}", p.name), requested.to_string(), Step::Check);
            }
        }
        out
    }

    /// The named inputs that differ from `previous`, first affected step first.
    pub fn changes_since(&self, previous: &PlanRecord) -> Vec<PlanChange> {
        let old = previous.named();
        let new = self.named();
        let mut changes = Vec::new();
        visit_inputs(&old, &new, |name, before, after| {
            if before.map(|v| &v.0) != after.map(|v| &v.0) {
                changes.push(PlanChange {
                    input: name.to_owned(),
                    old: before.map(|v| v.0.clone()),
                    new: after.map(|v| v.0.clone()),
                    first_affected_step: after.or(before).expect("named in one record").1,
                });
            }
        });
        changes.sort_by(|a, b| {
            (a.first_affected_step, &a.input).cmp(&(b.first_affected_step, &b.input))
        });
        changes
    }
}

#[derive(Debug)]
pub(crate) struct PlanInputs {
    /// File names are logical paths relative to this root. Imported files carry their owner.
    pub files: BTreeMap<String, Digest>,
    pub sources: BTreeMap<String, Digest>,
    root: String,
    packages: Vec<PackageInputs>,
    replaced: Vec<ReplacedInput>,
    pub profile: Profile,
    closed_tests: bool,
    pub profile_origin: &'static str,
    pub language: ofuda::Language,
    library: bool,
    runtime_grant: bool,
    host: HostNeeds,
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
            let inputs = PackageInputs {
                name: name.clone(),
                files: file_digests(node)
                    .into_iter()
                    .map(|(path, d)| (path.to_owned(), d))
                    .collect(),
                policy: node.policy.digest(),
                edges: node
                    .edges
                    .iter()
                    .map(|e| (e.package.clone(), e.requested.clone()))
                    .collect(),
            };
            sources.insert(name.clone(), inputs.source());
            for (path, digest) in &inputs.files {
                let logical = if *name == graph.root {
                    path.clone()
                } else {
                    format!("dependencies/{name}/{path}")
                };
                files.insert(logical, *digest);
            }
            packages.push(inputs);
        }
        let source_lock = graph
            .source_lock
            .as_ref()
            .map(|lock| lock.digest().expect("canonical source lock"));
        if let Some(lock_digest) = source_lock {
            files.insert(crate::sources::LOCK_FILE.to_owned(), lock_digest);
        }
        Self {
            files,
            sources,
            root: graph.root.clone(),
            packages,
            replaced: graph
                .replaced
                .iter()
                .map(|r| ReplacedInput {
                    package: r.package.clone(),
                    displaced: r.old.as_ref().map(|old| old.source),
                    replacement: r.new_source,
                })
                .collect(),
            source_lock,
            profile,
            profile_origin,
            closed_tests: Profile::closed_tests(&root.snapshot, &root.manifest),
            language: root.manifest.language,
            library: root.manifest.library.is_some(),
            runtime_grant: root.manifest.runtime_config().is_some(),
            host: host_needs(graph),
            lock: root
                .snapshot
                .lock()
                .map(|bytes| digest(DigestKind::Source, bytes)),
        }
    }

    pub fn library(&self) -> bool {
        self.library
    }

    /// The native checker version follows the language even before the front
    /// end regenerates the obligations (and when the producer is a fallback).
    pub fn profile_name(&self, profile: Profile) -> &'static str {
        match (profile, self.language) {
            (Profile::Linear, _) if self.closed_tests => crate::native_proof::PROFILE_5,
            (Profile::Linear, ofuda::Language::V0_2) => crate::native_proof::PROFILE_4,
            _ => profile.as_str(),
        }
    }

    /// The installed libraries a checked native build of this graph may link, decided
    /// from its module sources.
    pub fn host_needs(&self) -> HostNeeds {
        self.host
    }

    /// The complete record of the source plan, without tool identities. A locked release
    /// also binds the exact lock bytes it is asked to enforce.
    pub fn record(&self, release: bool, requested: Option<Profile>, locked: bool) -> PlanRecord {
        let native = makoto_cgen::Target::native().is_some();
        let services = release && self.runtime_grant && self.host == HostNeeds::thread() && native;
        let provider = release && self.runtime_grant && (self.host.tls() || self.host.crypto());
        PlanRecord {
            schema: RECORD_SCHEMA.into(),
            root: self.root.clone(),
            operation: if release { "release" } else { "build" }.into(),
            profile: self.profile_name(requested.unwrap_or(self.profile)).into(),
            toolchain: crate::identity::build_digest(),
            recipe: (!self.library).then(|| {
                (
                    if provider && cfg!(windows) { makoto_cgen::recipe::WINDOWS_CRYPTO_RECIPE_ID }
                    else if provider && native { makoto_cgen::recipe::UNIX_CRYPTO_RECIPE_ID }
                    else if services { makoto_cgen::recipe::SERVICES_RECIPE_ID }
                    else { makoto_cgen::recipe::RECIPE_ID }.to_owned(),
                    makoto_cgen::recipe::TARGET_NAME.to_owned(),
                )
            }),
            locked,
            lock_input: if locked { self.lock } else { None },
            source_lock: self.source_lock,
            replaced: self.replaced.clone(),
            packages: self.packages.clone(),
            native: None,
            kernel: None,
        }
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;

    #[test]
    fn the_planned_native_profile_matches_the_language_before_replay() {
        let mut inputs = PlanInputs {
            files: BTreeMap::new(), sources: BTreeMap::new(), root: "app".into(),
            packages: vec![], replaced: vec![], profile: Profile::Linear, profile_origin: "default",
            closed_tests: false, language: ofuda::Language::V0_1, library: false, runtime_grant: false,
            host: HostNeeds::default(), lock: None, source_lock: None,
        };
        let old = inputs.record(true, None, false);
        assert_eq!(old.profile, "makoto-linear/3");
        inputs.language = ofuda::Language::V0_2;
        for release in [false, true] {
            let next = inputs.record(release, None, false);
            assert_eq!(next.profile, "makoto-linear/4");
            assert_eq!(next.recipe, old.recipe);
            assert_ne!(next.digest(), old.digest());
        }
        inputs.runtime_grant = true;
        inputs.host = HostNeeds::thread();
        let runtime = inputs.record(true, None, false);
        assert_eq!(runtime.services_recipe(), makoto_cgen::Target::native().is_some());
        assert!(!inputs.record(false, None, false).services_recipe());

        // TLS or cryptography selects the recipe with the static provider, in a release
        // with a runtime grant only. The provider holds no blst, so its plan binds none.
        use makoto_cgen::recipe::{RECIPE_ID, UNIX_CRYPTO_RECIPE_ID, WINDOWS_CRYPTO_RECIPE_ID};
        let id = |record: &PlanRecord| record.recipe.as_ref().unwrap().0.clone();
        let unix = makoto_cgen::Target::native().is_some_and(|target| !target.is_windows());
        let expected = if unix { UNIX_CRYPTO_RECIPE_ID } else if cfg!(windows) { WINDOWS_CRYPTO_RECIPE_ID } else { RECIPE_ID };
        for op in [HostOp::TlsVerified, HostOp::ChachaSeal, HostOp::BlsSign] {
            inputs.host = HostNeeds::of(op);
            let release = inputs.record(true, None, false);
            assert_eq!(id(&release), expected);
            assert_eq!(release.services_recipe(), makoto_cgen::Target::native().is_some());
            assert_eq!(release.links_host_libraries(), release.services_recipe());
            assert_eq!(release.bound_needs(inputs.host).bls(), inputs.host.bls() && !unix);
            let checked = inputs.record(false, None, false);
            assert_eq!(id(&checked), RECIPE_ID);
            assert_eq!(checked.bound_needs(inputs.host), inputs.host);
        }
        inputs.host = HostNeeds::thread();
        assert_eq!(inputs.record(true, None, false).digest(), runtime.digest());
        assert_eq!(runtime.bound_needs(inputs.host), inputs.host);
        inputs.host = HostNeeds::of(HostOp::TlsVerified);
        inputs.runtime_grant = false;
        assert_eq!(id(&inputs.record(true, None, false)), RECIPE_ID);
    }

    #[test]
    fn a_package_granted_thread_binds_the_runtime_units() {
        let manifest = |toolchain: &str, caps: &str| {
            let text = format!(
                "[package]\nname = \"p\"\nversion = \"0.1.0\"\nedition = \"2027\"\n\n[toolchain]\n{toolchain}\n\n[dependencies]\n\n\
                 [verification]\nmemory_safety = \"required\"\narithmetic_safety = \"required\"\n\
                 functional_correctness = \"required\"\nconcurrency_safety = \"required\"\n\n[capabilities]\n{caps}"
            );
            ofuda::parse_manifest(&text, makoto_base::FileId(0)).unwrap_or_else(|d| panic!("{:?}", d.iter().map(|x| x.message.clone()).collect::<Vec<_>>()))
        };
        let v01 = "makoto = \"0.1.0\"";
        let v02 = "makoto = \"0.2.0\"\nproof_profile = \"makoto-linear/4\"";
        assert_eq!(manifest_host_needs(&manifest(v01, "io = true\n")), HostNeeds::default());
        assert_eq!(manifest_host_needs(&manifest(v02, "io = true\nalloc = true\n")), HostNeeds::default());
        assert_eq!(manifest_host_needs(&manifest(v02, "alloc = true\nthread = true\n")), HostNeeds::thread());
        assert!(HostNeeds::thread().runtime());
    }

    pub(crate) fn sample() -> PlanRecord {
        let file = |text: &str| digest(DigestKind::Source, text.as_bytes());
        PlanRecord {
            schema: RECORD_SCHEMA.into(),
            root: "app".into(),
            operation: "release".into(),
            profile: "makoto-linear/3".into(),
            toolchain: file("toolchain"),
            recipe: Some(("cc-macos-arm64/1".into(), "arm64-apple-macos".into())),
            locked: true,
            lock_input: Some(file("lock")),
            source_lock: Some(file("source lock")),
            replaced: Vec::new(),
            packages: vec![
                PackageInputs {
                    name: "app".into(),
                    files: BTreeMap::from([
                        ("Kamotsu.toml".into(), file("manifest")),
                        ("src/main.mkt".into(), file("main")),
                    ]),
                    policy: file("app policy"),
                    edges: vec![("leaf".into(), DependencyRequest::Path("../leaf".into()))],
                },
                PackageInputs {
                    name: "leaf".into(),
                    files: BTreeMap::from([("src/leaf.mkt".into(), file("leaf"))]),
                    policy: file("leaf policy"),
                    edges: Vec::new(),
                },
            ],
            native: None,
            kernel: None,
        }
    }

    /// The record keeps the digest formula that predates it, value for value.
    #[test]
    fn record_digest_reproduces_the_original_plan_formula() {
        let r = sample();
        let snapshot = |p: &PackageInputs| {
            let files: Vec<(&str, Digest)> = p.files.iter().map(|(k, v)| (k.as_str(), *v)).collect();
            record_digest(DigestKind::SourceTree, json!(["makoto.package-snapshot.v1", files]))
        };
        let packages: Vec<Value> = r
            .packages
            .iter()
            .map(|p| {
                let edges: Vec<_> = p.edges.iter().map(|(a, b)| (a, b)).collect();
                json!([&p.name, snapshot(p), p.policy, edges])
            })
            .collect();
        let graph = record_digest(
            DigestKind::SourceTree,
            Value::Array(vec![
                json!("makoto.package-graph.v1"),
                json!("app"),
                json!(packages),
                json!(["source-lock", r.source_lock.unwrap()]),
            ]),
        );
        let expected = record_digest(
            DigestKind::Recipe,
            json!({
                "schema": "makoto.package-plan.v1",
                "graph": graph,
                "operation": "release",
                "profile": "makoto-linear/3",
                "toolchain": r.toolchain,
                "recipe": Some(["cc-macos-arm64/1", "arm64-apple-macos"]),
                "locked": true,
                "lock_input": r.lock_input,
            }),
        );
        assert_eq!(r.digest(), expected);
        let approval = record_digest(
            DigestKind::Recipe,
            json!({ "schema": "makoto.package-plan.approval.v1", "plan": expected, "native": null, "kernel": null }),
        );
        assert_eq!(r.approval_digest(), approval);
    }

    #[test]
    fn emitted_record_round_trips_and_names_each_changed_input() {
        let original = sample();
        let parsed = PlanRecord::parse(original.canonical().as_bytes()).unwrap();
        assert_eq!(parsed, original);
        assert_eq!(parsed.digest(), original.digest());

        let mut edited = original.clone();
        edited.packages[1]
            .files
            .insert("src/leaf.mkt".into(), digest(DigestKind::Source, b"other"));
        assert_ne!(edited.digest(), original.digest());
        let changes = edited.changes_since(&original);
        assert_eq!(changes.len(), 1);
        assert_eq!(changes[0].input, "dependencies/leaf/src/leaf.mkt");
        assert_eq!(changes[0].first_affected_step, Step::Check);

        // Replacing a package with identical bytes still changes the plan, and the
        // displaced identity is bound: "absent" differs from any selected source.
        let leaf = original.packages[1].source();
        let mut replaced = original.clone();
        replaced.replaced = vec![ReplacedInput { package: "leaf".into(), displaced: Some(leaf), replacement: leaf }];
        assert_ne!(replaced.digest(), original.digest());
        let mut absent = replaced.clone();
        absent.replaced[0].displaced = None;
        assert_ne!(absent.digest(), replaced.digest());
        assert_eq!(
            replaced.changes_since(&original)[0].input,
            "replacement of leaf"
        );

        let tool = |s: &[u8]| digest(DigestKind::Tool, s);
        let mut resolved = original.clone();
        resolved.native = Some(NativeTools {
            recipe: tool(b"recipe"),
            compiler: tool(b"cc"),
            linker: tool(b"ld"),
            sdk: tool(b"sdk"),
            inspector: tool(b"dyld_info"),
            host_libraries: Vec::new(),
            host_runtime: None,
        });
        assert_eq!(resolved.digest(), original.digest());
        assert_ne!(resolved.approval_digest(), original.approval_digest());
        let first = resolved.approval_digest();
        // A plan without host operations keeps the approval formula that predates the
        // host fields.
        let native = json!({
            "recipe": tool(b"recipe"), "compiler": tool(b"cc"), "linker": tool(b"ld"),
            "sdk": tool(b"sdk"), "inspector": tool(b"dyld_info"),
        });
        assert_eq!(
            first,
            record_digest(
                DigestKind::Recipe,
                json!({ "schema": "makoto.package-plan.approval.v1", "plan": original.digest(), "native": native, "kernel": null }),
            )
        );
        assert!(!resolved.canonical().contains("host_libraries") && !resolved.canonical().contains("host_runtime"));
        resolved.native.as_mut().unwrap().sdk = tool(b"another sdk");
        assert_ne!(resolved.approval_digest(), first);
        let mut lean = original.clone();
        lean.kernel = Some(KernelIdentity { name: "lean4".into(), version: "4.30.0".into(), build: tool(b"lean") });
        assert_eq!(lean.digest(), original.digest());
        assert_ne!(lean.approval_digest(), original.approval_digest());
        assert_eq!(lean.changes_since(&original)[0].input, "Lean kernel");

        let mut wrong = serde_json::to_value(&original).unwrap();
        wrong["schema"] = json!("makoto.package-plan.record.v0");
        assert!(PlanRecord::parse(wrong.to_string().as_bytes()).is_err());
        let mut extra = serde_json::to_value(&original).unwrap();
        extra["digest"] = json!(original.digest());
        assert!(PlanRecord::parse(extra.to_string().as_bytes()).is_err());
    }

    pub(crate) fn fake_tools() -> NativeTools {
        let tool = |s: &[u8]| digest(DigestKind::Tool, s);
        NativeTools {
            recipe: tool(b"recipe"),
            compiler: tool(b"cc"),
            linker: tool(b"ld"),
            sdk: tool(b"sdk"),
            inspector: tool(b"dyld_info"),
            host_libraries: Vec::new(),
            host_runtime: None,
        }
    }

    // The needs of a program with one operation of each kind.
    pub(crate) fn of_files() -> HostNeeds {
        HostNeeds::of(HostOp::Open)
    }

    pub(crate) fn of_crypto() -> HostNeeds {
        HostNeeds::of(HostOp::ChachaSeal)
    }

    pub(crate) fn of_bls() -> HostNeeds {
        HostNeeds::of(HostOp::BlsSign)
    }

    /// What a checked build of a of_bls() signer reads beyond the recipe, with a stand-in
    /// for the header inventory whose content is `headers`.
    pub(crate) fn fake_host_inputs(name: &str, archive: &[u8], headers: &[u8]) -> Result<HostInputs, makoto_base::Diagnostics> {
        let measured = fake_measurement(name, archive)?.with_stand_in_inventory(of_bls(), headers)?;
        HostInputs::measured(&measured)
    }

    /// Two prefixes holding an OpenSSL and a blst. `archive` is the blst archive.
    pub(crate) fn fake_host_libraries(name: &str, archive: &[u8]) -> Result<Vec<HostLibraryIdentity>, makoto_base::Diagnostics> {
        fake_measurement(name, archive).map(|m| m.libraries().iter().map(HostLibraryIdentity::measured).collect())
    }

    fn fake_measurement(name: &str, archive: &[u8]) -> Result<makoto_cgen::HostLibraries, makoto_base::Diagnostics> {
        let root = std::env::temp_dir().join(format!("kamotsu-host-libraries-{}-{name}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let write = |path: &str, bytes: &[u8]| {
            let path = root.join(path);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, bytes).unwrap();
        };
        for header in ["ssl.h", "evp.h"] {
            write(&format!("ssl/include/openssl/{header}"), header.as_bytes());
        }
        write("ssl/lib/libcrypto.a", b"crypto archive");
        write("blst/include/blst.h", b"blst");
        write("blst/include/blst_aux.h", b"aux");
        if !archive.is_empty() {
            write("blst/lib/libblst.a", archive);
        }
        let prefixes = makoto_cgen::HostPrefixes { openssl: vec![root.join("ssl")], blst: vec![root.join("blst")] };
        let measured = makoto_cgen::HostLibraries::measure(of_bls(), &prefixes);
        std::fs::remove_dir_all(&root).unwrap();
        measured
    }

    /// Item R3: the installed libraries a checked build links are in its approval digest.
    #[test]
    fn two_prefixes_with_different_archives_have_different_approval_digests() {
        let mut build = sample();
        build.operation = "build".into();
        let with = |name: &str, archive: &[u8]| {
            let mut record = build.clone();
            record.native = Some(NativeTools { host_libraries: fake_host_libraries(name, archive).unwrap(), ..fake_tools() });
            record
        };
        let (a, same, other) = (with("a", b"archive one"), with("b", b"archive one"), with("c", b"archive two"));
        // The prefix is not an input: the same bytes elsewhere are the same approval.
        assert_eq!(a.approval_digest(), same.approval_digest());
        assert_eq!(a.canonical(), same.canonical());
        // Other archive bytes are another approval, and the changed file is named.
        assert_ne!(a.approval_digest(), other.approval_digest());
        let changes = other.changes_since(&a);
        assert_eq!(changes.len(), 1, "{changes:?}");
        assert_eq!(changes[0].input, "host library blst lib/libblst.a");
        assert_eq!(changes[0].first_affected_step, Step::Native);
        // The libraries are tool identities: the portable source plan digest ignores them,
        // and a record without them is a different approval.
        assert_eq!(a.digest(), build.digest());
        let mut none = a.clone();
        none.native = Some(fake_tools());
        assert_ne!(none.approval_digest(), a.approval_digest());
        let names: Vec<_> = a.changes_since(&none).into_iter().map(|c| c.input).collect();
        assert_eq!(
            names,
            ["host library blst headers", "host library blst lib/libblst.a", "host library openssl headers", "host library openssl lib/libcrypto.a"]
        );
        // The record round-trips, and one written before the field existed still parses.
        assert_eq!(PlanRecord::parse(a.canonical().as_bytes()).unwrap(), a);
        assert_eq!(PlanRecord::parse(none.canonical().as_bytes()).unwrap(), none);
        // A library that cannot be found is an error, never an empty identity.
        assert!(fake_host_libraries("missing", b"").is_err());
    }

    /// Item R3: the SDK and compiler headers the host runtime's sources read are in the
    /// approval digest of a checked build, whether or not it links a library.
    #[test]
    fn two_header_inventories_have_different_approval_digests() {
        let mut build = sample();
        build.operation = "build".into();
        let with = |host: HostInputs| {
            let mut record = build.clone();
            let mut native = fake_tools();
            native.bind_host(host);
            record.native = Some(native);
            record
        };
        let signer = |name: &str, headers: &[u8]| with(fake_host_inputs(name, b"archive one", headers).unwrap());
        let (a, same, other) = (signer("headers-a", b"one"), signer("headers-b", b"one"), signer("headers-c", b"two"));
        assert_eq!(a.approval_digest(), same.approval_digest());
        // The same libraries and other header bytes: another approval, and the one
        // changed input is the runtime's headers.
        assert_eq!(a.native.as_ref().unwrap().host_libraries, other.native.as_ref().unwrap().host_libraries);
        assert_ne!(a.approval_digest(), other.approval_digest());
        let changes = other.changes_since(&a);
        assert_eq!(changes.len(), 1, "{changes:?}");
        assert_eq!(changes[0].input, "host runtime headers");
        assert_eq!(changes[0].first_affected_step, Step::Native);
        assert_eq!(a.digest(), build.digest());
        // A program that only opens files links no library and binds the headers alone.
        let prefixes = makoto_cgen::HostPrefixes { openssl: Vec::new(), blst: Vec::new() };
        let files = |headers: &[u8]| {
            let measured = makoto_cgen::HostLibraries::measure(of_files(), &prefixes).unwrap().with_stand_in_inventory(of_files(), headers).unwrap();
            with(HostInputs::measured(&measured).unwrap())
        };
        let (plain, changed) = (files(b"one"), files(b"two"));
        assert!(plain.native.as_ref().unwrap().host_libraries.is_empty());
        assert_ne!(plain.approval_digest(), changed.approval_digest());
        assert_eq!(changed.changes_since(&plain).into_iter().map(|c| c.input).collect::<Vec<_>>(), ["host runtime headers"]);
        let mut none = plain.clone();
        none.native = Some(fake_tools());
        assert_ne!(none.approval_digest(), plain.approval_digest());
        // The record round-trips, and a measurement without an inventory is an error.
        assert_eq!(PlanRecord::parse(plain.canonical().as_bytes()).unwrap(), plain);
        assert_eq!(PlanRecord::parse(a.canonical().as_bytes()).unwrap(), a);
        assert!(plain.canonical().contains("host_runtime") && !plain.canonical().contains("host_libraries"));
        assert!(HostInputs::measured(&makoto_cgen::HostLibraries::measure(of_files(), &prefixes).unwrap()).is_err());
    }

    #[test]
    fn host_scan_covers_each_operation_in_both_languages() {
        for services in [false, true] {
            for &op in HostOp::ALL {
                let expected = if services || !op.is_02() { HostNeeds::of(op) } else { HostNeeds::default() };
                let source = format!("fn main() {{ {}(); }}", op.name());
                assert_eq!(source_host_needs(source.as_bytes(), services), expected, "{op:?}");
                let mut invalid = source.into_bytes();
                invalid.push(0xff);
                assert_eq!(source_host_needs(&invalid, services), expected, "{op:?}");
            }
            let heap = makoto_core::HeapOp::VecEnvCopy.name();
            let expected = if services { HostNeeds::thread() } else { HostNeeds::default() };
            assert_eq!(source_host_needs(heap.as_bytes(), services), expected);
            assert_eq!(source_host_needs(format!("// {heap}").as_bytes(), services), HostNeeds::default());
        }
    }

    #[test]
    fn host_needs_are_read_from_identifier_tokens() {
        let needs = |text: &str| source_host_needs(text.as_bytes(), false);
        let none = HostNeeds::default();
        let bls = of_bls();
        assert_eq!(needs("fn main() uses io { os_bls_sign(&k, &m, 3, &d, &a, &mut out); }\n"), bls);
        assert_eq!(needs("fn f() uses io { let n = os_tls_connect(h, &a, 1, &b, 1); }\n"), HostNeeds::of(HostOp::TlsConnect));
        assert_eq!(needs("fn f() uses io { os_chacha_seal(&k, &n, &a, 0, &p, 0, &mut c); os_read(h, &mut b, 0, 1); }\n"), of_crypto());
        // Other host operations need the host runtime and no library. The byte wipe is
        // compiled into the program and needs neither.
        assert_eq!(needs("fn f() uses io { os_read(h, &mut b, 0, 1); os_random(&mut b, 4); }\n"), of_files());
        assert_eq!(needs("fn f() uses io { os_wipe(&mut b); }\n"), none);
        // Comments, strings and longer names need nothing.
        assert_eq!(needs("// os_bls_sign signs\nfn f() -> u8 { 1 }\n"), none);
        assert_eq!(needs("fn f() -> u8 { let text = \"os_bls_sign\"; 1 }\n"), none);
        assert_eq!(needs("fn my_os_bls_sign() -> u8 { os_bls_sign2() }\n"), none);
        // The scan errs toward a library: a name that is not called still counts, and a
        // text the lexer rejects keeps every word.
        assert_eq!(needs("fn f() -> u8 { let os_bls_sign = 1; os_bls_sign }\n"), bls);
        assert_eq!(needs("fn f() -> u8 { \"unterminated os_bls_sign\n"), bls);
        assert_eq!(source_host_needs(b"\xff os_bls_sign \xfe", false), bls);
        assert_eq!(source_host_needs(b"os_env_get", false), HostNeeds::default());
        assert_eq!(source_host_needs(b"os_env_get", true), HostNeeds::thread());
    }
}
