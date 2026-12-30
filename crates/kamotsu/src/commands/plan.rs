//! Inspect the path dependency graph and the requirements for building its selected root.

use super::{exit_for, write_atomic, Ctx, FAILURE, SUCCESS};
use crate::approval::{self, Class, Tools};
use crate::package::graph::{self, DependencyRequest, Edge, Graph, Node};
use crate::package::plan::{source_digest, PlanInputs, PlanRecord};
use crate::proof_profile::Profile;
use crate::report::Format;
use makoto_base::{Diagnostic, Digest, SourceMap, Span};
use num_bigint::BigUint;
use serde::Serialize;
use serde_json::{json, Value};
use sha2::{Digest as _, Sha256};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::io::{ErrorKind, Write};
use std::path::PathBuf;

fn discover(ctx: &Ctx) -> Result<Graph, i32> {
    graph::discover_replaced(&ctx.root, &ctx.request.replace).map_err(|err| {
        ctx.diags(&err.diagnostics, &err.map);
        exit_for(&err.diagnostics)
    })
}

#[derive(Serialize)]
struct Declaration<'a> {
    from: &'a str,
    to: &'a str,
    requested: &'a str,
    #[serde(skip_serializing_if = "Option::is_none")]
    registry: Option<&'a str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    selected_version: Option<&'a str>,
    /// The content digest of the package this declaration selects in this root.
    selected_source: Digest,
    /// Whether a local replacement supplies the selected package.
    replaced: bool,
    field: String,
    manifest: String,
    line: usize,
    column: usize,
}

impl<'a> Declaration<'a> {
    fn new(graph: &'a Graph, selected_source: Digest, node: &'a Node, edge: &'a Edge) -> Self {
        let (key, requested, registry, selected_version) = match &edge.requested {
            DependencyRequest::Path(path) => ("path", path.as_str(), None, None),
            DependencyRequest::Registry(req) => (
                "version",
                req.version.as_str(),
                Some(req.registry.as_str()),
                Some(graph.nodes[&edge.package].manifest.version.as_str()),
            ),
        };
        Self {
            from: &node.manifest.name,
            to: &edge.package,
            requested,
            registry,
            selected_version,
            selected_source,
            replaced: graph.replaced.iter().any(|r| r.package == edge.package),
            field: format!("dependencies.{}.{key}", edge.package),
            manifest: node.directory.join("Kamotsu.toml").display().to_string(),
            line: edge.line,
            column: edge.column,
        }
    }

    fn show(&self, ctx: &Ctx) {
        let selection = match (self.registry, self.selected_version) {
            (Some(registry), Some(version)) => {
                format!(" (registry {registry}, selected {version})")
            }
            _ => String::new(),
        };
        let replaced = if self.replaced { " (replaced)" } else { "" };
        ctx.reporter.text(format!(
            "  {} → {}{replaced}  {}:{}:{}  {} = {:?}{selection}\n",
            self.from, self.to, self.manifest, self.line, self.column, self.field, self.requested
        ));
    }
}

/// Show each replacement with the old and new identities and every declaration it now
/// satisfies. The JSON form is the same record in `plan` and `why`.
fn replacements(ctx: &Ctx, graph: &Graph) -> Vec<Value> {
    let human = ctx.reporter.format() == Format::Human;
    if human && !graph.replaced.is_empty() {
        ctx.reporter.text("\nReplacements (a replaced plan is never released or locked)\n");
    }
    let mut records = Vec::new();
    for r in &graph.replaced {
        let declarations: Vec<_> = graph
            .nodes
            .values()
            .flat_map(|node| {
                node.edges
                    .iter()
                    .filter(|edge| edge.package == r.package)
                    .map(move |edge| Declaration::new(graph, r.new_source, node, edge))
            })
            .collect();
        let pin = graph.source_lock.as_ref().and_then(|lock| lock.packages.get(&r.package));
        if human {
            let (old_version, old_source) = match &r.old {
                Some(old) => (
                    old.version.as_str(),
                    format!("{}  ({})", old.source, old.directory.display()),
                ),
                None => ("absent", "absent (the unreplaced graph selects no such package)".to_owned()),
            };
            ctx.reporter.text(format!(
                "  {} {old_version} → {}  {}\n    old source  {old_source}\n    new source  {}\n",
                r.package,
                r.new_version,
                r.directory.display(),
                r.new_source
            ));
            if let Some(pin) = pin {
                ctx.reporter.text(format!("    replaces git  {} at {}\n", pin.url, pin.revision));
            }
            ctx.reporter.text(format!("    declarations selecting the replacement ({})\n", declarations.len()));
            for declaration in &declarations {
                ctx.reporter.text("  ");
                declaration.show(ctx);
            }
            continue;
        }
        records.push(json!({
            "package": r.package,
            "directory": r.directory.display().to_string(),
            "old_directory": r.old.as_ref().map(|old| old.directory.display().to_string()),
            "old_version": r.old.as_ref().map(|old| old.version.clone()),
            "new_version": r.new_version,
            "old_source_digest": r.old.as_ref().map(|old| old.source.to_string()),
            "new_source_digest": r.new_source.to_string(),
            "replaced_pin": pin,
            "declarations": declarations,
        }));
    }
    records
}

fn build_steps(release: bool, library: bool) -> Vec<&'static str> {
    let mut steps = vec![
        "check linked sources and capability grants",
        "generate proof obligations and check the assumption ledger",
        "produce and replay evidence",
        "check source policies",
    ];
    match (library, release) {
        (true, true) => {
            steps.push("regenerate the canonical Core library artifact and compare bytes")
        }
        (false, true) => {
            steps.push("emit release C, build in two fresh directories and compare executables")
        }
        (false, false) => steps.push("emit checked code and link the debug executable"),
        (true, false) => {}
    }
    if release {
        steps.extend([
            "evaluate the bootstrap floor and package policies",
            "publish artifact, Ofuda and evidence",
        ]);
    }
    steps
}

/// Host settings that come from the environment. They never enter a plan digest.
fn settings(ctx: &Ctx, lean: bool) -> Value {
    let (jobs, jobs_origin) = crate::prove::jobs_setting();
    let (native, native_origin) = crate::prove::cache_setting(&ctx.root, Profile::Linear);
    let (budget, budget_origin) = crate::witness_cache::budget_setting();
    let store = native.map(|root| crate::witness_cache::store_path(&root).display().to_string());
    let mut settings = json!({
        "jobs": { "value": jobs, "origin": jobs_origin },
        "native_witness_store": { "value": store, "origin": native_origin },
        "witness_store_bytes": { "value": budget, "origin": budget_origin },
    });
    let lean_cache = lean.then(|| crate::prove::cache_setting(&ctx.root, Profile::Lean));
    if let Some((cache, origin)) = &lean_cache {
        settings["lean_evidence_cache"] = json!({
            "value": cache.as_ref().map(|p| p.display().to_string()),
            "origin": origin,
        });
    }
    if ctx.reporter.format() == Format::Human {
        let shown = |v: Option<String>| v.unwrap_or_else(|| "disabled".into());
        ctx.reporter.text(format!(
            "\nSettings outside the plan (host environment; in neither digest)\n  producer jobs  {jobs}  ({jobs_origin})\n  native witness store  {}  ({native_origin})\n  witness store budget  {budget} bytes  ({budget_origin})\n",
            shown(store)
        ));
        if let Some((cache, origin)) = lean_cache {
            ctx.reporter.text(format!(
                "  Lean evidence cache  {}  ({origin})\n",
                shown(cache.map(|p| p.display().to_string()))
            ));
        }
    }
    settings
}

/// Options of [`run_requested`].
#[derive(Clone, Debug, Default)]
pub struct PlanOptions {
    pub release: bool,
    pub locked: bool,
    pub profile: Option<Profile>,
    /// Write the canonical plan record of one command class here (`--emit`).
    pub emit: Option<PathBuf>,
    /// The `--for` class of `--emit`; the operation's main command by default.
    pub class: Option<String>,
    /// Measure the native tools and the Lean kernel to print every approval digest
    /// (`--resolve-tools`).
    pub resolve_tools: bool,
}

/// One command class of the plan and its approval record.
enum Approval {
    Ready(PlanRecord),
    NotMeasured,
    Unavailable(String),
}

/// Inspect graph discovery and build requirements without executing any build step.
pub fn run(ctx: &Ctx, release: bool) -> i32 {
    run_with_profile(ctx, release, false, None)
}

pub fn run_with_profile(ctx: &Ctx, release: bool, locked: bool, requested: Option<Profile>) -> i32 {
    run_requested(ctx, &PlanOptions { release, locked, profile: requested, ..PlanOptions::default() })
}

pub fn run_requested(ctx: &Ctx, options: &PlanOptions) -> i32 {
    let PlanOptions { release, locked, profile: requested, .. } = *options;
    let expect = ctx.request.expect.as_ref();
    let graph = match discover(ctx) {
        Ok(g) => g,
        Err(code) => {
            if expect.is_some() {
                ctx.reporter.diagnostic(
                    &Diagnostic::error(crate::codes::PLAN_NOT_APPROVED, Span::DUMMY, "the plan of this root is incomplete, so it cannot satisfy --expect-plan"),
                    &SourceMap::new(),
                );
            }
            return code;
        }
    };
    let root = &graph.nodes[&graph.root];
    let library = root.manifest.library.is_some();
    let operation = if release { "release" } else { "build" };
    let inputs = PlanInputs::from_graph(&graph);
    let base = inputs.record(release, requested, locked);
    let plan_digest = base.digest();
    let (profile, origin) = requested
        .map(|p| (p, "command line"))
        .unwrap_or((inputs.profile, inputs.profile_origin));
    let first = if release { profile } else { Profile::Linear };
    let fallback = (!release && profile == Profile::Lean).then_some(inputs.profile_name(profile));
    let first_name = inputs.profile_name(first);
    let profile_name = inputs.profile_name(profile);
    let lean = profile == Profile::Lean;

    // Approval digests per command class. Measuring runs the fixed identification of the
    // recipe tools (version queries, the prelude header inventory, file digests) and
    // locates the pinned Lean kernel. It compiles no program source.
    let classes = approval::classes(release, library, lean);
    let emit_class = match &options.emit {
        None => None,
        Some(_) => {
            let name = options.class.as_deref().unwrap_or(if release { "release" } else { "build" });
            match classes.iter().position(|c| c.names.contains(&name)) {
                Some(index) => Some(index),
                None => {
                    ctx.reporter.diagnostic(
                        &Diagnostic::error(
                            crate::codes::USAGE,
                            Span::DUMMY,
                            format!("--for {name} names no command of the {operation} plan; use {}", classes.iter().flat_map(|c| c.names.iter().copied()).collect::<Vec<_>>().join(", ")),
                        ),
                        &SourceMap::new(),
                    );
                    return super::USAGE;
                }
            }
        }
    };
    let measure = options.resolve_tools || expect.is_some();
    let mut tools = Tools::new(&inputs);
    // A checked native build compiles the host runtime when the sources name one of its
    // operations, and links installed libraries when they name a TLS or cryptographic
    // one. The headers that runtime reads and the libraries' contents are then part of
    // the build's native identity.
    let binds_host_libraries = tools.binds_host_libraries(&base);
    let approvals: Vec<(Class, Approval)> = classes
        .into_iter()
        .enumerate()
        .map(|(index, class)| {
            let approval = if !(class.native || class.kernel) {
                Approval::Ready(base.clone())
            } else if measure || emit_class == Some(index) {
                match tools.complete(&base, class.native, class.kernel) {
                    Ok(record) => Approval::Ready(record),
                    Err(missing) => Approval::Unavailable(missing.describe()),
                }
            } else {
                Approval::NotMeasured
            };
            (class, approval)
        })
        .collect();
    let recipe_id = base.recipe.as_ref().map_or(makoto_cgen::recipe::RECIPE_ID, |(id, _)| id.as_str());
    let measured = match tools.native_measured() {
        Some(Ok(_)) => Some(crate::native::planned_recipe(base.services_recipe(), base.bound_needs(inputs.host_needs()))),
        Some(Err(d)) => Some(Err(d.clone())),
        None => None,
    };
    let native_needed = approvals.iter().any(|(c, _)| c.native);
    let native_tools = match (&measured, native_needed) {
        (_, false) => json!({ "status": "not-applicable" }),
        (None, true) => json!({ "status": "not-measured" }),
        (Some(Err(d)), true) => json!({
            "status": "unresolved",
            "reason": d.iter().map(|x| x.message.clone()).collect::<Vec<_>>().join("; "),
            "unresolved": ["compiler", "linker", "sdk", "inspector"],
        }),
        (Some(Ok(recipe)), true) => {
            let tools = recipe.tools();
            json!({
                "status": "resolved",
                "recipe_digest": recipe.digest().to_string(),
                "compiler": { "version": tools.cc.version, "digest": tools.cc.digest.to_string() },
                "linker": { "version": tools.linker.version, "digest": tools.linker.digest.to_string() },
                "sdk": { "version": tools.sdk.version, "digest": tools.sdk.digest.to_string() },
                "inspector": { "digest": tools.inspector.to_string() },
            })
        }
    };
    let host_needs = inputs.host_needs();
    let host_operations = [("operating system", host_needs.runtime()), ("TLS", host_needs.tls()), ("cryptography", host_needs.crypto()), ("BLS signing", host_needs.bls())]
        .into_iter()
        .filter_map(|(name, used)| used.then_some(name))
        .collect::<Vec<_>>();
    // The measurement is kept for the process, so this returns what the approvals bound.
    let host_measured = match tools.host_measured() {
        Some(Ok(_)) => Some(crate::native::planned_libraries(release, base.bound_needs(host_needs))),
        Some(Err(d)) => Some(Err(d.clone())),
        None => None,
    };
    let mut host_libraries = match (&host_measured, binds_host_libraries && native_needed) {
        (_, false) => json!({ "status": "not-applicable" }),
        (None, true) => json!({ "status": "not-measured", "operations": host_operations }),
        (Some(Err(d)), true) => json!({
            "status": "unresolved",
            "operations": host_operations,
            "reason": d.iter().map(|x| x.message.clone()).collect::<Vec<_>>().join("; "),
        }),
        (Some(Ok(measured)), true) => json!({
            "status": "resolved",
            "operations": host_operations,
            // The SDK and compiler headers the sources of the host runtime read.
            "runtime_headers": measured.runtime_headers().map(|headers| headers.to_string()),
            "libraries": measured.libraries().iter().map(|library| json!({
                "name": library.name,
                // Where the files were read. Not part of the identity or of any digest.
                "location": library.location.display().to_string(),
                "headers": library.headers.to_string(),
                "libraries": library.libraries.iter().map(|(path, digest)| (path.clone(), json!(digest.to_string()))).collect::<serde_json::Map<_, _>>(),
            })).collect::<Vec<_>>(),
        }),
    };
    // The lock of the static OpenSSL provider. An installed library has none.
    if let Some(Ok(measured)) = host_measured.as_ref().filter(|_| binds_host_libraries && native_needed) {
        if let Some(lock) = measured.unix_provider_lock() {
            host_libraries["provider_lock"] = json!(lock.to_string());
        }
    }
    let recipe = if library {
        json!({ "status": "not-applicable" })
    } else if let Some(Ok(measured)) = &measured {
        json!({
            "id": measured.id(),
            "target": measured.target().name(),
            "status": "resolved",
            "digest": measured.digest().to_string(),
        })
    } else {
        json!({
            "id": recipe_id,
            "target": makoto_cgen::recipe::TARGET_NAME,
            "status": "unresolved",
            "unresolved": ["compiler", "linker", "sdk", "inspector"],
        })
    };
    let mut steps = build_steps(release, library);
    if graph
        .nodes
        .values()
        .any(|node| node.manifest.generator.is_some())
    {
        steps.insert(
            0,
            "reproduce declared generated sources from pinned tools and inputs",
        );
    }
    let human = ctx.reporter.format() == Format::Human;
    let mut packages = Vec::new();
    let edges: Vec<_> = graph
        .nodes
        .values()
        .flat_map(|node| {
            node.edges
                .iter()
                .map(|edge| Declaration::new(&graph, inputs.sources[&edge.package], node, edge))
        })
        .collect();
    let mut policies = BTreeMap::new();
    let toolchain = crate::identity::build_digest();
    let mut kernels = Vec::new();
    if first == Profile::Linear {
        kernels.push(json!({
            "profile": first_name,
            "status": "embedded",
            "build": toolchain.to_string(),
        }));
    }
    if lean {
        kernels.push(match tools.kernel_measured() {
            Some(Ok(kernel)) => json!({
                "profile": Profile::Lean.as_str(),
                "status": "resolved",
                "name": kernel.name,
                "version": kernel.version,
                "build": kernel.build.to_string(),
            }),
            Some(Err(d)) => json!({
                "profile": Profile::Lean.as_str(),
                "status": "unavailable",
                "required_version": crate::identity::KERNEL_VERSION,
                "reason": d.iter().map(|x| x.message.clone()).collect::<Vec<_>>().join("; "),
            }),
            None => json!({
                "profile": Profile::Lean.as_str(),
                "status": "unresolved",
                "required_version": crate::identity::KERNEL_VERSION,
            }),
        });
    }
    if human {
        ctx.reporter.text(format!(
            "{operation} plan for {} {}  ({} packages, {} dependency declarations)\nPlan digest  {plan_digest}\n",
            graph.root, root.manifest.version, graph.nodes.len(), edges.len()
        ));
        ctx.reporter.text("Approval digests (--expect-plan)\n");
        for (class, approval) in &approvals {
            let shown = match approval {
                Approval::Ready(record) => record.display_approval(plan_digest).to_string(),
                Approval::NotMeasured => format!(
                    "not measured: requires the identity of the {} (pass --resolve-tools)",
                    needs(class, binds_host_libraries)
                ),
                Approval::Unavailable(missing) => {
                    format!("unavailable: the identity of the {missing} cannot be measured on this host")
                }
            };
            ctx.reporter.text(format!("  {}  {shown}\n", class.commands()));
        }
        ctx.reporter.text(format!(
            "Makoto {}  {toolchain}\n",
            inputs.language
        ));
        if let Some(digest) = inputs.source_lock {
            ctx.reporter.text(format!("Source lock  {digest}\n"));
        }
        if let Some(selection) = graph
            .source_lock
            .as_ref()
            .and_then(|lock| lock.registry.as_ref())
        {
            let requirement = if selection.root_requirement.is_empty() {
                String::new()
            } else {
                format!(", root requirement {}", selection.root_requirement)
            };
            ctx.reporter.text(format!(
                "Registry  {} (index {}{requirement})\n", selection.name, selection.index_digest
            ));
        }
        ctx.reporter.text("\nPackages\n");
    }
    // PlanInputs traversed the same ordered nodes and measured each policy.
    for (node, package) in graph.nodes.values().zip(&base.packages) {
        let name = &node.manifest.name;
        debug_assert_eq!(name, &package.name);
        let source = inputs.sources[name];
        let replaced = graph.replaced.iter().any(|r| r.package == *name);
        let pin = graph
            .source_lock
            .as_ref()
            .filter(|_| !replaced)
            .and_then(|lock| lock.packages.get(name));
        let kind = if node.manifest.library.is_some() {
            "library"
        } else {
            "binary"
        };
        let mut origins = vec!["source specification defaults", "Kamotsu.toml"];
        if node.snapshot.get("Kotowari.toml").is_some() {
            origins.push("Kotowari.toml");
        }
        let grants: Vec<_> = node
            .manifest
            .capabilities
            .iter()
            .map(|c| c.as_str())
            .collect();
        let policy_digest = package.policy;
        let generator = node.manifest.generator.as_ref().map(|recipe| {
            let captured = node
                .generator_files
                .as_ref()
                .expect("captured by discovery");
            (
                recipe,
                format!("{:x}", Sha256::digest(&captured.tool)),
                crate::generator::inputs_digest(&captured.inputs),
            )
        });
        if human {
            policies.entry(policy_digest).or_insert(&node.policy);
            let grants = if grants.is_empty() {
                "none".into()
            } else {
                grants.join(", ")
            };
            ctx.reporter.text(format!(
                "  {name} {} ({kind})  {}\n    source snapshot  {source}\n    capability grants  {grants}\n    policy  {policy_digest}  ({})\n",
                node.manifest.version, node.directory.display(), origins.join(" + ")
            ));
            if replaced {
                ctx.reporter.text("    replaced  local checkout selected by --replace\n");
            }
            if let Some(pin) = pin {
                ctx.reporter.text(format!(
                    "    git  {} at {}\n    tracked files  sha256:{}\n",
                    pin.url, pin.revision, pin.sha256
                ));
            }
            if let Some((recipe, tool, inputs)) = generator {
                ctx.reporter.text(format!(
                    "    generator  {} (pin {}, observed {})\n    inputs  {} (pin {}, observed {})\n    outputs  {}\n",
                    recipe.tool, recipe.tool_sha256, tool, recipe.inputs.join(", "),
                    recipe.inputs_sha256, inputs, recipe.outputs.join(", ")
                ));
            }
        } else {
            let mut record = json!({
                "name": name,
                "version": node.manifest.version,
                "kind": kind,
                "directory": node.directory.display().to_string(),
                "source_digest": source.to_string(),
                "pin": pin,
                "replaced": replaced,
                "source_files": node.snapshot.paths().count(),
                "policy": node.policy.to_json(),
                "policy_digest": policy_digest.to_string(),
                "policy_origins": origins,
                "capabilities": grants,
            });
            if let Some((recipe, tool, inputs)) = generator {
                record["generator"] = json!({
                    "tool": recipe.tool, "tool_sha256": recipe.tool_sha256, "actual_tool_sha256": tool,
                    "inputs": recipe.inputs, "inputs_sha256": recipe.inputs_sha256, "actual_inputs_sha256": inputs,
                    "outputs": recipe.outputs,
                });
            }
            packages.push(record);
        }
    }
    let replacements = replacements(ctx, &graph);
    if human {
        ctx.reporter.text("\nEffective package policies\n");
        for (digest, policy) in policies {
            ctx.reporter.text(format!("  {digest}\n"));
            let fields = policy.to_json();
            for (key, value) in fields
                .as_object()
                .expect("resolved policy is a JSON record")
            {
                ctx.reporter.text(format!("    {key} = {value}\n"));
            }
        }
        ctx.reporter
            .text(format!("\nDependency declarations ({})\n", edges.len()));
        for edge in &edges {
            edge.show(ctx);
        }
        ctx.reporter.text(format!(
            "\nProof profile  {} (from {origin})\nFirst producer  {}\n",
            profile_name,
            first_name
        ));
        if let Some(profile) = fallback {
            ctx.reporter
                .text(format!("Fallback for remaining obligations  {profile}\n"));
        }
        if lean {
            match tools.kernel_measured() {
                Some(Ok(kernel)) => ctx.reporter.text(format!(
                    "Lean kernel  {} {}  {}\n",
                    kernel.name, kernel.version, kernel.build
                )),
                Some(Err(_)) => ctx.reporter.text(format!(
                    "Lean kernel  {} (unavailable on this host)\n",
                    crate::identity::KERNEL_VERSION
                )),
                None => ctx.reporter.text(format!(
                    "Lean kernel  {} (installed identity not measured; pass --resolve-tools)\n",
                    crate::identity::KERNEL_VERSION
                )),
            }
        }
        match (&measured, library) {
            (Some(Ok(recipe)), _) => {
                let tools = recipe.tools();
                ctx.reporter.text(format!(
                    "Native recipe  {} for {}  {}\n  compiler  {}  {}\n  linker  {}  {}\n  SDK  {}  {}\n  import inspector  {}\n",
                    recipe.id(), recipe.target().name(), recipe.digest(),
                    tools.cc.version, tools.cc.digest, tools.linker.version, tools.linker.digest,
                    tools.sdk.version, tools.sdk.digest, tools.inspector
                ));
            }
            (_, true) => ctx.reporter.text("Native recipe  source library\n"),
            (_, false) => ctx.reporter.text(format!("Native recipe  {} for {} (compiler, linker, SDK and inspector identities unresolved)\n", recipe_id, makoto_cgen::recipe::TARGET_NAME)),
        }
        if binds_host_libraries && native_needed {
            let operations = host_operations.join(", ");
            match &host_measured {
                Some(Ok(measured)) => {
                    let kind = if base.services_recipe() { "services releases" } else { "checked native builds" };
                    ctx.reporter.text(format!("Host inputs of {kind}  (sources name {operations} host operations)\n"));
                    if let Some(headers) = measured.runtime_headers() {
                        ctx.reporter.text(format!("  host runtime headers  {headers}\n"));
                    }
                    for library in measured.libraries() {
                        ctx.reporter.text(format!("  {}  read from {}\n    headers  {}\n", library.name, library.location.display(), library.headers));
                        for (path, digest) in &library.libraries {
                            ctx.reporter.text(format!("    {path}  {digest}\n"));
                        }
                    }
                }
                Some(Err(_)) => ctx.reporter.text(format!("Host inputs of checked native builds  unavailable on this host (sources name {operations} host operations)\n")),
                None => ctx.reporter.text(format!("Host inputs of checked native builds  not measured; pass --resolve-tools (sources name {operations} host operations)\n")),
            }
        }
        ctx.reporter.text("\nRequired steps\n");
        for step in &steps {
            ctx.reporter.text(format!("  {step}\n"));
        }
    }
    let settings = settings(ctx, lean);
    if !human {
        let approval_records: Vec<Value> = approvals
            .iter()
            .map(|(class, approval)| {
                let (digest, status, missing) = match approval {
                    Approval::Ready(record) => (Some(record.display_approval(plan_digest)), "measured", None),
                    Approval::NotMeasured => (None, "not-measured", Some(needs(class, binds_host_libraries))),
                    Approval::Unavailable(missing) => (None, "unavailable", Some(missing.clone())),
                };
                json!({
                    "commands": class.commands, "for": class.names,
                    "native_required": class.native, "kernel_required": class.kernel,
                    "approval_digest": digest, "status": status, "unmeasured": missing,
                })
            })
            .collect();
        ctx.reporter.record(
            "plan",
            json!({
                "root": graph.root,
                "plan_digest": plan_digest,
                "approvals": approval_records,
                "source_lock": inputs.source_lock,
                "locked": locked,
                "operation": operation,
                "packages": packages,
                "edges": edges,
                "replacements": replacements,
                "proof_profile": {
                    "name": profile_name,
                    "origin": origin,
                    "first": first_name,
                    "fallback": fallback,
                    "kernels": kernels,
                },
                "recipe": recipe,
                "native_tools": native_tools,
                "host_libraries": host_libraries,
                "steps": steps,
                "toolchain": {
                    "makoto": inputs.language.as_str(),
                    "build": toolchain.to_string(),
                },
                "settings": settings,
            }),
        );
    }
    if let (Some(path), Some(index)) = (&options.emit, emit_class) {
        let (class, approval) = &approvals[index];
        let record = match approval {
            Approval::Ready(record) => record,
            _ => {
                let missing = match tools.complete(&base, class.native, class.kernel) {
                    Err(missing) => missing,
                    Ok(_) => unreachable!("an emitted class is always measured"),
                };
                ctx.diags(&missing.diagnostics, &SourceMap::new());
                ctx.reporter.diagnostic(
                    &Diagnostic::error(
                        crate::codes::PLAN_NOT_APPROVED,
                        Span::DUMMY,
                        format!(
                            "no plan record was written for `{}`: the identity of the {} cannot be measured on this host",
                            class.commands(),
                            missing.describe()
                        ),
                    ),
                    &SourceMap::new(),
                );
                return exit_for(&missing.diagnostics);
            }
        };
        if let Err(e) = write_atomic(path, record.canonical().as_bytes()) {
            ctx.reporter.diagnostic(
                &Diagnostic::error(crate::codes::IO, Span::DUMMY, format!("cannot write plan record {}: {e}", path.display())),
                &SourceMap::new(),
            );
            return FAILURE;
        }
        ctx.reporter.status(
            "Kamotsu",
            format!(
                "wrote plan record {} for `{}` (approval digest {})",
                path.display(),
                class.commands(),
                record.display_approval(plan_digest)
            ),
        );
    }
    if let Some(expect) = expect {
        let records: Vec<(Class, Result<PlanRecord, String>)> = approvals
            .into_iter()
            .map(|(class, approval)| {
                let result = match approval {
                    Approval::Ready(record) => Ok(record),
                    Approval::NotMeasured => Err(needs(&class, binds_host_libraries)),
                    Approval::Unavailable(missing) => Err(missing),
                };
                (class, result)
            })
            .collect();
        if approval::inspect(ctx, expect, (release, locked, requested), &records, &base).is_err() {
            return FAILURE;
        }
    }
    SUCCESS
}

/// The tool identities a class requires, for display.
fn needs(class: &Class, host_libraries: bool) -> String {
    let mut identities = Vec::new();
    if class.native {
        identities.push("native compiler, linker, SDK and import inspector");
        if host_libraries {
            identities.push(approval::HOST_LIBRARIES);
        }
    }
    if class.kernel {
        identities.push("Lean kernel");
    }
    if identities.is_empty() {
        return "no tool".to_owned();
    }
    identities.join(" and ")
}

const SAMPLE_PATHS: usize = 4;
const STREAM_ABOVE: usize = 128;

/// Count paths on the DAG before producing any examples. Unrelated edges can then be
/// skipped even when they would expand to exponentially many walks.
fn path_counts<'a>(graph: &'a Graph, target: &str) -> BTreeMap<&'a str, BigUint> {
    let mut counts = BTreeMap::new();
    for name in graph.topological_order() {
        let count = if name == target {
            BigUint::from(1u8)
        } else {
            graph.nodes[name]
                .edges
                .iter()
                .filter_map(|e| counts.get(e.package.as_str()))
                .sum()
        };
        counts.insert(name.as_str(), count);
    }
    counts
}

/// Visit only paths that reach the target. The caller can stop after a bounded sample.
fn visit_paths<'a>(
    graph: &'a Graph,
    counts: &BTreeMap<&str, BigUint>,
    target: &str,
    path: &mut Vec<&'a str>,
    visit: &mut impl FnMut(&[&'a str]) -> bool,
) -> bool {
    let start = path.len();
    let name = *path.last().expect("path starts with the graph root");
    if name == target {
        return visit(path);
    }
    // Preserve depth-first declaration order without consuming a call frame
    // per dependency. Restore the caller's prefix even on an output error.
    let mut stack = vec![graph.nodes[name].edges.iter()];
    while let Some(edges) = stack.last_mut() {
        let Some(edge) = edges.next() else {
            stack.pop();
            if path.len() > start {
                path.pop();
            }
            continue;
        };
        let next = edge.package.as_str();
        if counts[next].bits() == 0 {
            continue;
        }
        path.push(next);
        if next != target {
            stack.push(graph.nodes[next].edges.iter());
        } else if visit(path) {
            path.pop();
        } else {
            path.truncate(start);
            return false;
        }
    }
    true
}

/// Give different declarations a chance to appear in the short report. Breadth-first
/// parents provide the shortest route to each declarer without expanding every walk.
fn representative_paths<'a>(
    graph: &'a Graph,
    counts: &BTreeMap<&str, BigUint>,
    target: &'a str,
) -> Vec<Vec<&'a str>> {
    let mut parent = BTreeMap::from([(graph.root.as_str(), None)]);
    let mut queue = VecDeque::from([graph.root.as_str()]);
    let mut paths = Vec::new();
    while let Some(name) = queue.pop_front() {
        if name == target {
            continue;
        }
        for edge in &graph.nodes[name].edges {
            let next = edge.package.as_str();
            if next == target {
                let mut path = vec![target, name];
                let mut ancestor = name;
                while let Some(p) = parent[ancestor] {
                    path.push(p);
                    ancestor = p;
                }
                path.reverse();
                paths.push(path);
                if paths.len() == SAMPLE_PATHS {
                    return paths;
                }
            } else if counts[next].bits() != 0 {
                if let std::collections::btree_map::Entry::Vacant(entry) = parent.entry(next) {
                    entry.insert(Some(name));
                    queue.push_back(next);
                }
            }
        }
    }
    visit_paths(graph, counts, target, &mut vec![&graph.root], &mut |path| {
        if !paths.iter().any(|existing| existing == path) {
            paths.push(path.to_vec());
        }
        paths.len() < SAMPLE_PATHS
    });
    paths
}

/// Explain source selection, including every declaring edge on a route to `package`.
/// `why` over the graph the command would build, with any local replacement applied.
pub fn why(ctx: &Ctx, package: &str, all_paths: bool) -> i32 {
    let graph = match discover(ctx) {
        Ok(g) => g,
        Err(code) => return code,
    };
    let replaced: BTreeSet<&str> = graph.replaced.iter().map(|r| r.package.as_str()).collect();
    let mark = |path: &[&str]| {
        let names: Vec<_> = path.iter().filter(|name| replaced.contains(**name)).copied().collect();
        if names.is_empty() {
            String::new()
        } else {
            format!("  [replaced: {}]", names.join(", "))
        }
    };
    let Some(selected) = graph.nodes.get(package) else {
        let diagnostic = Diagnostic::error(
            crate::codes::UNKNOWN_PACKAGE,
            Span::DUMMY,
            format!(
                "package `{package}` is absent from the dependency graph of `{}`",
                graph.root
            ),
        );
        ctx.reporter.diagnostic(&diagnostic, &SourceMap::new());
        return FAILURE;
    };
    // An explanation needs only the selected snapshot and the destinations
    // of the declarations it reports. Discovery still checks the entire graph.
    let source = source_digest(selected);
    let mut digests = BTreeMap::from([(package, source)]);
    let counts = path_counts(&graph, package);
    let count = &counts[graph.root.as_str()];
    let streamed = all_paths && count > &BigUint::from(STREAM_ABOVE);
    let mut paths = Vec::new();
    if !all_paths {
        paths = representative_paths(&graph, &counts, package);
    } else if !streamed {
        visit_paths(
            &graph,
            &counts,
            package,
            &mut vec![&graph.root],
            &mut |path| {
                paths.push(path.to_vec());
                true
            },
        );
    }
    let human = ctx.reporter.format() == Format::Human;
    let visible_edges: BTreeSet<_> = paths
        .iter()
        .filter(|_| human && !all_paths)
        .flat_map(|path| path.windows(2).map(|pair| (pair[0], pair[1])))
        .collect();
    let mut edges = Vec::new();
    for node in graph.nodes.values() {
        if node.manifest.name == package || counts[node.manifest.name.as_str()].bits() == 0 {
            continue;
        }
        for edge in &node.edges {
            let shown =
                visible_edges.contains(&(node.manifest.name.as_str(), edge.package.as_str()));
            if counts[edge.package.as_str()].bits() != 0 && (!human || all_paths || shown) {
                let digest = digests.entry(edge.package.as_str())
                    .or_insert_with(|| source_digest(&graph.nodes[&edge.package]));
                edges.push(Declaration::new(&graph, *digest, node, edge));
            }
        }
    }
    let is_replaced = replaced.contains(package);
    let pin = graph
        .source_lock
        .as_ref()
        .filter(|_| !is_replaced)
        .and_then(|lock| lock.packages.get(package));
    let truncated = !all_paths && count > &BigUint::from(paths.len());
    if human {
        ctx.reporter.text(format!(
            "{} {}  {}\nSource snapshot  {source}\n{count} {} from {}\n",
            package,
            selected.manifest.version,
            selected.directory.display(),
            if *count == BigUint::from(1u8) {
                "path"
            } else {
                "paths"
            },
            graph.root
        ));
        if let Some(pin) = pin {
            ctx.reporter.text(format!(
                "  git  {} at {}\n  tracked files  sha256:{}\n",
                pin.url, pin.revision, pin.sha256
            ));
        }
        for path in &paths {
            ctx.reporter.text(format!("  {}{}\n", path.join(" → "), mark(path)));
        }
        if truncated {
            ctx.reporter.text(format!(
                "Showing {} paths. Use --all-paths for the complete list.\n",
                paths.len()
            ));
        }
    } else {
        // Canonical JSON integers are signed 64-bit. Use exact decimal text above that range.
        let path_count = i64::try_from(count)
            .map(Value::from)
            .unwrap_or_else(|_| Value::String(count.to_string()));
        let replacements = replacements(ctx, &graph);
        ctx.reporter.record(
            "why",
            json!({
                "root": graph.root,
                "package": package,
                "version": selected.manifest.version,
                "directory": selected.directory.display().to_string(),
                "source_digest": source.to_string(),
                "pin": pin,
                "replaced": is_replaced,
                "replacements": replacements,
                "path_count": path_count,
                "paths": paths,
                "truncated": truncated,
                "streamed": streamed,
                "edges": edges,
            }),
        );
    }
    if streamed {
        let mut written = Ok(());
        visit_paths(
            &graph,
            &counts,
            package,
            &mut vec![&graph.root],
            &mut |path| {
                written = if human {
                    ctx.reporter.try_text(format!("  {}{}\n", path.join(" → "), mark(path)))
                } else {
                    ctx.reporter.try_record(
                        "why-path",
                        json!({
                            "root": graph.root,
                            "package": package,
                            "path": path,
                        }),
                    )
                };
                written.is_ok()
            },
        );
        if let Err(error) = written {
            if error.kind() == ErrorKind::BrokenPipe {
                return SUCCESS;
            }
            let _ = writeln!(
                std::io::stderr(),
                "kamotsu: cannot write path list: {error}"
            );
            return FAILURE;
        }
    }
    if human && !edges.is_empty() {
        ctx.reporter.text("\nDeclaring edges\n");
        for edge in &edges {
            edge.show(ctx);
        }
    }
    if human {
        replacements(ctx, &graph);
    }
    SUCCESS
}

#[cfg(test)]
mod tests;
