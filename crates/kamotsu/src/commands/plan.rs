//! Inspect the path dependency graph and the requirements for building its selected root.

use super::{exit_for, Ctx, FAILURE, SUCCESS};
use crate::package::graph::{self, DependencyRequest, Edge, Graph, Node};
use crate::package::plan::{source_digest, PlanInputs};
use crate::proof_profile::Profile;
use crate::report::Format;
use makoto_base::{Diagnostic, SourceMap, Span};
use num_bigint::BigUint;
use serde::Serialize;
use serde_json::{json, Value};
use sha2::{Digest as _, Sha256};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::io::{ErrorKind, Write};

fn discover(ctx: &Ctx) -> Result<Graph, i32> {
    graph::discover(&ctx.root).map_err(|err| {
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
    field: String,
    manifest: String,
    line: usize,
    column: usize,
}

impl<'a> Declaration<'a> {
    fn new(graph: &'a Graph, node: &'a Node, edge: &'a Edge) -> Self {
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
        ctx.reporter.text(format!(
            "  {} → {}  {}:{}:{}  {} = {:?}{selection}\n",
            self.from, self.to, self.manifest, self.line, self.column, self.field, self.requested
        ));
    }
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

/// Inspect graph discovery and build requirements without executing any build step.
pub fn run(ctx: &Ctx, release: bool) -> i32 {
    run_with_profile(ctx, release, false, None)
}

pub fn run_with_profile(ctx: &Ctx, release: bool, locked: bool, requested: Option<Profile>) -> i32 {
    let graph = match discover(ctx) {
        Ok(g) => g,
        Err(code) => return code,
    };
    let root = &graph.nodes[&graph.root];
    let library = root.manifest.library.is_some();
    let operation = if release { "release" } else { "build" };
    let inputs = PlanInputs::from_graph(&graph);
    let plan_digest = inputs.digest(release, requested, locked);
    let (profile, origin) = requested
        .map(|p| (p, "command line"))
        .unwrap_or((inputs.profile, inputs.profile_origin));
    let first = if release { profile } else { Profile::Linear };
    let fallback = (!release && profile == Profile::Lean).then_some(profile.as_str());
    let recipe = if library {
        json!({ "status": "not-applicable" })
    } else {
        json!({
            "id": makoto_cgen::recipe::RECIPE_ID,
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
                .map(|edge| Declaration::new(&graph, node, edge))
        })
        .collect();
    let mut policies = BTreeMap::new();
    let toolchain = crate::identity::build_digest();
    let mut kernels = Vec::new();
    if first == Profile::Linear {
        kernels.push(json!({
            "profile": Profile::Linear.as_str(),
            "status": "embedded",
            "build": toolchain.to_string(),
        }));
    }
    if profile == Profile::Lean {
        kernels.push(json!({
            "profile": Profile::Lean.as_str(),
            "status": "unresolved",
            "required_version": crate::identity::KERNEL_VERSION,
        }));
    }
    if human {
        ctx.reporter.text(format!(
            "{operation} plan for {} {}  ({} packages, {} dependency declarations)\nPlan digest  {plan_digest}\nMakoto {}  {toolchain}\n\nPackages\n",
            graph.root, root.manifest.version, graph.nodes.len(), edges.len(), crate::identity::MAKOTO_VERSION
        ));
        if let Some(digest) = inputs.source_lock {
            ctx.reporter.text(format!("Source lock  {digest}\n"));
        }
        if let Some(selection) = graph
            .source_lock
            .as_ref()
            .and_then(|lock| lock.registry.as_ref())
        {
            ctx.reporter.text(format!(
                "Registry  {} (index {}, root requirement {})\n",
                selection.name, selection.index_digest, selection.root_requirement
            ));
        }
    }
    for node in graph.nodes.values() {
        let name = &node.manifest.name;
        let source = inputs.sources[name];
        let pin = graph.source_lock.as_ref().map(|lock| &lock.packages[name]);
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
        let policy_digest = node.policy.digest();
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
            profile.as_str(),
            first.as_str()
        ));
        if let Some(profile) = fallback {
            ctx.reporter
                .text(format!("Fallback for remaining obligations  {profile}\n"));
        }
        if profile == Profile::Lean {
            ctx.reporter.text(format!(
                "Lean kernel  {} (installed identity unresolved)\n",
                crate::identity::KERNEL_VERSION
            ));
        }
        if library {
            ctx.reporter.text("Native recipe  source library\n");
        } else {
            ctx.reporter.text(format!("Native recipe  {} for {} (compiler, linker, SDK and inspector identities unresolved)\n", makoto_cgen::recipe::RECIPE_ID, makoto_cgen::recipe::TARGET_NAME));
        }
        ctx.reporter.text("\nRequired steps\n");
        for step in &steps {
            ctx.reporter.text(format!("  {step}\n"));
        }
    } else {
        ctx.reporter.record(
            "plan",
            json!({
                "root": graph.root,
                "plan_digest": plan_digest,
                "source_lock": inputs.source_lock,
                "locked": locked,
                "operation": operation,
                "packages": packages,
                "edges": edges,
                "proof_profile": {
                    "name": profile.as_str(),
                    "origin": origin,
                    "first": first.as_str(),
                    "fallback": fallback,
                    "kernels": kernels,
                },
                "recipe": recipe,
                "steps": steps,
                "toolchain": {
                    "makoto": crate::identity::MAKOTO_VERSION,
                    "build": toolchain.to_string(),
                },
            }),
        );
    }
    SUCCESS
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
    let name = *path.last().expect("path starts with the graph root");
    if name == target {
        return visit(path);
    }
    for edge in &graph.nodes[name].edges {
        if counts[edge.package.as_str()].bits() == 0 {
            continue;
        }
        path.push(&edge.package);
        let keep_going = visit_paths(graph, counts, target, path, visit);
        path.pop();
        if !keep_going {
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
pub fn why(ctx: &Ctx, package: &str, all_paths: bool) -> i32 {
    let graph = match discover(ctx) {
        Ok(g) => g,
        Err(code) => return code,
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
                edges.push(Declaration::new(&graph, node, edge));
            }
        }
    }
    let source = source_digest(selected);
    let pin = graph
        .source_lock
        .as_ref()
        .map(|lock| &lock.packages[package]);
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
            ctx.reporter.text(format!("  {}\n", path.join(" → ")));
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
        ctx.reporter.record(
            "why",
            json!({
                "root": graph.root,
                "package": package,
                "version": selected.manifest.version,
                "directory": selected.directory.display().to_string(),
                "source_digest": source.to_string(),
                "pin": pin,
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
                    ctx.reporter.try_text(format!("  {}\n", path.join(" → ")))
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
    SUCCESS
}
