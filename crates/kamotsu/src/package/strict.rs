//! R14 (`kotowari/05-toolchain.md` §3.2): a package with `strict_dependencies = true` refers
//! only to packages it declares, and its public surface exposes only packages it declares
//! with `visibility = "public"`.
//!
//! Both rules read the references the front end observed while checking the package against
//! its own closure ([`makoto_front::refs`]) and the module ownership of the selected
//! manifests: `[library] modules`, and for a binary root its own source modules. Each package
//! is judged in its own compilation, so a library's references, which every consumer
//! compiles again, count once. Enforcement and `check --strict-dependencies` call the same
//! [`Rules::check`].

use super::graph::{source_module, Graph};
use super::{snapshot_modules, LoadError, Package};
use crate::codes;
use makoto_base::{Diagnostic, Diagnostics, FileId, SourceMap, Span};
use makoto_front::refs::{ItemKind, Reference, References, Site};
use makoto_syntax::ast::FileRole;
use ofuda::Manifest;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::path::PathBuf;

/// The two rules of R14.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Rule {
    /// A source-written reference to a package the referring package does not declare.
    Undeclared,
    /// A public surface that exposes a package not declared with `visibility = "public"`.
    Exposure,
}

impl Rule {
    /// The record kind of `check --strict-dependencies`.
    pub(crate) fn name(self) -> &'static str {
        match self {
            Rule::Undeclared => "undeclared-reference",
            Rule::Exposure => "private-exposure",
        }
    }

    fn code(self) -> &'static str {
        match self {
            Rule::Undeclared => codes::UNDECLARED_REFERENCE,
            Rule::Exposure => codes::PRIVATE_EXPOSURE,
        }
    }
}

/// Every occurrence of one rule in one module of one package that names one other package,
/// shown by its first occurrence by logical path and span.
#[derive(Clone, Debug)]
pub(crate) struct Finding {
    pub rule: Rule,
    pub package: String,
    pub module: String,
    /// The package that owns what is named or exposed.
    pub target: String,
    /// The item of the first occurrence (`module m` for a `mod` item).
    pub item: String,
    /// The public declaration (or spec-file item) of the first occurrence, for an exposure.
    pub declaration: Option<String>,
    /// For a reference, the declared route through which `target` is linked today; for an
    /// exposure, the declaration, every own definition opened and foreign alias followed, and
    /// the item.
    pub route: Vec<String>,
    /// Logical path (`dependencies/<package>/…` outside the root), line and column of the
    /// first occurrence.
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub occurrences: usize,
    /// The manifest that should declare `target`.
    pub manifest: PathBuf,
    /// The first occurrence, its spans in the checked package's map.
    diagnostic: Diagnostic,
}

/// One occurrence before grouping.
struct Occurrence {
    rule: Rule,
    module: String,
    target: String,
    item: String,
    /// Where the diagnostic points: the reference, or the exposing declaration.
    at: Span,
    /// For an exposure, the written name in the package that leads to the item.
    via: Option<Span>,
    declaration: Option<String>,
    route: Vec<String>,
}

/// Module ownership, declared edges and manifest locations of one discovered graph.
pub(crate) struct Rules {
    root: String,
    /// Library module to the package that declares it in `[library] modules`.
    owners: BTreeMap<String, String>,
    /// A binary root's own source modules (empty for a library root).
    root_modules: BTreeSet<String>,
    edges: BTreeMap<String, Vec<String>>,
    manifests: BTreeMap<String, PathBuf>,
    /// Packages read from pinned objects. Their manifests cannot be edited in place, so the
    /// remedy for a finding is a release of the package.
    pinned: BTreeSet<String>,
}

impl Rules {
    pub(crate) fn new(graph: &Graph) -> Rules {
        let mut owners = BTreeMap::new();
        let mut edges = BTreeMap::new();
        let mut manifests = BTreeMap::new();
        for (name, node) in &graph.nodes {
            for module in node.manifest.library.iter().flatten() {
                owners.insert(module.clone(), name.clone());
            }
            edges.insert(name.clone(), node.edges.iter().map(|e| e.package.clone()).collect());
            manifests.insert(name.clone(), node.directory.join("Kamotsu.toml"));
        }
        let root = &graph.nodes[&graph.root];
        let root_modules = if root.manifest.library.is_none() { snapshot_modules(&root.snapshot) } else { BTreeSet::new() };
        let pinned = graph.source_lock.as_ref().map(|lock| lock.packages.keys().cloned().collect()).unwrap_or_default();
        Rules { root: graph.root.clone(), owners, root_modules, edges, manifests, pinned }
    }

    /// The package that owns `module` in the compilation of `package`. `main` is the binary
    /// root's own module, or the entry the compiler supplies to a library.
    fn owner<'a>(&'a self, package: &'a str, module: &str) -> &'a str {
        if module == "main" || (package == self.root && self.root_modules.contains(module)) {
            return package;
        }
        self.owners.get(module).map(String::as_str).unwrap_or(package)
    }

    /// The path of a file of the compilation of `package`, prefixed with
    /// `dependencies/<owner>/` when another package than the root owns it.
    pub(crate) fn logical(&self, package: &str, path: &str) -> String {
        let owner = source_module(path).map(|m| self.owner(package, m)).unwrap_or(package);
        if owner == self.root {
            path.to_string()
        } else {
            format!("dependencies/{owner}/{path}")
        }
    }

    /// The shortest route of declared edges from `from` to `to`, taking the first edge by
    /// name at each step.
    fn route(&self, from: &str, to: &str) -> Vec<String> {
        let mut parent: BTreeMap<&str, &str> = BTreeMap::new();
        let mut queue = VecDeque::from([from]);
        while let Some(at) = queue.pop_front() {
            if at == to {
                let mut out = vec![to.to_string()];
                let mut cur = to;
                while let Some(p) = parent.get(cur) {
                    out.push(p.to_string());
                    cur = p;
                }
                out.reverse();
                return out;
            }
            for next in self.edges.get(at).into_iter().flatten() {
                if next != from && !parent.contains_key(next.as_str()) {
                    parent.insert(next.as_str(), at);
                    queue.push_back(next.as_str());
                }
            }
        }
        vec![from.to_string(), to.to_string()]
    }

    /// Both rules for `package`, compiled as `pkg` with `manifest`, as if it were strict.
    /// Visibility is the manifest's (private unless it says `"public"`).
    pub(crate) fn check(&self, package: &str, manifest: &Manifest, pkg: &Package) -> Vec<Finding> {
        let refs = &pkg.front.references;
        let declared: BTreeSet<&str> =
            manifest.dependencies.keys().chain(manifest.registry_dependencies.keys()).map(String::as_str).collect();
        let mut occurrences = Vec::new();
        for r in refs.references.iter().filter(|r| self.owner(package, &r.module) == package) {
            let item = &refs.items[r.target];
            let owner = self.owner(package, &item.name.module);
            if owner != package && !declared.contains(owner) {
                occurrences.push(Occurrence {
                    rule: Rule::Undeclared,
                    module: r.module.clone(),
                    target: owner.to_string(),
                    item: item.name.to_string(),
                    at: r.span,
                    via: None,
                    declaration: None,
                    route: Vec::new(),
                });
            }
        }
        // `mod m;` items of a binary root (a library's compiler-supplied entry has none).
        for d in &refs.declarations {
            let owner = self.owner(package, &d.module);
            if owner != package && !declared.contains(owner) {
                occurrences.push(Occurrence {
                    rule: Rule::Undeclared,
                    module: "main".into(),
                    target: owner.to_string(),
                    item: format!("module {}", d.module),
                    at: d.span,
                    via: None,
                    declaration: None,
                    route: Vec::new(),
                });
            }
        }
        occurrences.extend(self.exposures(package, &manifest.public_dependencies, refs));
        self.group(package, occurrences, pkg)
    }

    /// The exposures of `package`: every foreign item in its public surface owned by a
    /// package not in `public`.
    fn exposures(&self, package: &str, public: &BTreeSet<String>, refs: &References) -> Vec<Occurrence> {
        let mut declarations: BTreeMap<usize, Vec<&Reference>> = BTreeMap::new();
        for r in &refs.references {
            if let Site::Declaration(i) = r.site {
                declarations.entry(i).or_default().push(r);
            }
        }
        let mut walk = Walk { rules: self, package, public, refs, declarations, opened: BTreeSet::new(), seen: BTreeSet::new(), out: Vec::new() };
        for r in refs.references.iter().filter(|r| self.owner(package, &r.module) == package) {
            let name = match (r.role, r.site) {
                // S1: everything in a spec file.
                (FileRole::Spec, Site::Declaration(i) | Site::Body(i)) => refs.items[i].name.to_string(),
                (FileRole::Spec, Site::Use) => format!("use {}", refs.items[r.target].name),
                (FileRole::Spec, Site::Example) => format!("an example in the spec file of `{}`", r.module),
                (FileRole::Spec, Site::Other) => format!("the spec file of `{}`", r.module),
                // S2: the declaration of every public item.
                (_, Site::Declaration(i)) if refs.items[i].public => refs.items[i].name.to_string(),
                _ => continue,
            };
            let root = Root { module: r.module.clone(), span: r.item_span, name };
            walk.visit(&root, r.target, r.span);
        }
        walk.out
    }

    fn group(&self, package: &str, occurrences: Vec<Occurrence>, pkg: &Package) -> Vec<Finding> {
        let mut groups: BTreeMap<(Rule, String, String), Vec<Occurrence>> = BTreeMap::new();
        for o in occurrences {
            groups.entry((o.rule, o.module.clone(), o.target.clone())).or_default().push(o);
        }
        let manifest = self.manifests.get(package).cloned().unwrap_or_else(|| PathBuf::from("Kamotsu.toml"));
        let mut out = Vec::new();
        for ((rule, module, target), list) in groups {
            // Files are numbered by the byte order of their paths, so span order is the order
            // of logical path and position within one package.
            let occurrences = list.len();
            // min_by_key retains the first occurrence on ties, like a stable sort.
            let first = list.into_iter().min_by_key(|o| (o.at, o.via)).expect("nonempty group");
            let (path, line, column) = match pkg.map.file(first.at.file) {
                Some(f) => {
                    let lc = f.line_col(first.at.lo);
                    (self.logical(package, &f.path), lc.line, lc.col)
                }
                None => (String::new(), 0, 0),
            };
            let route = match rule {
                Rule::Undeclared => self.route(package, &target),
                Rule::Exposure => first.route,
            };
            let place = if self.pinned.contains(package) {
                format!("a release of `{package}` (its pinned manifest {} cannot be edited in place)", manifest.display())
            } else {
                manifest.display().to_string()
            };
            let message = match rule {
                Rule::Undeclared => format!(
                    "`{}` is owned by package `{target}`, which `{package}` does not declare: add `{target}` to [dependencies] in {place} (today it is linked only through {})",
                    first.item,
                    route.join(" → ")
                ),
                Rule::Exposure => {
                    let through = if route.len() > 2 { format!(" through {}", route.join(" → ")) } else { String::new() };
                    format!(
                        "`{}`, in the public surface of `{package}`, exposes `{}`{through}, owned by package `{target}`: declare `{target}` with `visibility = \"public\"` in [dependencies] of {place}, or take `{}` out of the public declaration",
                        first.declaration.as_deref().unwrap_or(""),
                        first.item,
                        first.item
                    )
                }
            };
            let mut diagnostic = Diagnostic::error(rule.code(), first.at, message);
            if let Some(via) = first.via.filter(|v| *v != first.at) {
                diagnostic = diagnostic.with_label(via, "exposed here");
            }
            if occurrences > 1 {
                let what = match rule {
                    Rule::Undeclared => "references name items",
                    Rule::Exposure => "public declarations expose items",
                };
                diagnostic = diagnostic.with_note(format!("{occurrences} {what} of `{target}` in module `{module}`; the first is shown"));
            }
            out.push(Finding {
                rule,
                package: package.to_string(),
                module,
                target,
                item: first.item,
                declaration: first.declaration,
                route,
                path,
                line,
                column,
                occurrences,
                manifest: manifest.clone(),
                diagnostic,
            });
        }
        out
    }
}

/// The surface item a traversal started from.
struct Root {
    module: String,
    /// The top-level item the diagnostic points at.
    span: Span,
    name: String,
}

/// The traversal of one package's public surface (S1–S3 of the reference).
struct Walk<'a> {
    rules: &'a Rules,
    package: &'a str,
    public: &'a BTreeSet<String>,
    refs: &'a References,
    /// The references in each item's declaration.
    declarations: BTreeMap<usize, Vec<&'a Reference>>,
    /// Own definitions already opened (S3).
    opened: BTreeSet<usize>,
    /// Foreign items already visited through the same written name in the package.
    seen: BTreeSet<(Span, usize)>,
    out: Vec<Occurrence>,
}

impl Walk<'_> {
    /// Keep one path of item indices. Push children in reverse so that shared
    /// declarations are still opened along the first source-order DFS route.
    fn visit(&mut self, root: &Root, target: usize, via: Span) {
        let mut route = Vec::new();
        let mut pending = vec![(target, via, 0)];
        while let Some((target, via, depth)) = pending.pop() {
            route.truncate(depth);
            route.push(target);
            let item = &self.refs.items[target];
            let owner = self.rules.owner(self.package, &item.name.module);
            let local = owner == self.package;
            if local {
                // S3 includes private definitions reached through public declarations.
                let opens = matches!(
                    item.kind,
                    ItemKind::Struct | ItemKind::Enum | ItemKind::Alias | ItemKind::Refinement | ItemKind::Constant | ItemKind::SpecFunction | ItemKind::Trait
                );
                if !opens || !self.opened.insert(target) {
                    continue;
                }
            } else {
                // Only foreign aliases expose further items. Every step through
                // such an alias retains the span written by the consuming package.
                let exposed = !self.public.contains(owner);
                if (!exposed && item.kind != ItemKind::Alias) || !self.seen.insert((via, target)) {
                    continue;
                }
                if exposed {
                    let names = route.iter().map(|&i| self.refs.items[i].name.to_string());
                    self.out.push(Occurrence {
                        rule: Rule::Exposure,
                        module: root.module.clone(),
                        target: owner.to_string(),
                        item: item.name.to_string(),
                        at: root.span,
                        via: Some(via),
                        declaration: Some(root.name.clone()),
                        route: std::iter::once(root.name.clone()).chain(names).collect(),
                    });
                }
                if item.kind != ItemKind::Alias {
                    continue;
                }
            }
            if let Some(inner) = self.declarations.get(&target) {
                for r in inner.iter().rev() {
                    pending.push((r.target, if local { r.span } else { via }, route.len()));
                }
            }
        }
    }
}

/// The enforcement diagnostics of every strict package of a graph, rendered against one map
/// whose paths are logical, so that findings of several packages can be shown together.
#[derive(Default)]
pub(crate) struct Report {
    map: SourceMap,
    files: BTreeMap<(String, u32), FileId>,
    diagnostics: Diagnostics,
}

impl Report {
    pub(crate) fn is_empty(&self) -> bool {
        self.diagnostics.is_empty()
    }

    /// Add the findings of `package`, whose spans refer to `map`.
    pub(crate) fn add(&mut self, rules: &Rules, package: &str, map: &SourceMap, findings: &[Finding]) {
        for f in findings {
            let d = self.home(rules, package, map, &f.diagnostic);
            self.diagnostics.push(d);
        }
    }

    /// The error of a run whose strict packages had findings and that then stopped at
    /// `error` in the compilation of `package`: both, rendered together.
    pub(crate) fn merge(mut self, rules: &Rules, package: &str, error: LoadError) -> LoadError {
        for d in error.diagnostics.iter() {
            let d = self.home(rules, package, &error.map, d);
            self.diagnostics.push(d);
        }
        self.into_error()
    }

    pub(crate) fn into_error(self) -> LoadError {
        LoadError { diagnostics: self.diagnostics, map: self.map }
    }

    fn home(&mut self, rules: &Rules, package: &str, map: &SourceMap, d: &Diagnostic) -> Diagnostic {
        let mut out = d.clone();
        out.span = self.span(rules, package, map, d.span);
        for (span, _) in out.labels.iter_mut() {
            *span = self.span(rules, package, map, *span);
        }
        out
    }

    fn span(&mut self, rules: &Rules, package: &str, map: &SourceMap, span: Span) -> Span {
        let Some(file) = map.file(span.file) else { return span };
        let key = (package.to_string(), span.file.0);
        let id = match self.files.get(&key) {
            Some(id) => *id,
            None => {
                let id = self.map.add(rules.logical(package, &file.path), file.text.clone());
                self.files.insert(key, id);
                id
            }
        };
        Span::new(id, span.lo, span.hi)
    }
}

/// What `check --strict-dependencies` found in one graph.
#[derive(Default)]
pub(crate) struct Measurement {
    /// The packages of the graph.
    pub enumerated: usize,
    /// The packages both rules were applied to, in dependency order.
    pub measured: Vec<String>,
    /// The packages that could not be checked, with the reason, in dependency order.
    pub blocked: Vec<(String, String)>,
    /// Sorted by rule, package, module and target package.
    pub findings: Vec<Finding>,
    /// Ordinary check failures (front end, generated sources), each with its own map.
    pub failures: Vec<LoadError>,
    /// Per package, the stored proof scripts under `proofs/` that were not examined.
    pub unexamined_scripts: BTreeMap<String, usize>,
    /// The packages that opted in and have findings, which enforcement refuses, in
    /// dependency order.
    pub refused: Vec<String>,
}

impl Measurement {
    pub(crate) fn finish(&mut self) {
        self.findings.sort_by(|a, b| (a.rule, &a.package, &a.module, &a.target).cmp(&(b.rule, &b.package, &b.module, &b.target)));
    }

    /// The number of findings of `rule`.
    pub(crate) fn count(&self, rule: Rule) -> usize {
        self.findings.iter().filter(|f| f.rule == rule).count()
    }

    pub(crate) fn clean(&self) -> bool {
        self.findings.is_empty() && self.blocked.is_empty()
    }
}

/// The stored proof scripts of a package (`proofs/<module>/<item>.proof`).
pub(crate) fn stored_scripts(snapshot: &ofuda::Snapshot) -> usize {
    snapshot.paths().filter(|p| p.starts_with("proofs/") && p.ends_with(".proof")).count()
}

#[test]
fn deep_public_surface_keeps_the_original_route_and_reference_span() {
    use makoto_core::QName;
    use makoto_front::refs::Item;
    let rules = Rules {
        root: "root".into(),
        owners: BTreeMap::from([("external".into(), "dep".into())]),
        root_modules: BTreeSet::new(),
        edges: BTreeMap::new(),
        manifests: BTreeMap::new(),
        pinned: BTreeSet::new(),
    };
    let mut refs = References::default();
    let depth = 12_000;
    for i in 0..depth {
        let span = Span::new(FileId(0), i as u32, i as u32 + 1);
        refs.items.push(Item {
            name: QName::new("main", format!("T{i}")),
            kind: ItemKind::Alias,
            public: i == 0,
        });
        refs.references.push(Reference {
            module: "main".into(), role: FileRole::Impl, span, item_span: span,
            site: Site::Declaration(i), target: i + 1,
        });
    }
    refs.items.push(Item {
        name: QName::new("external", "S"), kind: ItemKind::Struct, public: true,
    });
    let found = rules.exposures("root", &BTreeSet::new(), &refs);
    assert_eq!(found.len(), 1);
    assert_eq!(found[0].at, refs.references[0].span);
    assert_eq!(found[0].via, Some(refs.references[depth - 1].span));
    assert_eq!(found[0].route.len(), depth + 1);
    for (name, item) in found[0].route.iter().zip(&refs.items) {
        assert_eq!(name, &item.name.to_string());
    }
}
