//! Loading a package: one immutable snapshot of its sources, the manifest and policy file, the
//! front end on exactly the snapshot's bytes, the verifier-style source inventory and the
//! interface digests (`kotowari/05-toolchain.md` §3, §6.3 steps 2–3).
//!
//! The front end never reads the file system: it is given the bytes [`ofuda::scan`] read, so
//! what is checked is exactly what is hashed into `sources`.

pub(crate) mod frozen;
pub(crate) mod graph;
mod local;
pub(crate) mod plan;
mod replace;
pub(crate) mod strict;

pub use replace::Replacement;

use crate::codes;
use makoto_base::{Diagnostic, Diagnostics, FileId, SourceMap, Span};
use makoto_core::{Effect, Program};
use makoto_front::FrontOutput;
use ofuda::inventory::InterfaceInput;
use ofuda::ofuda::InterfaceRecord;
use ofuda::policy::PolicyRole;
use ofuda::{Capability, Declared, Inventory, Manifest, Policy, Role, Snapshot};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

/// Binary roots own their local source modules without a `[library]` declaration.
pub(crate) fn snapshot_modules(snapshot: &Snapshot) -> BTreeSet<String> {
    snapshot
        .paths()
        .filter_map(graph::source_module)
        .map(str::to_owned)
        .collect()
}

/// Facts regenerated when a dependency was checked under its own grants. Its policy
/// applies to that library and the modules it imports, including transitive imports.
#[derive(Clone, Debug)]
pub(crate) struct Dependency {
    pub tree: makoto_base::Digest,
    pub policy: Policy,
    pub modules: BTreeSet<String>,
    pub capabilities: ofuda::ofuda::CapabilitySets,
}

/// A loaded, checked package.
#[derive(Clone, Debug)]
pub struct Package {
    /// The package directory.
    pub root: PathBuf,
    /// Exact acquisition inputs when this package was loaded from a source lock.
    pub(crate) source_lock: Option<crate::sources::SourceLock>,
    /// The one snapshot every later step reads.
    pub snapshot: Snapshot,
    pub manifest: Manifest,
    /// The package's own `Kotowari.toml`, if present.
    pub kotowari: Option<Policy>,
    /// Every text source of the package: the `.mkt` files first, numbered exactly as the
    /// front end numbers them, then the manifest, the policy file and the proof scripts.
    /// Every diagnostic about the package renders against this map.
    pub map: SourceMap,
    pub front: FrontOutput,
    /// The modules `src/main.mkt` declares.
    pub modules: Vec<String>,
    /// Scripts owned by linked libraries. A consumer must never rewrite them.
    pub(crate) borrowed_scripts: BTreeSet<String>,
    pub(crate) dependencies: BTreeMap<String, Dependency>,
    /// The source inventory (roles, digests, tree digest).
    pub inventory: Inventory,
    /// Interface digests of the modules that have a spec file, ascending by module.
    pub interfaces: Vec<InterfaceRecord>,
}

/// A failed load: the diagnostics and the map to render them with.
#[derive(Debug)]
pub struct LoadError {
    pub diagnostics: Diagnostics,
    pub map: SourceMap,
}

impl LoadError {
    pub(crate) fn source(message: impl Into<String>) -> Self {
        Self { diagnostics: crate::prove::one(codes::SOURCE, message), map: SourceMap::new() }
    }

    fn without_map(diagnostics: Diagnostics) -> Self {
        Self { diagnostics, map: SourceMap::new() }
    }
}

impl Package {
    pub fn program(&self) -> &Program {
        &self.front.program
    }

    pub fn name(&self) -> &str {
        &self.manifest.name
    }

    /// The text of a snapshot file (lossy only for files that already failed to decode).
    pub fn text(&self, path: &str) -> Option<String> {
        self.snapshot.get(path).map(|b| String::from_utf8_lossy(b).into_owned())
    }

    /// The `(path, text)` of every proof script, ascending by path.
    pub fn scripts(&self) -> Vec<(String, String)> {
        self.inventory
            .files
            .iter()
            .filter(|f| f.role == Role::Script)
            .filter_map(|f| self.text(&f.path).map(|t| (f.path.clone(), t)))
            .collect()
    }

    /// `path:line:col` of a span, or `None` for a generated construct.
    pub fn location(&self, span: Span) -> Option<String> {
        if span.is_dummy() || self.map.file(span.file).is_none() {
            None
        } else {
            Some(self.map.location(span))
        }
    }

    /// The granted capabilities.
    pub fn granted(&self) -> BTreeSet<Capability> {
        self.manifest.capabilities.clone()
    }

    /// The language the package is written in (`[toolchain] makoto`).
    pub fn language(&self) -> ofuda::Language {
        self.manifest.language
    }

    /// The Ukehi rules the package's obligations are generated under: rules version 2
    /// (ch. 04 §9) for a package written in Makoto 0.2.0, version 1 (exactly the 0.1 rules,
    /// with `U0006` for external host records) for a 0.1.0 package. Every caller that
    /// enumerates a package's obligations, the native profile included, selects through
    /// this function.
    pub fn rules(&self) -> ukehi::Rules {
        if self.language().is_02() {
            ukehi::Rules::V2
        } else {
            ukehi::Rules::V1
        }
    }

    pub(crate) fn capabilities(&self) -> ofuda::ofuda::CapabilitySets {
        let caps = |es: &[Effect]| es.iter().map(|e| capability_of(*e)).collect();
        ofuda::ofuda::CapabilitySets {
            granted: self.granted(),
            used: caps(&self.front.effects.used),
            reachable: caps(&self.front.effects.reachable),
        }
    }

    pub(crate) fn pin_dependencies(&self, lock: &mut ofuda::Lock) {
        lock.dependencies = self.dependencies.iter().map(|(name, dep)| (name.clone(), dep.tree)).collect();
    }

    /// Check the running replay kernel, assurance stage and effects against every linked package.
    pub(crate) fn check_compiler_profile(&self, kernel: makoto_base::Digest) -> Result<(), Diagnostics> {
        let stage = ofuda::TOOLCHAIN_STAGE;
        let mut errors = Diagnostics::new();
        for reason in ofuda::policy::compiler_reasons(&self.policy(), stage, kernel, &self.capabilities()) {
            errors.push(reason.to_diagnostic());
        }
        for (name, dep) in &self.dependencies {
            for mut reason in ofuda::policy::compiler_reasons(&dep.policy, stage, kernel, &dep.capabilities) {
                reason.message = format!("dependency `{name}`: {}", reason.message);
                errors.push(reason.to_diagnostic());
            }
        }
        if errors.has_errors() { Err(errors) } else { Ok(()) }
    }

    /// The package policy (ch. 05 §5): the manifest's shorthand composed with `Kotowari.toml`.
    pub fn policy(&self) -> Policy {
        Policy::package(&self.manifest, self.kotowari.as_ref())
    }
}

/// The manifest capability of an effect of a loaded package: one capability per effect
/// (D-194; ch. 05 §11.1). A 0.1 package is only ever charged `io` (the front end refuses the
/// other effects at the `uses` clause and the Core validator with E0909).
pub fn capability_of(e: Effect) -> Capability {
    Capability::of_effect(e)
}

fn effect_of(c: Capability) -> Effect {
    c.effect()
}

fn error(code: &str, msg: impl Into<String>) -> Diagnostic {
    Diagnostic::error(code, Span::DUMMY, msg)
}

/// Load the package at `root`: snapshot, manifest (with the toolchain check), policy file,
/// front end, inventory and interface digests. Every error found is reported.
pub fn load(root: &Path) -> Result<Package, LoadError> {
    local::load(root)
}

/// Compile the captured lock and its objects. A pinned root can supply a local
/// proof lock overlay; a portable bundle uses only the proof locks in its objects.
pub(crate) fn load_from_sources(lock: &crate::sources::SourceLock, root: &Path, proof_lock_control: Option<&Path>) -> Result<Package, LoadError> {
    let graph = lock.checked_graph(&crate::sources::store(root), proof_lock_control)?;
    local::compile_graph(root, graph)
}

/// Why [`load_planned`] stopped.
pub(crate) enum Stopped {
    /// Discovery or the compiler front end rejected the sources.
    Load(LoadError),
    /// The gate refused the plan and reported why.
    Refused,
}

/// Discover the root's graph with the requested replacements, let `gate` inspect the
/// exact graph the compiler is about to consume, and only then compile it. The gate
/// runs before any generator replay, proof search or native tool.
pub(crate) fn load_planned(
    root: &Path,
    replacements: &[Replacement],
    gate: impl FnOnce(&graph::Graph) -> Result<(), ()>,
) -> Result<Package, Stopped> {
    let graph = graph::discover_replaced(root, replacements).map_err(Stopped::Load)?;
    gate(&graph).map_err(|()| Stopped::Refused)?;
    local::compile_graph(root, graph).map_err(Stopped::Load)
}

/// Discover and gate the root's graph exactly as [`load_planned`] does, then compile every
/// package that can be compiled and apply R14 to each as if it had opted in
/// (`check --strict-dependencies`). The root is returned when it compiled.
pub(crate) fn measure_planned(
    root: &Path,
    replacements: &[Replacement],
    gate: impl FnOnce(&graph::Graph) -> Result<(), ()>,
) -> Result<(strict::Measurement, Option<Package>), Stopped> {
    let graph = graph::discover_replaced(root, replacements).map_err(Stopped::Load)?;
    gate(&graph).map_err(|()| Stopped::Refused)?;
    Ok(local::measure_graph(root, graph))
}

fn read_metadata(snapshot: &Snapshot, map: &mut SourceMap, diags: &mut Diagnostics) -> (Option<Manifest>, Option<Policy>) {
    // The manifest.
    let manifest = match decode(snapshot, "Kamotsu.toml", map, diags) {
        Some((text, file)) => match ofuda::parse_manifest(&text, file) {
            Ok(m) => {
                if let Err(d) = m.check_toolchain(crate::identity::MAKOTO_VERSION) {
                    diags.push(d);
                }
                Some(m)
            }
            Err(d) => {
                diags.extend(d);
                None
            }
        },
        None => None,
    };
    // The package's policy file, by the rules of the package's language (a 0.1 package's file
    // is read exactly as by the 0.1 toolchain). The language is the one the manifest text
    // declares, even when the manifest has errors.
    let language = match &manifest {
        Some(m) => m.language,
        None => snapshot.get("Kamotsu.toml").map(|b| ofuda::language_of(&String::from_utf8_lossy(b))).unwrap_or(ofuda::Language::V0_1),
    };
    let kotowari = match decode(snapshot, "Kotowari.toml", map, diags) {
        Some((text, file)) => match ofuda::parse_policy_for(&text, file, PolicyRole::Package, language) {
            Ok(p) => Some(p),
            Err(d) => {
                diags.extend(d);
                None
            }
        },
        None => None,
    };
    (manifest, kotowari)
}

/// [0.2] The front-end profile of a package written in `language` (`[toolchain] makoto`).
fn front_profile(language: ofuda::Language) -> makoto_front::LanguageProfile {
    if language.is_02() {
        makoto_front::LanguageProfile::V0_2
    } else {
        makoto_front::LanguageProfile::V0_1
    }
}

/// `carried` names the modules of the toolchain `std` linked as a dependency: their functions
/// are charged to the package only when its other functions reach them (D-207). It is empty
/// when `std` itself is checked.
fn check_snapshot(
    root: &Path,
    snapshot: Snapshot,
    linked: &[String],
    std_modules: &BTreeSet<String>,
    legacy_modules: &BTreeSet<String>,
    carried: &BTreeSet<String>,
) -> Result<Package, LoadError> {
    let fail = |diagnostics: Diagnostics, map: SourceMap| Err(LoadError { diagnostics, map });
    let files: Vec<(&str, &[u8])> = snapshot.paths().filter_map(|p| snapshot.get(p).map(|b| (p, b))).collect();
    let mut map = makoto_front::source_map(&files);
    let mut diags = Diagnostics::new();

    let (manifest, kotowari) = read_metadata(&snapshot, &mut map, &mut diags);
    for path in snapshot.paths().filter(|p| p.starts_with("proofs/")) {
        let _ = decode(&snapshot, path, &mut map, &mut diags);
    }
    let Some(manifest) = manifest else { return fail(diags, map) };
    if diags.has_errors() {
        return fail(diags, map);
    }

    // The front end, on the snapshot's bytes, with Komainu's capability check, under the
    // profile of the manifest's language: a 0.1.0 package is checked exactly as before
    // (`check_linked_package` is `check_linked_package_as(V0_1, ..)`), a 0.2.0 package by the
    // 0.2 front end. Ukehi follows the same language through [`Package::rules`] (so `U0006`
    // still applies to 0.1 packages).
    let granted: BTreeSet<Effect> = manifest.capabilities.iter().map(|c| effect_of(*c)).collect();
    let options = makoto_front::Options { package: manifest.name.clone(), granted: Some(granted) };
    let profile = front_profile(manifest.language);
    let front = match makoto_front::check_linked_package_with_carried_std(
        profile, &files, &options, linked, std_modules, legacy_modules, carried,
    ) {
        Ok(f) => f,
        Err(d) => {
            diags.extend(d);
            return fail(diags, map);
        }
    };
    // The front end validates both profiles. Keep an independent containment check for
    // legacy packages so a newer node can never reach the version 1 proof rules.
    if !manifest.language.is_02() {
        if let Err(refused) = makoto_validate::validate::require_profile_01(&front.program) {
            refused.into_iter().for_each(|d| diags.push(d));
            return fail(diags, map);
        }
    }

    // The inventory, with every declared module and item.
    let modules: Vec<String> = front.interfaces.iter().map(|i| i.module.clone()).filter(|m| m != "main").collect();
    let declared = Declared { modules: modules.clone(), items: Some(items(&front.program)) };
    let inventory = match ofuda::inventory(&snapshot, &declared) {
        Ok(i) => i,
        Err(d) => {
            diags.extend(d);
            return fail(diags, map);
        }
    };

    // Interface digests of the modules with a spec file.
    let mut inputs = Vec::new();
    for i in &front.interfaces {
        if let Some(path) = &i.spec_file {
            let Some(bytes) = snapshot.get(path) else {
                diags.push(error(codes::SOURCE, format!("`{path}` is not in the snapshot")));
                continue;
            };
            inputs.push(InterfaceInput { module: i.module.clone(), spec: bytes.to_vec(), uses: i.uses.iter().cloned().collect() });
        }
    }
    let interfaces = match ofuda::interface_digests(ofuda::EDITION, &inputs) {
        Ok(r) => r,
        Err(d) => {
            diags.push(d);
            return fail(diags, map);
        }
    };
    if diags.has_errors() {
        return fail(diags, map);
    }
    Ok(Package { root: root.to_path_buf(), source_lock: None, snapshot, manifest, kotowari, map, front, modules, inventory, interfaces, borrowed_scripts: BTreeSet::new(), dependencies: BTreeMap::new() })
}

/// Register a non-`.mkt` text file of the snapshot in the map; report non-UTF-8 text.
fn decode(snapshot: &Snapshot, path: &str, map: &mut SourceMap, diags: &mut Diagnostics) -> Option<(String, FileId)> {
    let bytes = snapshot.get(path)?;
    match std::str::from_utf8(bytes) {
        Ok(text) => {
            let id = map.add(path, text);
            Some((text.to_string(), id))
        }
        Err(e) => {
            diags.push(error(codes::SOURCE, format!("`{path}` is not UTF-8 (invalid byte at offset {})", e.valid_up_to())));
            None
        }
    }
}

/// The item names of every module, for the script inventory (appendix A2 §7): functions,
/// spec functions, lemmas and axioms, types, constants and examples (`@example<k>`).
fn items(p: &Program) -> BTreeMap<String, BTreeSet<String>> {
    let mut out: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut add = |q: &makoto_core::QName| {
        if q.module != makoto_validate::build::INTRINSIC_MODULE {
            out.entry(q.module.clone()).or_default().insert(q.name.clone());
        }
    };
    p.fns.iter().for_each(|f| add(&f.name));
    p.spec_fns.iter().for_each(|f| add(&f.name));
    p.lemmas.iter().for_each(|l| add(&l.name));
    p.types.iter().for_each(|t| add(t.name()));
    p.consts.iter().for_each(|c| add(&c.name));
    p.examples.iter().for_each(|e| add(&e.name));
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Pkg(PathBuf);

    impl Pkg {
        fn new(name: &str, files: &[(&str, &str)]) -> Pkg {
            let d = std::env::temp_dir().join(format!("kamotsu-load-{}-{name}", std::process::id()));
            let _ = std::fs::remove_dir_all(&d);
            for (p, t) in files {
                let f = d.join(p);
                std::fs::create_dir_all(f.parent().unwrap()).unwrap();
                std::fs::write(f, t).unwrap();
            }
            Pkg(d)
        }
    }

    impl Drop for Pkg {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    const MANIFEST: &str = "[package]\nname = \"p\"\nversion = \"0.1.0\"\nedition = \"2027\"\n\n[toolchain]\nmakoto = \"0.1.0\"\n\n[capabilities]\nio = true\n";
    const MAIN: &str = "mod m;\n\nfn main()\n    uses io\n{\n    println();\n}\n";

    fn codes(e: &LoadError) -> Vec<String> {
        e.diagnostics.iter().map(|d| d.code.clone()).collect()
    }

    #[test]
    fn only_a_02_package_can_send_wide_integers_to_the_prover() {
        let source = "pub fn f(a: u128) -> u128 {\n    a\n}\n";
        let v02 = MANIFEST.replace("makoto = \"0.1.0\"", "makoto = \"0.2.0\"\nproof_profile = \"makoto-linear/4\"");
        let p = Pkg::new("front02", &[("Kamotsu.toml", &v02), ("src/main.mkt", MAIN), ("src/m.mkt", source)]);
        let pkg = load(&p.0).unwrap_or_else(|e| panic!("{:?}", codes(&e)));
        assert!(makoto_validate::validate::require_profile_01(pkg.program()).is_err());
        assert_eq!(crate::prove::generate_goals(&pkg).unwrap().obligations.rules, ukehi::Rules::V2);
        let p = Pkg::new("front01", &[("Kamotsu.toml", MANIFEST), ("src/main.mkt", MAIN), ("src/m.mkt", source)]);
        let refused = codes(&load(&p.0).unwrap_err());
        assert!(!refused.is_empty() && !refused.iter().any(|c| c == makoto_validate::validate::E_PROFILE_01), "{refused:?}");
        assert_eq!(front_profile(ofuda::Language::V0_1), makoto_front::LanguageProfile::V0_1);
        assert_eq!(front_profile(ofuda::Language::V0_2), makoto_front::LanguageProfile::V0_2);
    }

    #[test]
    fn a_02_package_generates_its_goals_under_rules_version_2() {
        let v02 = MANIFEST.replace("makoto = \"0.1.0\"", "makoto = \"0.2.0\"\nproof_profile = \"makoto-linear/4\"");
        let source = "pub fn f(a: [u8; 4], i: usize) -> u8\n    requires i < 4\n{\n    a[i]\n}\n";
        for (name, manifest, rules) in [("rules1", MANIFEST.to_string(), ukehi::Rules::V1), ("rules2", v02, ukehi::Rules::V2)] {
            let p = Pkg::new(name, &[("Kamotsu.toml", &manifest), ("src/main.mkt", MAIN), ("src/m.mkt", source)]);
            let pkg = load(&p.0).unwrap_or_else(|e| panic!("{name}: {:?}", codes(&e)));
            assert_eq!(pkg.rules(), rules);
            let g = crate::prove::generate_goals(&pkg).unwrap_or_else(|d| panic!("{name}: {:?}", d.iter().map(|x| x.message.clone()).collect::<Vec<_>>()));
            assert_eq!(g.obligations.rules, rules, "{name}");
        }
    }

    #[test]
    fn loads_on_one_snapshot_with_inventory_and_interfaces() {
        let p = Pkg::new("ok", &[("Kamotsu.toml", MANIFEST), ("src/main.mkt", MAIN), ("src/m.mkt", "pub fn f() {}\n"), ("src/m.spec.mkt", "pub fn f();\n"), ("README.md", "not a source"), ("Kamotsu.lock", "not a source")]);
        let pkg = load(&p.0).unwrap_or_else(|e| panic!("{:?}", codes(&e)));
        let paths: Vec<&str> = pkg.inventory.files.iter().map(|f| f.path.as_str()).collect();
        assert_eq!(paths, ["Kamotsu.toml", "src/m.mkt", "src/m.spec.mkt", "src/main.mkt"]);
        assert_eq!(pkg.modules, ["m"]);
        assert_eq!(pkg.interfaces.len(), 1);
        assert_eq!(pkg.interfaces[0].module, "m");
        // The front end saw exactly the snapshot's bytes.
        assert_eq!(pkg.program().files, ["src/m.mkt", "src/m.spec.mkt", "src/main.mkt"]);
        // Same bytes, same digests.
        let again = load(&p.0).unwrap();
        assert_eq!(again.inventory, pkg.inventory);
        assert_eq!(again.program().digest().unwrap(), pkg.program().digest().unwrap());
    }

    #[test]
    fn refuses_bad_packages_with_their_codes() {
        let p = Pkg::new("nomanifest", &[("src/main.mkt", MAIN)]);
        assert!(codes(&load(&p.0).unwrap_err()).contains(&"O0402".to_string()));
        // 0.1.0 and 0.2.0 are both built by this toolchain; 0.3.0 is not.
        let p = Pkg::new("toolchain", &[("Kamotsu.toml", &MANIFEST.replace("makoto = \"0.1.0\"", "makoto = \"0.3.0\"")), ("src/main.mkt", MAIN), ("src/m.mkt", "")]);
        assert!(codes(&load(&p.0).unwrap_err()).contains(&"O0101".to_string()));
        let p = Pkg::new("orphan", &[("Kamotsu.toml", MANIFEST), ("src/main.mkt", MAIN), ("src/m.mkt", ""), ("src/n.spec.mkt", "")]);
        assert!(!codes(&load(&p.0).unwrap_err()).is_empty());
        let p = Pkg::new("script", &[("Kamotsu.toml", MANIFEST), ("src/main.mkt", MAIN), ("src/m.mkt", "pub fn f() {}\n"), ("proofs/m/nothing.proof", "")]);
        assert!(codes(&load(&p.0).unwrap_err()).contains(&"O0407".to_string()));
        let p = Pkg::new("capability", &[("Kamotsu.toml", &MANIFEST.replace("[capabilities]\nio = true\n", "")), ("src/main.mkt", MAIN), ("src/m.mkt", "")]);
        assert!(codes(&load(&p.0).unwrap_err()).contains(&"E0701".to_string()));
    }

    #[test]
    fn missing_dependency_refuses_loading() {
        let manifest = format!("{MANIFEST}[dependencies]\nlib = {{ path = \"../does-not-exist\" }}\n");
        let pkg = Pkg::new("certificate-path-dependency", &[("Kamotsu.toml", &manifest), ("src/main.mkt", "fn main() {}")]);
        let development = load(&pkg.0).unwrap_err();
        assert_eq!(codes(&development), [crate::codes::SOURCE]);
    }

    #[cfg(unix)]
    #[test]
    fn a_symbolic_link_is_not_a_source() {
        let p = Pkg::new("symlink", &[("Kamotsu.toml", MANIFEST), ("src/main.mkt", MAIN), ("elsewhere.mkt", "pub fn f() {}\n")]);
        std::os::unix::fs::symlink(p.0.join("elsewhere.mkt"), p.0.join("src/m.mkt")).unwrap();
        assert!(codes(&load(&p.0).unwrap_err()).contains(&"O0403".to_string()));
    }
}
