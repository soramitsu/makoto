//! `Kamotsu.toml`, the package manifest (`kotowari/05-toolchain.md` §3, §5.2).
//!
//! ```toml
//! [package]
//! name = "ledger"
//! version = "0.1.0"
//! edition = "2027"
//! strict_dependencies = true  # optional: refer only to declared dependencies (§3.2)
//!
//! [toolchain]
//! makoto = "0.1.0"            # exact
//! proof_profile = "makoto-linear/3" # optional default for an unlocked package
//!
//! [dependencies]              # optional source-library dependencies
//! common = { path = "../common" }
//! word = { registry = "example", version = "^1.2", visibility = "public" }
//!
//! [verification]              # the publisher's declared policy (§5.2)
//! memory_safety = "required"
//! arithmetic_safety = "required"
//! functional_correctness = "required"
//! concurrency_safety = "required"
//! verified_dependencies = true
//! verified_codegen = false
//! allow_unproven_assumptions = false
//!
//! [capabilities]              # missing entries mean denied
//! io = true
//! ```
//!
//! Parsing reports unknown tables, keys, invalid requirements and unsupported
//! capabilities together with their spans.
//!
//! `visibility` (`"public"` or `"private"`, default private) is accepted beside `path`, or
//! beside `registry` and `version`, only when `strict_dependencies = true`: in a manifest
//! that is not strict it would change nothing, and a key that changes nothing is refused.
//! Strictness and visibility are manifest policy, covered by the manifest's bytes; they are
//! kept here and in no lock or graph record.
//!
//! The `[verification]` shorthand, exactly as ch. 05 §5.2 defines it for 0.1:
//!
//! | Key | Accepted | Rejected by the parser |
//! | --- | --- | --- |
//! | `memory_safety`, `arithmetic_safety`, `functional_correctness`, `concurrency_safety` | `"required"` | every other value |
//! | `verified_dependencies` | `true` | `false` |
//! | `verified_codegen` | `false`, `true` | — |
//! | `allow_unproven_assumptions` | `false`, `true` | — |
//!
//! `verified_codegen = true` and `allow_unproven_assumptions = true` are well-formed claims
//! that no 0.1 release can back: they parse, become requirements of the package policy
//! ([`crate::policy::Policy::package`]), and refuse every release (reason codes
//! [`codes::VERIFIED_CODEGEN`] and [`codes::UNPROVEN_ASSUMPTIONS`]), even with every proof
//! accepted. [`crate::policy::Policy::static_refusals`] reports them before any proof is run.
//!
//! # The 0.2 manifest (ch. 05 §11.1)
//!
//! `[toolchain] makoto` selects the language ([`Language`]); this toolchain accepts `"0.1.0"`
//! and `"0.2.0"` ([`Manifest::check_toolchain`]). A `0.1.0` manifest is parsed exactly as
//! before, diagnostics included. A `0.2.0` manifest differs in four places:
//!
//! | Item | `0.1.0` | `0.2.0` |
//! | --- | --- | --- |
//! | `proof_profile` | `makoto-linear/1`–`/3`, `saniwa/0.1` | `makoto-linear/4`, `makoto-linear/5`, `saniwa/0.2`; a 0.1 profile is refused with [`codes::PROFILE_01_REQUESTED`] (`O0920`) |
//! | `[capabilities]` | `io` (other effect names: "not supported in 0.1") | `io alloc fs net time rand env thread`; `ffi`, `hw`: "not supported in 0.2"; any other name [`codes::UNKNOWN_CAPABILITY`] (`O0923`) |
//! | `[runtime]` | unknown table | `workers`, `task_stack_kib` (64..=8192), `max_handles` (128..=16777216), [`codes::RUNTIME_TABLE`] (`O0921`) for a value out of range, an unknown key, a library, a package with neither `thread` nor a host effect, or `workers`/`task_stack_kib` without `thread` |
//! | `[verification]` | — | unchanged |

use crate::toml_doc::{self, find, Cx, Entry};
use crate::{
    codes, into_diagnostics, names, needs_host_runtime, Capability, Language, EDITION, FUTURE_CAPABILITIES,
    UNSUPPORTED_02_CAPABILITIES,
};
use makoto_base::{Diagnostic, Diagnostics, FileId, Span};
use std::collections::{BTreeMap, BTreeSet};
mod generator;
pub use generator::Generator;

/// A parsed, valid manifest.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Manifest {
    /// `[package] name`.
    pub name: String,
    /// `[package] version`, `MAJOR.MINOR.PATCH`.
    pub version: String,
    /// `[package] edition`; always [`EDITION`] in 0.1.
    pub edition: String,
    /// `[toolchain] makoto`: the exact toolchain version.
    pub toolchain: String,
    /// Span of the `[toolchain] makoto` value, for [`Manifest::check_toolchain`].
    pub toolchain_span: Span,
    /// Producer profile requested by the package when neither CLI nor lock selects one.
    pub proof_profile: Option<String>,
    /// Flat modules owned by a source library. Absent for a binary package.
    pub library: Option<BTreeSet<String>>,
    /// The pinned generator that reproduces the declared checked-in sources.
    pub generator: Option<Generator>,
    /// Local package name to source directory, relative to the declaring manifest.
    pub dependencies: BTreeMap<String, String>,
    /// Package names explicitly assigned to a registry and a version requirement.
    pub registry_dependencies: BTreeMap<String, RegistryDependency>,
    /// Location of each dependency's declaration in this manifest.
    pub dependency_spans: BTreeMap<String, Span>,
    /// `[package] strict_dependencies`: the package refers only to packages it declares and
    /// exposes only public dependencies (`kotowari/05-toolchain.md` §3.2).
    pub strict_dependencies: bool,
    /// The dependencies declared with `visibility = "public"` (only in a strict manifest).
    pub public_dependencies: BTreeSet<String>,
    pub verification: Verification,
    /// `[capabilities]`: the granted set (entries set to `true`).
    pub capabilities: BTreeSet<Capability>,
    /// [0.2] The language `[toolchain] makoto` selects. A manifest naming a version this
    /// toolchain does not build is parsed by the 0.1 rules and then refused by
    /// [`Manifest::check_toolchain`].
    pub language: Language,
    /// [0.2] `[runtime]` as written, with defaults for omitted keys. Absent when the table is.
    /// Read [`Manifest::runtime_config`] for the configuration a build uses.
    pub runtime: Option<RuntimeConfig>,
}

/// [0.2] The host runtime configuration of a binary with `thread` or a host effect
/// (`[runtime]`, ch. 05 §11.1). It is part of the build: it is recorded in the certificate
/// (`runtime`, §11.5) and compiled into the artifact.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RuntimeConfig {
    /// `workers`: worker threads; 0 means the online CPUs at start-up (`thread` only).
    pub workers: u32,
    /// `task_stack_kib`: the stack reservation per task, 64..=8192, plus a guard page
    /// (`thread` only).
    pub task_stack_kib: u32,
    /// `max_handles`: open host handles, 128..=16777216; exhaustion returns `-EMFILE`.
    pub max_handles: u32,
}

impl RuntimeConfig {
    /// The defaults of ch. 05 §11.1.
    pub const DEFAULT: RuntimeConfig = RuntimeConfig { workers: 0, task_stack_kib: 256, max_handles: 65_536 };
    /// The admitted range of `task_stack_kib`.
    pub const TASK_STACK_KIB: std::ops::RangeInclusive<u32> = 64..=8192;
    /// The admitted range of `max_handles`.
    pub const MAX_HANDLES: std::ops::RangeInclusive<u32> = 128..=16_777_216;
}

impl Default for RuntimeConfig {
    fn default() -> Self {
        RuntimeConfig::DEFAULT
    }
}

/// A named registry and the version requirement written by the declaring package.
#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RegistryDependency {
    pub registry: String,
    pub version: String,
}

/// The `[verification]` shorthand. Each field records whether (and how) the key was given;
/// an absent key adds no requirement to the package policy.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Verification {
    /// `memory_safety = "required"`.
    pub memory_safety: bool,
    /// `arithmetic_safety = "required"`.
    pub arithmetic_safety: bool,
    /// `functional_correctness = "required"`.
    pub functional_correctness: bool,
    /// `concurrency_safety = "required"`.
    pub concurrency_safety: bool,
    /// `verified_dependencies = true` (`false` is rejected by the parser).
    pub verified_dependencies: bool,
    /// `verified_codegen`, if given.
    pub verified_codegen: Option<bool>,
    /// `allow_unproven_assumptions`, if given.
    pub allow_unproven_assumptions: Option<bool>,
}

impl Manifest {
    /// Check that the running toolchain builds the language the manifest names (`[toolchain]
    /// makoto` is exact: a different toolchain is a different build). The running toolchain
    /// `running` builds its own version and, when that is one of [`Language::ALL`], every
    /// language of [`Language::ALL`]: a 0.2 toolchain builds `0.1.0` packages by the 0.1 rules
    /// (S2-22, S2-30) and `0.2.0` packages by the 0.2 rules.
    pub fn check_toolchain(&self, running: &str) -> Result<(), Diagnostic> {
        let builds = |v: &str| v == running || (Language::parse(running).is_some() && Language::parse(v).is_some());
        if builds(&self.toolchain) {
            Ok(())
        } else {
            Err(Diagnostic::error(
                codes::TOOLCHAIN_MISMATCH,
                self.toolchain_span,
                format!(
                    "the package requires Makoto toolchain {}, but this is toolchain {running}",
                    self.toolchain
                ),
            ))
        }
    }

    /// [0.2] The host runtime configuration of the build: the `[runtime]` table or its
    /// defaults for a 0.2 binary granted `thread` or a host effect, and `None` otherwise
    /// (ch. 05 §11.1, §11.5). The parser has already refused a table anywhere else.
    pub fn runtime_config(&self) -> Option<RuntimeConfig> {
        let applies = self.language.is_02() && self.library.is_none() && needs_host_runtime(&self.capabilities);
        applies.then(|| self.runtime.unwrap_or_default())
    }
}

const ROOT_TABLES: &[&str] = &["package", "toolchain", "dependencies", "library", "verification", "capabilities", "generator"];
/// [0.2] The root tables of a `0.2.0` manifest.
const ROOT_TABLES_02: &[&str] =
    &["package", "toolchain", "dependencies", "library", "verification", "capabilities", "generator", "runtime"];
/// The proof profiles a `0.1.0` manifest may name.
const PROFILES_01: &[&str] = &["makoto-linear/1", "makoto-linear/2", "makoto-linear/3", "saniwa/0.1"];
/// [0.2] The proof profiles a `0.2.0` manifest may name (ch. 05 §11.1, D-193).
const PROFILES_02: &[&str] = &["makoto-linear/4", "makoto-linear/5", "saniwa/0.2"];
const REQUIRED_KEYS: &[&str] = &[
    "memory_safety",
    "arithmetic_safety",
    "functional_correctness",
    "concurrency_safety",
];
const VERIFICATION_KEYS: &[&str] = &[
    "memory_safety",
    "arithmetic_safety",
    "functional_correctness",
    "concurrency_safety",
    "verified_dependencies",
    "verified_codegen",
    "allow_unproven_assumptions",
];

/// Parse `Kamotsu.toml`. `file` is the id under which the caller registered the text in its
/// `SourceMap`; every diagnostic's span refers to it. All errors are reported, sorted by
/// position.
pub fn parse_manifest(text: &str, file: FileId) -> Result<Manifest, Diagnostics> {
    let root = toml_doc::parse(text, file, "Kamotsu.toml").map_err(|d| into_diagnostics(vec![d]))?;
    let mut cx = Cx::new(file);
    let top = None;
    let language = declared_language(&root);
    let root_tables = if language.is_02() { ROOT_TABLES_02 } else { ROOT_TABLES };
    for e in &root {
        if !root_tables.contains(&e.key.as_str()) {
            cx.key_error(codes::UNKNOWN_TABLE, e, format!("unknown table `[{}]` in Kamotsu.toml", e.key));
        } else {
            cx.table(e, &e.key);
        }
    }

    // [package]
    let mut name = None;
    let mut version = None;
    let mut edition = None;
    // `None` when the key is given with the wrong type (already reported).
    let mut strict_dependencies = Some(false);
    match find(&root, "package") {
        None => cx.missing(&top, "table `[package]` in Kamotsu.toml"),
        Some(pe) => {
            if let toml_doc::Value::Table(t) = &pe.item.value {
                cx.check_keys(t, &["name", "version", "edition", "strict_dependencies"], codes::UNKNOWN_KEY, "[package]");
                if let Some(e) = find(t, "strict_dependencies") {
                    strict_dependencies = cx.boolean(e, "package.strict_dependencies");
                }
                let at = pe.key_span.clone();
                name = required_string(&mut cx, t, &at, "package", "name", |s| {
                    names::is_package_name(s).then_some(()).ok_or_else(|| {
                        "a package name is an ASCII letter followed by ASCII letters, digits, `_` or `-`, at most 64 bytes".to_string()
                    })
                });
                version = required_string(&mut cx, t, &at, "package", "version", |s| {
                    names::is_version(s)
                        .then_some(())
                        .ok_or_else(|| "a version is `MAJOR.MINOR.PATCH`".to_string())
                });
                edition = required_string(&mut cx, t, &at, "package", "edition", |s| {
                    (s == EDITION)
                        .then_some(())
                        .ok_or_else(|| format!("unknown edition; the only edition is \"{EDITION}\""))
                });
            }
        }
    }

    // [toolchain]
    let mut toolchain = None;
    let mut toolchain_span = Span::new(file, 0, 0);
    let mut proof_profile = None;
    match find(&root, "toolchain") {
        None => cx.missing(&top, "table `[toolchain]` in Kamotsu.toml"),
        Some(te) => {
            if let toml_doc::Value::Table(t) = &te.item.value {
                cx.check_keys(t, &["makoto", "proof_profile"], codes::UNKNOWN_KEY, "[toolchain]");
                let at = te.key_span.clone();
                if let Some(e) = find(t, "makoto") {
                    toolchain_span = cx.span(&e.value_range());
                }
                toolchain = required_string(&mut cx, t, &at, "toolchain", "makoto", |s| {
                    names::is_version(s)
                        .then_some(())
                        .ok_or_else(|| "a toolchain version is `MAJOR.MINOR.PATCH`".to_string())
                });
                if let Some(e) = find(t, "proof_profile") {
                    if let Some(name) = cx.string(e, "toolchain.proof_profile") {
                        proof_profile = check_profile(&mut cx, e, name, language);
                    }
                }
            }
        }
    }

    let mut dependencies = BTreeMap::new();
    let mut registry_dependencies = BTreeMap::new();
    let mut dependency_spans = BTreeMap::new();
    let mut public_dependencies = BTreeSet::new();
    if let Some(de) = find(&root, "dependencies") {
        if let toml_doc::Value::Table(t) = &de.item.value {
            for e in t {
                let toml_doc::Value::Table(fields) = &e.item.value else {
                    cx.value_error(codes::UNSUPPORTED, e, "dependencies require a table with a path or with a registry and version range");
                    continue;
                };
                if !names::is_package_name(&e.key) {
                    cx.key_error(codes::INVALID_VALUE, e, "invalid dependency package name");
                }
                let declaration = e.key_span.clone().or_else(|| e.value_range());
                dependency_spans.insert(e.key.clone(), cx.span(&declaration));
                if let Some(v) = find(fields, "visibility") {
                    if visibility(&mut cx, v, &e.key, strict_dependencies) {
                        public_dependencies.insert(e.key.clone());
                    }
                }
                if let Some(path) = find(fields, "path") {
                    cx.check_keys(fields, &["path", "visibility"], codes::UNKNOWN_KEY, "local dependency");
                    if let Some(dir) = cx.string(path, "dependency path") {
                        if dir.is_empty() || dir.starts_with('/') || dir.chars().any(|c| c.is_control() || matches!(c, ':' | '\\')) {
                            cx.value_error(codes::INVALID_VALUE, path, "expected a relative local directory");
                        } else {
                            dependencies.insert(e.key.clone(), dir.to_string());
                        }
                    }
                } else {
                    let table = format!("dependencies.{}", e.key);
                    cx.check_keys(fields, &["registry", "version", "visibility"], codes::UNKNOWN_KEY, &table);
                    let registry = required_string(&mut cx, fields, &declaration, &table, "registry", |s| {
                        names::is_package_name(s).then_some(()).ok_or_else(|| "expected a registry name".to_string())
                    });
                    let version = required_string(&mut cx, fields, &declaration, &table, "version", |s| {
                        names::VersionRange::parse(s).map(|_| ())
                    });
                    if let (Some(registry), Some(version)) = (registry, version) {
                        registry_dependencies.insert(e.key.clone(), RegistryDependency { registry, version });
                    }
                }
            }
        }
    }

    let mut library = None;
    if let Some(e) = find(&root, "library") {
        if let toml_doc::Value::Table(fields) = &e.item.value {
            cx.check_keys(fields, &["modules"], codes::UNKNOWN_KEY, "[library]");
            if let Some(entry) = find(fields, "modules") {
                if let Some(values) = cx.string_array(entry, "library.modules") {
                    let mut modules = BTreeSet::new();
                    for (name, span) in values {
                        if !names::is_identifier(name) || name.eq_ignore_ascii_case("main") || !modules.insert(name.to_owned()) {
                            cx.error(codes::INVALID_VALUE, &span, format!("invalid or repeated library module `{name}`"));
                        }
                    }
                    if modules.is_empty() {
                        cx.value_error(codes::INVALID_VALUE, entry, "a source library must declare at least one module");
                    }
                    library = Some(modules);
                }
            } else {
                cx.missing(&e.key_span, "`modules` in [library]");
            }
        }
    }

    let generator = find(&root, "generator").and_then(|entry| generator::parse(&mut cx, entry));

    // [verification]
    let mut verification = Verification::default();
    if let Some(ve) = find(&root, "verification") {
        if let toml_doc::Value::Table(t) = &ve.item.value {
            parse_verification(&mut cx, t, &mut verification);
        }
    }

    // [capabilities]
    let mut capabilities = BTreeSet::new();
    if let Some(ce) = find(&root, "capabilities") {
        if let toml_doc::Value::Table(t) = &ce.item.value {
            for e in t {
                let ctx = format!("capabilities.{}", e.key);
                if language.is_02() {
                    if let Some(cap) = capability_02(&mut cx, e) {
                        if cx.boolean(e, &ctx) == Some(true) {
                            capabilities.insert(cap);
                        }
                    }
                    continue;
                }
                match Capability::parse(&e.key).filter(|c| c.in_language(Language::V0_1)) {
                    Some(cap) => {
                        if cx.boolean(e, &ctx) == Some(true) {
                            capabilities.insert(cap);
                        }
                    }
                    None if FUTURE_CAPABILITIES.contains(&e.key.as_str()) => cx.key_error(
                        codes::UNSUPPORTED,
                        e,
                        format!("capability `{}` is not supported in 0.1", e.key),
                    ),
                    None => cx.key_error(
                        codes::UNKNOWN_KEY,
                        e,
                        format!("unknown capability `{}` in [capabilities]; 0.1 has only `io`", e.key),
                    ),
                }
            }
        }
    }

    // [runtime] (0.2 only; in a 0.1 manifest it was refused above as an unknown table)
    let runtime = match find(&root, "runtime") {
        Some(re) if language.is_02() => parse_runtime(&mut cx, re, library.is_some(), &capabilities),
        _ => None,
    };

    if !cx.errors.is_empty() {
        return Err(into_diagnostics(cx.errors));
    }
    match (name, version, edition, toolchain) {
        (Some(name), Some(version), Some(edition), Some(toolchain)) => Ok(Manifest {
            name,
            version,
            edition,
            toolchain,
            toolchain_span,
            proof_profile,
            verification,
            capabilities,
            library,
            generator,
            dependencies,
            registry_dependencies,
            dependency_spans,
            strict_dependencies: strict_dependencies.unwrap_or(false),
            public_dependencies,
            language,
            runtime,
        }),
        // Every `None` above has pushed an error, so this arm is not reached; it fails closed.
        _ => Err(into_diagnostics(vec![Diagnostic::error(
            codes::MISSING,
            Span::new(file, 0, 0),
            "incomplete manifest",
        )])),
    }
}

/// The language the manifest text declares, read without reporting anything (for reading a
/// package's other files by the right rules when the manifest itself has errors). Text that is
/// not TOML, or that names no language this toolchain builds, is 0.1.
pub fn language_of(text: &str) -> Language {
    toml_doc::parse(text, FileId(0), "Kamotsu.toml").map(|root| declared_language(&root)).unwrap_or(Language::V0_1)
}

/// The language a manifest declares, read without reporting anything: the `[toolchain] makoto`
/// string when it names a language this toolchain builds, else 0.1 (whose rules then apply,
/// and [`Manifest::check_toolchain`] refuses the version).
fn declared_language(root: &[Entry]) -> Language {
    let Some(toml_doc::Value::Table(t)) = find(root, "toolchain").map(|e| &e.item.value) else { return Language::V0_1 };
    match find(t, "makoto").map(|e| &e.item.value) {
        Some(toml_doc::Value::String(v)) => Language::parse(v).unwrap_or(Language::V0_1),
        _ => Language::V0_1,
    }
}

/// `toolchain.proof_profile`: a profile of the manifest's language. In a 0.2 manifest a 0.1
/// profile is refused with `O0920` (D-193: a 0.1 profile belongs to the 0.1 toolchain).
fn check_profile(cx: &mut Cx, e: &Entry, name: &str, language: Language) -> Option<String> {
    let (own, other) = if language.is_02() { (PROFILES_02, PROFILES_01) } else { (PROFILES_01, PROFILES_02) };
    if own.contains(&name) {
        return Some(name.to_owned());
    }
    if language.is_02() && other.contains(&name) {
        cx.value_error(
            codes::PROFILE_01_REQUESTED,
            e,
            format!("proof profile `{name}` belongs to the 0.1 toolchain; a `makoto = \"0.2.0\"` package selects `makoto-linear/4`, `makoto-linear/5` or `saniwa/0.2` (D-193)"),
        );
    } else if other.contains(&name) {
        cx.value_error(
            codes::INVALID_VALUE,
            e,
            format!("proof profile `{name}` belongs to the 0.2 language; it needs `makoto = \"0.2.0\"` (this package names 0.1.0)"),
        );
    } else if language.is_02() {
        cx.value_error(codes::INVALID_VALUE, e, format!("unknown proof profile `{name}` (expected `makoto-linear/4`, `makoto-linear/5` or `saniwa/0.2`)"));
    } else {
        cx.value_error(codes::INVALID_VALUE, e,
            format!("unknown proof profile `{name}` (expected `makoto-linear/3`, `makoto-linear/2`, `makoto-linear/1` or `saniwa/0.1`)"));
    }
    None
}

/// [0.2] A `[capabilities]` key of a 0.2 manifest: one of the eight effect names, else
/// "not supported in 0.2" for `ffi` and `hw` and `O0923` for any other name.
fn capability_02(cx: &mut Cx, e: &Entry) -> Option<Capability> {
    if let Some(cap) = Capability::parse(&e.key) {
        return Some(cap);
    }
    if UNSUPPORTED_02_CAPABILITIES.contains(&e.key.as_str()) {
        cx.key_error(codes::UNSUPPORTED, e, format!("capability `{}` is not supported in 0.2", e.key));
    } else {
        cx.key_error(
            codes::UNKNOWN_CAPABILITY,
            e,
            format!("unknown capability `{}` in [capabilities]; 0.2 has `io alloc fs net time rand env thread`", e.key),
        );
    }
    None
}

/// [0.2] `[runtime]` (ch. 05 §11.1): only in a binary granted `thread` or a host effect,
/// `workers` and `task_stack_kib` only with `thread`, every value in range, no other key.
/// Every violation is `O0921`. The value is the table with defaults for omitted keys.
fn parse_runtime(cx: &mut Cx, e: &Entry, library: bool, granted: &BTreeSet<Capability>) -> Option<RuntimeConfig> {
    // A `[runtime]` that is not a table was reported with the root tables.
    let toml_doc::Value::Table(t) = &e.item.value else { return None };
    let before = cx.errors.len();
    for k in t {
        if !["workers", "task_stack_kib", "max_handles"].contains(&k.key.as_str()) {
            cx.key_error(codes::RUNTIME_TABLE, k, format!("unknown key `{}` in [runtime]; expected `workers`, `task_stack_kib` or `max_handles`", k.key));
        }
    }
    if library {
        cx.key_error(codes::RUNTIME_TABLE, e, "a source library has no `[runtime]`: the host runtime is configured by the binary that links it");
    } else if !needs_host_runtime(granted) {
        cx.key_error(
            codes::RUNTIME_TABLE,
            e,
            "`[runtime]` configures the host runtime of a binary with `thread` or a host effect (`env`, `fs`, `net`, `rand`, `time`), and this package is granted none",
        );
    }
    let threads = granted.contains(&Capability::Thread);
    let mut config = RuntimeConfig::DEFAULT;
    for (key, slot, range) in [
        ("workers", &mut config.workers, 0..=u32::MAX),
        ("task_stack_kib", &mut config.task_stack_kib, RuntimeConfig::TASK_STACK_KIB),
        ("max_handles", &mut config.max_handles, RuntimeConfig::MAX_HANDLES),
    ] {
        let Some(k) = find(t, key) else { continue };
        if key != "max_handles" && !threads {
            cx.key_error(codes::RUNTIME_TABLE, k, format!("`runtime.{key}` configures tasks and needs the `thread` capability"));
        }
        let Some(n) = cx.integer(k, &format!("runtime.{key}")) else { continue };
        match u32::try_from(n).ok().filter(|n| range.contains(n)) {
            Some(n) => *slot = n,
            None => cx.value_error(
                codes::RUNTIME_TABLE,
                k,
                format!("`runtime.{key}` is {}..={}, found {n}", range.start(), range.end()),
            ),
        }
    }
    (cx.errors.len() == before).then_some(config)
}

/// `dependencies.<name>.visibility`: whether the edge is public. Reports a value other than
/// `"public"` or `"private"`, and the key in a manifest without `strict_dependencies = true`.
fn visibility(cx: &mut Cx, e: &Entry, dependency: &str, strict: Option<bool>) -> bool {
    let context = format!("dependencies.{dependency}.visibility");
    let Some(value) = cx.string(e, &context) else { return false };
    if value != "public" && value != "private" {
        cx.value_error(codes::INVALID_VALUE, e, format!("`{context}` is \"public\" or \"private\", found \"{}\"", value.escape_debug()));
        return false;
    }
    if strict == Some(false) {
        cx.key_error(
            codes::INVALID_VALUE,
            e,
            format!("`{context}` has no effect unless `[package] strict_dependencies = true`; set that, or remove `visibility`"),
        );
        return false;
    }
    value == "public" && strict == Some(true)
}

fn parse_verification(cx: &mut Cx, t: &[Entry], v: &mut Verification) {
    cx.check_keys(t, VERIFICATION_KEYS, codes::UNKNOWN_KEY, "[verification]");
    for e in t {
        let ctx = format!("verification.{}", e.key);
        let key = e.key.as_str();
        if REQUIRED_KEYS.contains(&key) {
            if let Some(s) = cx.string(e, &ctx) {
                if s == "required" {
                    match key {
                        "memory_safety" => v.memory_safety = true,
                        "arithmetic_safety" => v.arithmetic_safety = true,
                        "functional_correctness" => v.functional_correctness = true,
                        _ => v.concurrency_safety = true,
                    }
                } else {
                    cx.value_error(
                        codes::INVALID_VALUE,
                        e,
                        format!("`{key}` accepts only \"required\" in 0.1, found \"{}\"", s.escape_debug()),
                    );
                }
            }
            continue;
        }
        match key {
            "verified_dependencies" => match cx.boolean(e, &ctx) {
                Some(true) => v.verified_dependencies = true,
                Some(false) => cx.value_error(
                    codes::INVALID_VALUE,
                    e,
                    "`verified_dependencies = false` is rejected: the dependency closure is always re-checked",
                ),
                None => {}
            },
            "verified_codegen" => v.verified_codegen = cx.boolean(e, &ctx),
            "allow_unproven_assumptions" => v.allow_unproven_assumptions = cx.boolean(e, &ctx),
            _ => {} // reported by check_keys
        }
    }
}

/// A required string key, validated by `check`; errors are pushed and `None` returned.
fn required_string(
    cx: &mut Cx,
    t: &[Entry],
    table_at: &Option<std::ops::Range<usize>>,
    table: &str,
    key: &str,
    check: impl Fn(&str) -> Result<(), String>,
) -> Option<String> {
    let Some(e) = find(t, key) else {
        cx.missing(table_at, &format!("key `{key}` in [{table}]"));
        return None;
    };
    let s = cx.string(e, &format!("{table}.{key}"))?;
    match check(s) {
        Ok(()) => Some(s.to_string()),
        Err(why) => {
            cx.value_error(codes::INVALID_VALUE, e, format!("invalid `{table}.{key}` \"{}\": {why}", s.escape_debug()));
            None
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const GOOD: &str = r#"[package]
name = "ledger"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.1.0"

[dependencies]

[verification]
memory_safety = "required"
arithmetic_safety = "required"
functional_correctness = "required"
concurrency_safety = "required"
verified_dependencies = true
verified_codegen = false
allow_unproven_assumptions = false

[capabilities]
io = true
"#;

    use crate::testutil::OUTLINE;

    fn codes_of(text: &str) -> Vec<String> {
        parse_manifest(text, FileId(0)).unwrap_err().iter().map(|d| d.code.clone()).collect()
    }

    #[test]
    fn parses_the_chapter_05_manifest() {
        let m = parse_manifest(GOOD, FileId(0)).unwrap();
        assert_eq!(m.name, "ledger");
        assert_eq!(m.version, "0.1.0");
        assert_eq!(m.edition, "2027");
        assert_eq!(m.toolchain, "0.1.0");
        assert!(m.proof_profile.is_none());
        assert_eq!(&GOOD[m.toolchain_span.lo as usize..m.toolchain_span.hi as usize], "\"0.1.0\"");
        let v = &m.verification;
        assert!(v.memory_safety && v.arithmetic_safety && v.functional_correctness && v.concurrency_safety);
        assert!(v.verified_dependencies);
        assert_eq!(v.verified_codegen, Some(false));
        assert_eq!(v.allow_unproven_assumptions, Some(false));
        assert_eq!(m.capabilities, BTreeSet::from([Capability::Io]));
        assert_eq!(m.language, Language::V0_1);
        assert_eq!((m.runtime, m.runtime_config()), (None, None));
        assert!(m.check_toolchain("0.1.0").is_ok());
        // A 0.2 toolchain builds 0.1 packages (S2-22, S2-30); any other toolchain does not.
        assert!(m.check_toolchain("0.2.0").is_ok());
        assert_eq!(m.check_toolchain("0.3.0").unwrap_err().code, codes::TOOLCHAIN_MISMATCH);
        let future = parse_manifest(&GOOD.replace("makoto = \"0.1.0\"", "makoto = \"0.3.0\""), FileId(0)).unwrap();
        assert_eq!(future.language, Language::V0_1);
        assert_eq!(future.check_toolchain("0.1.0").unwrap_err().code, codes::TOOLCHAIN_MISMATCH);
        assert!(future.check_toolchain("0.3.0").is_ok());
    }

    // ---- [0.2] ch. 05 §11.1 ----------------------------------------------------------------

    /// A 0.2 manifest: the chapter 05 manifest with `makoto = "0.2.0"`, the native 0.2
    /// profile, and a service's grants.
    fn good_02() -> String {
        GOOD.replace("makoto = \"0.1.0\"", "makoto = \"0.2.0\"\nproof_profile = \"makoto-linear/4\"")
            .replace("io = true", "io = true\nalloc = true\nnet = true\nthread = true\nfs = false")
    }

    #[test]
    fn a_02_manifest_grants_the_eight_effects_and_selects_a_02_profile() {
        let m = parse_manifest(&good_02(), FileId(0)).unwrap();
        assert_eq!(m.language, Language::V0_2);
        assert_eq!(m.proof_profile.as_deref(), Some("makoto-linear/4"));
        assert_eq!(m.capabilities, BTreeSet::from([Capability::Io, Capability::Alloc, Capability::Net, Capability::Thread]));
        assert!(m.check_toolchain("0.1.0").is_ok() && m.check_toolchain("0.2.0").is_ok());
        // No table: the defaults apply to a binary with `thread` or a host effect.
        assert_eq!(m.runtime, None);
        assert_eq!(m.runtime_config(), Some(RuntimeConfig::DEFAULT));
        assert_eq!(RuntimeConfig::DEFAULT, RuntimeConfig { workers: 0, task_stack_kib: 256, max_handles: 65536 });
        let all = good_02().replace("fs = false", "fs = true\ntime = true\nrand = true\nenv = true");
        assert_eq!(parse_manifest(&all, FileId(0)).unwrap().capabilities, BTreeSet::from(Capability::ALL));
        let lean = good_02().replace("makoto-linear/4", "saniwa/0.2");
        assert_eq!(parse_manifest(&lean, FileId(0)).unwrap().proof_profile.as_deref(), Some("saniwa/0.2"));
        // Only `io`: no host runtime, so no runtime configuration.
        let console = GOOD.replace("makoto = \"0.1.0\"", "makoto = \"0.2.0\"");
        let m = parse_manifest(&console, FileId(0)).unwrap();
        assert_eq!((m.language, m.runtime_config()), (Language::V0_2, None));
        // A library never has one, whatever it is granted.
        let lib = good_02().replace("[dependencies]", "[library]\nmodules = [\"net\"]\n[dependencies]");
        assert_eq!(parse_manifest(&lib, FileId(0)).unwrap().runtime_config(), None);
    }

    #[test]
    fn the_declared_language_of_text() {
        assert_eq!(language_of(GOOD), Language::V0_1);
        assert_eq!(language_of(&good_02()), Language::V0_2);
        assert_eq!(language_of(&good_02().replace("makoto-linear/4", "makoto-linear/3")), Language::V0_2);
        assert_eq!(language_of("[toolchain]\nmakoto = \"0.3.0\"\n"), Language::V0_1);
        assert_eq!(language_of("[toolchain\n"), Language::V0_1);
        assert_eq!(language_of(""), Language::V0_1);
    }

    #[test]
    fn a_02_package_asking_for_a_01_profile_is_refused_with_o0920() {
        for old in ["makoto-linear/3", "makoto-linear/2", "makoto-linear/1", "saniwa/0.1"] {
            let text = good_02().replace("makoto-linear/4", old);
            let d = parse_manifest(&text, FileId(0)).unwrap_err();
            let d = d.iter().next().unwrap();
            assert_eq!(d.code, codes::PROFILE_01_REQUESTED, "{old}");
            assert_eq!(&text[d.span.lo as usize..d.span.hi as usize], format!("\"{old}\""));
            assert!(d.message.contains("0.1 toolchain"), "{}", d.message);
        }
        assert!(codes_of(&good_02().replace("makoto-linear/4", "makoto-linear/5")).is_empty());
        assert_eq!(codes_of(&good_02().replace("makoto-linear/4", "makoto-linear/6")), [codes::INVALID_VALUE]);
        // The 0.2 profiles are not 0.1 profiles: a 0.1 manifest naming one is invalid, as before.
        for new in ["makoto-linear/4", "makoto-linear/5", "saniwa/0.2"] {
            let text = GOOD.replace("[toolchain]", &format!("[toolchain]\nproof_profile = \"{new}\""));
            assert_eq!(codes_of(&text), [codes::INVALID_VALUE], "{new}");
        }
    }

    #[test]
    fn capability_names_by_language() {
        // 0.1: unchanged diagnostics.
        assert_eq!(codes_of(&GOOD.replace("io = true", "io = true\nthread = true")), [codes::UNSUPPORTED]);
        let d = parse_manifest(&GOOD.replace("io = true", "io = true\nthread = true"), FileId(0)).unwrap_err();
        assert!(d.iter().next().unwrap().message.contains("not supported in 0.1"));
        assert_eq!(codes_of(&GOOD.replace("io = true", "io = true\nnetwork = true")), [codes::UNKNOWN_KEY]);
        // 0.2: `ffi` and `hw` stay unsupported; anything else unknown is O0923.
        for name in ["ffi", "hw"] {
            let text = good_02().replace("fs = false", &format!("{name} = true"));
            let d = parse_manifest(&text, FileId(0)).unwrap_err();
            let d = d.iter().next().unwrap();
            assert_eq!(d.code, codes::UNSUPPORTED);
            assert!(d.message.contains("not supported in 0.2"), "{}", d.message);
            assert_eq!(&text[d.span.lo as usize..d.span.hi as usize], name);
        }
        for name in ["network", "threads", "IO", "unsafe"] {
            assert_eq!(codes_of(&good_02().replace("fs = false", &format!("{name} = true"))), [codes::UNKNOWN_CAPABILITY], "{name}");
        }
        assert_eq!(codes_of(&good_02().replace("fs = false", "fs = \"yes\"")), [codes::WRONG_TYPE]);
    }

    #[test]
    fn the_runtime_table() {
        let with = |table: &str| format!("{}\n[runtime]\n{table}", good_02());
        let m = parse_manifest(&with("workers = 4\ntask_stack_kib = 512\nmax_handles = 128\n"), FileId(0)).unwrap();
        let config = RuntimeConfig { workers: 4, task_stack_kib: 512, max_handles: 128 };
        assert_eq!((m.runtime, m.runtime_config()), (Some(config), Some(config)));
        let m = parse_manifest(&with("max_handles = 16777216\n"), FileId(0)).unwrap();
        assert_eq!(m.runtime_config(), Some(RuntimeConfig { max_handles: 16_777_216, ..RuntimeConfig::DEFAULT }));
        let m = parse_manifest(&with("task_stack_kib = 64\n"), FileId(0)).unwrap();
        assert_eq!(m.runtime_config().unwrap().task_stack_kib, 64);
        assert!(parse_manifest(&with(""), FileId(0)).unwrap().runtime == Some(RuntimeConfig::DEFAULT));

        // Values out of range and unknown keys.
        for table in [
            "task_stack_kib = 63\n", "task_stack_kib = 8193\n", "max_handles = 127\n",
            "max_handles = 16777217\n", "workers = -1\n", "workers = 4294967296\n", "stack = 1\n",
        ] {
            assert_eq!(codes_of(&with(table)), [codes::RUNTIME_TABLE], "{table}");
        }
        assert_eq!(codes_of(&with("workers = \"4\"\n")), [codes::WRONG_TYPE]);
        assert_eq!(codes_of(&format!("runtime = 3\n{}", good_02())), [codes::WRONG_TYPE]);

        // Placement: not in a library; not without `thread` or a host effect; `workers` and
        // `task_stack_kib` only with `thread`.
        let lib = with("max_handles = 256\n").replace("[dependencies]", "[library]\nmodules = [\"net\"]\n[dependencies]");
        assert_eq!(codes_of(&lib), [codes::RUNTIME_TABLE]);
        let console = with("max_handles = 256\n").replace("alloc = true\nnet = true\nthread = true\n", "alloc = true\n");
        assert_eq!(codes_of(&console), [codes::RUNTIME_TABLE]);
        let no_threads = with("workers = 2\ntask_stack_kib = 128\nmax_handles = 256\n").replace("thread = true\n", "");
        assert_eq!(codes_of(&no_threads), [codes::RUNTIME_TABLE, codes::RUNTIME_TABLE]);
        let host_only = with("max_handles = 256\n").replace("thread = true\n", "");
        assert_eq!(parse_manifest(&host_only, FileId(0)).unwrap().runtime_config().unwrap().max_handles, 256);

        // In a 0.1 manifest `[runtime]` is an unknown table, exactly as before.
        assert_eq!(codes_of(&format!("{GOOD}\n[runtime]\nworkers = 1\n")), [codes::UNKNOWN_TABLE]);
    }

    #[test]
    fn proof_profile_accepts_only_recognized_producer_preferences() {
        let with_value = |value: &str| GOOD.replace("[toolchain]", &format!("[toolchain]\nproof_profile = {value}"));
        for valid in ["makoto-linear/1", "makoto-linear/2", "makoto-linear/3", "saniwa/0.1"] {
            let manifest = parse_manifest(&with_value(&format!("\"{valid}\"")), FileId(0)).unwrap();
            assert_eq!(manifest.proof_profile.as_deref(), Some(valid));
        }
        assert_eq!(codes_of(&with_value("\"makoto-linear/9999\"")), [codes::INVALID_VALUE]);
        assert_eq!(codes_of(&with_value("true")), [codes::WRONG_TYPE]);
    }

    #[test]
    fn minimal_manifest_and_denied_capability() {
        let m = parse_manifest(
            "[package]\nname = \"a\"\nversion = \"1.2.3\"\nedition = \"2027\"\n[toolchain]\nmakoto = \"0.1.0\"\n[capabilities]\nio = false\n",
            FileId(0),
        )
        .unwrap();
        assert_eq!(m.verification, Verification::default());
        assert!(m.capabilities.is_empty());
    }

    #[test]
    fn local_source_library_and_relative_dependency_manifest() {
        let text = GOOD.replace("[dependencies]", "[library]\nmodules = [\"decimal\"]\n[dependencies]\nword = { path = \"../word\" }");
        let parsed = parse_manifest(&text, FileId(0)).unwrap();
        assert_eq!(parsed.library, Some(BTreeSet::from(["decimal".to_owned()])));
        assert_eq!(parsed.dependencies["word"], "../word");
        for bad in [
            text.replace("[\"decimal\"]", "[]"),
            text.replace("[\"decimal\"]", "[\"a\", \"a\"]"),
            text.replace("[\"decimal\"]", "[\"main\"]"),
            text.replace("../word", "/absolute/path"),
            text.replace("../word", "https://registry.example/word"),
            text.replace("path =", "version ="),
            text.replace("word = {", "\"bad/name\" = {"),
        ] {
            assert!(parse_manifest(&bad, FileId(0)).is_err(), "{bad}");
        }
    }

    #[test]
    fn registry_dependency_preserves_the_origin_range_and_declaration_span() {
        for fields in [r#"registry = "Example-1", version = ">=1.2, <2""#, r#"version = ">=1.2, <2", registry = "Example-1""#] {
            let text = GOOD.replace("[dependencies]", &format!("[dependencies]\ncore = {{ path = \"../core\" }}\nword = {{ {fields} }}"));
            let manifest = parse_manifest(&text, FileId(3)).unwrap();
            let dep = &manifest.registry_dependencies["word"];
            assert_eq!(dep.registry, "Example-1");
            assert_eq!(dep.version, ">=1.2, <2");
            assert_eq!(manifest.dependencies.len(), 1);
            assert_eq!(manifest.dependencies["core"], "../core");
            let span = manifest.dependency_spans["word"];
            assert_eq!(span.file, FileId(3));
            assert_eq!(&text[span.lo as usize..span.hi as usize], "word");
        }
        for fields in [
            r#"registry = "../foreign", version = "*""#,
            r#"registry = "example", version = "^x.invalid""#,
            r#"registry = "example", version = true"#,
            r#"registry = "example""#, r#"version = "*""#,
            r#"path = "../word", registry = "example", version = "*""#,
            r#"registry = "example", version = "*", extra = true"#,
        ] {
            let text = GOOD.replace("[dependencies]", &format!("[dependencies]\nword = {{ {fields} }}"));
            assert!(parse_manifest(&text, FileId(0)).is_err(), "{fields}");
        }
    }

    #[test]
    fn verified_codegen_true_parses_as_a_claim() {
        let m = parse_manifest(&GOOD.replace("verified_codegen = false", "verified_codegen = true"), FileId(0)).unwrap();
        assert_eq!(m.verification.verified_codegen, Some(true));
        let m = parse_manifest(
            &GOOD.replace("allow_unproven_assumptions = false", "allow_unproven_assumptions = true"),
            FileId(0),
        )
        .unwrap();
        assert_eq!(m.verification.allow_unproven_assumptions, Some(true));
    }

    #[test]
    fn strict_dependencies_and_edge_visibility() {
        let deps = "[dependencies]\ncore = { path = \"../core\", visibility = \"public\" }\nword = { registry = \"example\", version = \"^1\", visibility = \"private\" }\nbare = { path = \"../bare\" }";
        let strict = GOOD.replace("edition = \"2027\"", "edition = \"2027\"\nstrict_dependencies = true").replace("[dependencies]", deps);
        let m = parse_manifest(&strict, FileId(0)).unwrap();
        assert!(m.strict_dependencies);
        assert_eq!(m.public_dependencies, BTreeSet::from(["core".to_owned()]));
        assert_eq!(m.dependencies.len(), 2);
        assert_eq!(m.registry_dependencies["word"], RegistryDependency { registry: "example".into(), version: "^1".into() });
        let plain = parse_manifest(GOOD, FileId(0)).unwrap();
        assert!(!plain.strict_dependencies && plain.public_dependencies.is_empty());
        let off = GOOD.replace("edition = \"2027\"", "edition = \"2027\"\nstrict_dependencies = false");
        assert!(!parse_manifest(&off, FileId(0)).unwrap().strict_dependencies);

        // `visibility` without strictness changes nothing, so it is refused at the key.
        let loose = GOOD.replace("[dependencies]", deps);
        let d = parse_manifest(&loose, FileId(0)).unwrap_err();
        let found: Vec<(String, &str)> = d.iter().map(|x| (x.code.clone(), &loose[x.span.lo as usize..x.span.hi as usize])).collect();
        assert_eq!(found, [(codes::INVALID_VALUE.to_string(), "visibility"), (codes::INVALID_VALUE.to_string(), "visibility")]);
        assert!(d.iter().all(|x| x.message.contains("strict_dependencies = true")));
        // Any other value, and a strictness that is not a Boolean.
        assert_eq!(codes_of(&strict.replace("\"public\"", "\"open\"")), [codes::INVALID_VALUE]);
        assert_eq!(codes_of(&strict.replace("\"public\"", "true")), [codes::WRONG_TYPE]);
        assert_eq!(codes_of(&strict.replace("strict_dependencies = true", "strict_dependencies = \"yes\"")), [codes::WRONG_TYPE]);
        assert_eq!(codes_of(&strict.replace("visibility = \"public\"", "visible = true")), [codes::UNKNOWN_KEY]);
    }

    #[test]
    fn outline_manifest_is_refused_in_0_1() {
        let diags = parse_manifest(OUTLINE, FileId(0)).unwrap_err();
        let msgs: Vec<String> = diags.iter().map(|d| format!("{} {}", d.code, d.message)).collect();
        // No [toolchain]; two dependencies; three unknown capability names.
        assert!(msgs.iter().any(|m| m.starts_with(codes::MISSING) && m.contains("[toolchain]")), "{msgs:?}");
        assert_eq!(msgs.iter().filter(|m| m.starts_with(codes::UNSUPPORTED) && m.contains("dependencies")).count(), 2);
        for cap in ["network", "filesystem", "threads"] {
            assert!(msgs.iter().any(|m| m.starts_with(codes::UNKNOWN_KEY) && m.contains(cap)), "{cap}");
        }
        // The diagnostics are sorted by position.
        let los: Vec<u32> = diags.iter().map(|d| d.span.lo).collect();
        let mut sorted = los.clone();
        sorted.sort();
        assert_eq!(los, sorted);
    }

    #[test]
    fn rejects_values_and_types() {
        for (from, to, code) in [
            ("memory_safety = \"required\"", "memory_safety = \"optional\"", codes::INVALID_VALUE),
            ("arithmetic_safety = \"required\"", "arithmetic_safety = true", codes::WRONG_TYPE),
            ("functional_correctness = \"required\"", "functional_correctness = \"Required\"", codes::INVALID_VALUE),
            ("concurrency_safety = \"required\"", "concurrency_safety = \"best-effort\"", codes::INVALID_VALUE),
            ("verified_dependencies = true", "verified_dependencies = false", codes::INVALID_VALUE),
            ("verified_codegen = false", "verified_codegen = \"no\"", codes::WRONG_TYPE),
            ("allow_unproven_assumptions = false", "allow_unproven_assumptions = 0", codes::WRONG_TYPE),
            ("edition = \"2027\"", "edition = \"2021\"", codes::INVALID_VALUE),
            ("version = \"0.1.0\"", "version = \"0.1\"", codes::INVALID_VALUE),
            ("name = \"ledger\"", "name = \"../ledger\"", codes::INVALID_VALUE),
            ("makoto = \"0.1.0\"", "makoto = \">=0.1\"", codes::INVALID_VALUE),
            ("io = true", "io = \"yes\"", codes::WRONG_TYPE),
            ("io = true", "io = 1.0", codes::WRONG_TYPE),
            ("version = \"0.1.0\"", "version = 1979-05-27", codes::WRONG_TYPE),
        ] {
            assert!(GOOD.contains(from), "{from}");
            assert_eq!(codes_of(&GOOD.replace(from, to)), vec![code.to_string()], "{to}");
        }
    }

    #[test]
    fn rejects_unknown_tables_keys_and_unsupported_features() {
        assert_eq!(codes_of(&format!("{GOOD}[workspace]\n")), vec![codes::UNKNOWN_TABLE]);
        assert_eq!(codes_of(&GOOD.replace("[toolchain]\n", "[toolchain]\nchannel = \"x\"\n")), vec![codes::UNKNOWN_KEY]);
        assert_eq!(codes_of(&GOOD.replace("io = true", "io = true\nnet = false")), vec![codes::UNSUPPORTED]);
        assert_eq!(codes_of(&GOOD.replace("io = true", "io = true\nnetwork = false")), vec![codes::UNKNOWN_KEY]);
        assert_eq!(codes_of(&GOOD.replace("[dependencies]\n", "[dependencies]\nnorito = \"1.0\"\n")), vec![codes::UNSUPPORTED]);
        assert_eq!(
            codes_of(&GOOD.replace("verified_codegen = false", "verified_codegen = false\nterminates = true")),
            vec![codes::UNKNOWN_KEY]
        );
        assert_eq!(
            codes_of(&format!("capabilities = 3\n{}", GOOD.replace("[capabilities]\nio = true\n", ""))),
            vec![codes::WRONG_TYPE]
        );
        // Missing keys and tables.
        assert_eq!(codes_of(&GOOD.replace("edition = \"2027\"\n", "")), vec![codes::MISSING]);
        assert_eq!(codes_of(&GOOD.replace("[toolchain]\nmakoto = \"0.1.0\"\n", "")), vec![codes::MISSING]);
        // A spanned error points at the offending key.
        let text = GOOD.replace("io = true", "io = true\nhw = true");
        let d = parse_manifest(&text, FileId(0)).unwrap_err();
        let d = d.iter().next().unwrap();
        assert_eq!(&text[d.span.lo as usize..d.span.hi as usize], "hw");
        // Not TOML at all.
        assert_eq!(codes_of("[package"), vec![codes::TOML_SYNTAX]);
    }
}
