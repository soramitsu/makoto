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

use crate::toml_doc::{self, find, Cx, Entry};
use crate::{codes, into_diagnostics, names, Capability, EDITION, FUTURE_CAPABILITIES};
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
    /// Check that the manifest names the running toolchain (`[toolchain] makoto` is exact: a
    /// different toolchain is a different build).
    pub fn check_toolchain(&self, running: &str) -> Result<(), Diagnostic> {
        if self.toolchain == running {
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
}

const ROOT_TABLES: &[&str] = &["package", "toolchain", "dependencies", "library", "verification", "capabilities", "generator"];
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
    for e in &root {
        if !ROOT_TABLES.contains(&e.key.as_str()) {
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
                        match name {
                            "makoto-linear/1" | "makoto-linear/2" | "makoto-linear/3" | "saniwa/0.1" => {
                                proof_profile = Some(name.to_owned())
                            }
                            _ => cx.value_error(codes::INVALID_VALUE, e,
                                format!("unknown proof profile `{name}` (expected `makoto-linear/3`, `makoto-linear/2`, `makoto-linear/1` or `saniwa/0.1`)")),
                        }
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
                match Capability::parse(&e.key) {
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
        }),
        // Every `None` above has pushed an error, so this arm is not reached; it fails closed.
        _ => Err(into_diagnostics(vec![Diagnostic::error(
            codes::MISSING,
            Span::new(file, 0, 0),
            "incomplete manifest",
        )])),
    }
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
        assert!(m.check_toolchain("0.1.0").is_ok());
        assert_eq!(m.check_toolchain("0.2.0").unwrap_err().code, codes::TOOLCHAIN_MISMATCH);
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
