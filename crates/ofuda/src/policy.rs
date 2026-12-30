//! Kotowari policy (`kotowari/05-toolchain.md` §5): the policy model, the strict `Kotowari.toml`
//! parser, the built-in bootstrap floor and strict policy, composition, and evaluation against
//! an Ofuda.
//!
//! Three policies are in play and **acceptance requires all three to pass**:
//!
//! - the **bootstrap floor** ([`evaluate_floor`]), built in and not configurable;
//! - the **package policy** ([`Policy::package`]): the source specification defaults, the
//!   manifest's `[verification]` shorthand and the package's `Kotowari.toml`, if any. The
//!   verifier recomputes it from source;
//! - the **verifier policy**: `kamotsu verify --policy P` ([`parse_policy`] with
//!   [`PolicyRole::Verifier`]), or [`Policy::strict`] without `--policy`.
//!
//! Composition ([`Policy::compose`]) is monotone: allow-lists intersect, minima take the
//! maximum, mandatory Booleans are or-ed, required families unite. For every Ofuda,
//! `evaluate(p.compose(q))` passes exactly when `evaluate(p)` and `evaluate(q)` both pass. No
//! key disables an obligation family, and a policy can only add requirements to the floor.
//!
//! The digest of a policy ([`Policy::digest`], kind `policy`) is over the canonical JSON of
//! its resolved record ([`Policy::to_json`]), because the package policy spans two files and
//! the strict policy has none.
//!
//! In `kamotsu verify` (ch. 05 §6.3) the predicates are evaluated twice: at step 6 with
//! [`Rebuild::NotPerformed`], where every source-checkable predicate is decided and the native
//! ones yield only [`codes::REBUILD_PENDING`] ([`Verdict::only_native_pending`]: "source-proof
//! replay passed" if the native environment is unavailable); and at step 8 with the rebuild's
//! outcome, which decides the rest.
//!
//! # 0.2 (ch. 05 §11.2)
//!
//! - `[capabilities] allow` names any of the eight capabilities; the strict policy keeps
//!   `allow = ["io"]`. An unknown name is `O0923`; `ffi` and `hw` are "not supported in 0.2".
//! - `[policy] allow_partial` ([`Policy::allow_partial`], default `false`): when false, a
//!   certificate listing a reachable partial function is refused with `O0922`. Composition
//!   takes the conjunction ("false wins"), so the conjunction law above still holds; but
//!   [`Policy::neutral`] has `allow_partial = false` and is therefore an identity of
//!   composition only for policies that do not allow partial functions. The package policy
//!   takes `allow_partial` from the package's own `Kotowari.toml` alone: no file, no partial
//!   functions.
//! - The resolved record has `"allow_partial": true` only when partial functions are allowed,
//!   so the record and digest of every policy that does not allow them, and so of every 0.1
//!   policy, are unchanged.
//! - A 0.1 package's own `Kotowari.toml` is read by the 0.1 rules ([`parse_policy_for`] with
//!   [`Language::V0_1`]): only `io`, and no `allow_partial` key. A verifier policy is read by
//!   the 0.2 rules whatever the certificate's language: a ceiling naming a 0.2 capability is
//!   harmless for a 0.1 certificate, which cannot contain one.

use crate::ofuda::{Ofuda, Status};
use crate::toml_doc::{self, find, Cx};
use crate::{
    canon, codes, into_diagnostics, names, Capability, Family, Language, Stage, FUTURE_CAPABILITIES,
    UNSUPPORTED_02_CAPABILITIES,
};
use crate::manifest::{Manifest, Verification};
use makoto_base::{digest, Diagnostic, Diagnostics, Digest, DigestKind, FileId, Span};
use serde_json::{json, Value};
use std::cell::OnceCell;
use std::collections::BTreeSet;

/// The axioms evidence may depend on (`kotowari/04-verification.md` §3.1). Anything else —
/// a native-evaluation axiom, `sorryAx` — is refused by the floor.
pub const ADMITTED_AXIOMS: [&str; 3] = ["Classical.choice", "Quot.sound", "propext"];

/// A resolved set of requirements.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Policy {
    /// `[policy] minimum_stage`; composed by maximum.
    pub minimum_stage: Stage,
    /// `[policy] kernels`: accepted kernel build digests. `None` (written `[]`) accepts only
    /// the running toolchain's kernel, which `kamotsu verify` always enforces by comparing
    /// the toolchain identity, so it adds nothing here. `Some(set)` additionally requires the
    /// certificate's kernel build to be in `set`; composed by intersection (`Some(∅)` accepts
    /// no kernel at all).
    pub kernels: Option<BTreeSet<Digest>>,
    /// `[specification] public_contracts_in_spec_files`; or-ed.
    pub public_contracts_in_spec_files: bool,
    /// `[specification] positive_examples`: minimum per public exec function; maximum.
    pub positive_examples: u32,
    /// `[specification] negative_examples`: minimum per non-exempt public exec function.
    pub negative_examples: u32,
    /// `[specification] review_attestations`; maximum. Enforced against independently verified signatures.
    pub review_attestations: u32,
    /// `[specification] reviewers` (verifier policy only); `None` when not given. Intersected.
    pub reviewers: Option<BTreeSet<String>>,
    /// `[capabilities] allow`: the ceiling; `None` when not given. Intersected.
    pub capabilities: Option<BTreeSet<Capability>>,
    /// `[reproducibility] rebuild`; or-ed.
    pub rebuild: bool,
    /// Families whose every obligation must be `proved` (from `[verification]`); united.
    pub families: BTreeSet<Family>,
    /// `concurrency_safety = "required"`: source execution is sequential. The native
    /// backend may schedule independent stores in parallel while preserving that execution.
    pub sequential_only: bool,
    /// `verified_dependencies = true`: the compiler rechecks the linked dependency closure.
    pub verified_dependencies: bool,
    /// `verified_codegen = true`: demands stage S3 and verified code generation. Fails on
    /// every bootstrap build.
    pub verified_codegen: bool,
    /// `allow_unproven_assumptions = false`: the assumption ledger is empty.
    pub empty_ledger: bool,
    /// `allow_unproven_assumptions = true`: refused for every release in 0.1.
    pub unproven_assumptions_requested: bool,
    /// [0.2] `[policy] allow_partial`: whether a reachable partial function is admitted.
    /// `false` everywhere unless a file says `true`; composed by conjunction (false wins).
    pub allow_partial: bool,
}

/// Which policy a `Kotowari.toml` is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PolicyRole {
    /// The package's own `Kotowari.toml` (a source file of the package).
    Package,
    /// A verifier policy (`kamotsu verify --policy`).
    Verifier,
}

impl Policy {
    /// The identity of composition: no requirement beyond the floor.
    pub fn neutral() -> Policy {
        Policy {
            minimum_stage: Stage::S0,
            kernels: None,
            public_contracts_in_spec_files: false,
            positive_examples: 0,
            negative_examples: 0,
            review_attestations: 0,
            reviewers: None,
            capabilities: None,
            rebuild: false,
            families: BTreeSet::new(),
            sequential_only: false,
            verified_dependencies: false,
            verified_codegen: false,
            empty_ledger: false,
            unproven_assumptions_requested: false,
            allow_partial: false,
        }
    }

    /// The built-in strict policy (ch. 05 §5.1): the verifier policy without `--policy`.
    pub fn strict() -> Policy {
        Policy {
            reviewers: Some(BTreeSet::new()),
            capabilities: Some(BTreeSet::from([Capability::Io])),
            rebuild: true,
            ..Policy::source_specification()
        }
    }

    /// The source specification defaults for compilation and release.
    fn source_specification() -> Policy {
        Policy {
            public_contracts_in_spec_files: true,
            positive_examples: 1,
            negative_examples: 1,
            ..Policy::neutral()
        }
    }

    /// The requirements the `[verification]` shorthand adds (ch. 05 §5.2).
    ///
    /// `functional_correctness = "required"` requires the `functional_correctness`,
    /// `termination`, `spec_wellformedness` and `specification_evidence` families, contracts
    /// of public exec functions in spec files, and example minima of at least the strict
    /// policy's (one positive, one negative).
    pub fn from_verification(v: &Verification) -> Policy {
        let mut p = Policy::neutral();
        if v.memory_safety {
            p.families.insert(Family::MemorySafety);
        }
        if v.arithmetic_safety {
            p.families.insert(Family::ArithmeticSafety);
        }
        if v.functional_correctness {
            p.families.extend([
                Family::FunctionalCorrectness,
                Family::Termination,
                Family::SpecWellformedness,
                Family::SpecificationEvidence,
            ]);
            p.public_contracts_in_spec_files = true;
            p.positive_examples = 1;
            p.negative_examples = 1;
        }
        p.sequential_only = v.concurrency_safety;
        p.verified_dependencies = v.verified_dependencies;
        p.verified_codegen = v.verified_codegen == Some(true);
        p.empty_ledger = v.allow_unproven_assumptions == Some(false);
        p.unproven_assumptions_requested = v.allow_unproven_assumptions == Some(true);
        p
    }

    /// The package policy combines the source specification defaults, the manifest's
    /// shorthand and `Kotowari.toml` (parsed with [`PolicyRole::Package`]), if present.
    /// [0.2] `allow_partial` is the file's: the defaults and the shorthand have no say in it.
    pub fn package(manifest: &Manifest, kotowari: Option<&Policy>) -> Policy {
        let shorthand =
            Policy::source_specification().compose(&Policy::from_verification(&manifest.verification));
        match kotowari {
            Some(file) => Policy { allow_partial: file.allow_partial, ..shorthand.compose(file) },
            None => shorthand,
        }
    }

    /// Monotone composition: the requirements of both.
    pub fn compose(&self, other: &Policy) -> Policy {
        fn meet<T: Ord + Clone>(a: &Option<BTreeSet<T>>, b: &Option<BTreeSet<T>>) -> Option<BTreeSet<T>> {
            match (a, b) {
                (None, x) | (x, None) => x.clone(),
                (Some(a), Some(b)) => Some(a.intersection(b).cloned().collect()),
            }
        }
        Policy {
            minimum_stage: self.minimum_stage.max(other.minimum_stage),
            kernels: meet(&self.kernels, &other.kernels),
            public_contracts_in_spec_files: self.public_contracts_in_spec_files
                || other.public_contracts_in_spec_files,
            positive_examples: self.positive_examples.max(other.positive_examples),
            negative_examples: self.negative_examples.max(other.negative_examples),
            review_attestations: self.review_attestations.max(other.review_attestations),
            reviewers: meet(&self.reviewers, &other.reviewers),
            capabilities: meet(&self.capabilities, &other.capabilities),
            rebuild: self.rebuild || other.rebuild,
            families: self.families.union(&other.families).copied().collect(),
            sequential_only: self.sequential_only || other.sequential_only,
            verified_dependencies: self.verified_dependencies || other.verified_dependencies,
            verified_codegen: self.verified_codegen || other.verified_codegen,
            empty_ledger: self.empty_ledger || other.empty_ledger,
            unproven_assumptions_requested: self.unproven_assumptions_requested
                || other.unproven_assumptions_requested,
            allow_partial: self.allow_partial && other.allow_partial,
        }
    }

    /// The resolved policy record whose canonical JSON is hashed by [`Policy::digest`].
    ///
    /// ```jsonc
    /// { "policy": 1, "minimum_stage": "S0", "kernels": null | ["sha256:…"],
    ///   "public_contracts_in_spec_files": true, "positive_examples": 1,
    ///   "negative_examples": 1, "review_attestations": 0, "reviewers": null | ["…"],
    ///   "capabilities": null | ["io"], "rebuild": true, "families": ["memory_safety", …],
    ///   "sequential_only": false, "verified_dependencies": false, "verified_codegen": false,
    ///   "empty_ledger": false, "unproven_assumptions_requested": false }
    /// ```
    /// Lists are sorted; `families` in the order of ch. 04 §1.1. [0.2] A policy that allows
    /// partial functions also has `"allow_partial": true`; the key is absent otherwise, so a
    /// policy that does not allow them has the record and digest it had in 0.1.
    pub fn to_json(&self) -> Value {
        let opt = |s: &Option<Vec<String>>| match s {
            None => Value::Null,
            Some(v) => json!(v),
        };
        let mut record = json!({
            "policy": 1,
            "minimum_stage": self.minimum_stage.as_str(),
            "kernels": opt(&self.kernels.as_ref().map(|k| k.iter().map(Digest::to_string).collect())),
            "public_contracts_in_spec_files": self.public_contracts_in_spec_files,
            "positive_examples": self.positive_examples,
            "negative_examples": self.negative_examples,
            "review_attestations": self.review_attestations,
            "reviewers": opt(&self.reviewers.as_ref().map(|r| r.iter().cloned().collect())),
            "capabilities": opt(&self.capabilities.as_ref().map(|c| c.iter().map(|c| c.as_str().to_string()).collect())),
            "rebuild": self.rebuild,
            "families": self.families.iter().map(|f| f.as_str()).collect::<Vec<_>>(),
            "sequential_only": self.sequential_only,
            "verified_dependencies": self.verified_dependencies,
            "verified_codegen": self.verified_codegen,
            "empty_ledger": self.empty_ledger,
            "unproven_assumptions_requested": self.unproven_assumptions_requested,
        });
        if self.allow_partial {
            record["allow_partial"] = json!(true);
        }
        record
    }

    /// The canonical bytes of [`Policy::to_json`].
    pub fn to_canonical_json(&self) -> String {
        canon(&self.to_json())
    }

    /// The policy digest (kind `policy`): recorded in `package_policy.digest` and part of the
    /// acceptance triple (Ofuda digest, artifact digest, policy digest).
    pub fn digest(&self) -> Digest {
        digest(DigestKind::Policy, self.to_canonical_json().as_bytes())
    }

    /// Requirements that no certificate of this toolchain (stage [`crate::TOOLCHAIN_STAGE`])
    /// can satisfy, whatever it contains. `kamotsu build --release` can report them before
    /// proving; [`evaluate`] reports the same reasons against a certificate.
    pub fn static_refusals(&self) -> Vec<Reason> {
        let mut out = Vec::new();
        if self.verified_codegen {
            out.push(reason_verified_codegen(crate::TOOLCHAIN_STAGE));
        }
        if self.unproven_assumptions_requested {
            out.push(reason_unproven_requested());
        }
        if self.minimum_stage > crate::TOOLCHAIN_STAGE {
            out.push(reason_stage(self.minimum_stage, crate::TOOLCHAIN_STAGE));
        }
        if self.kernels.as_ref().is_some_and(BTreeSet::is_empty) {
            out.push(Reason::new(
                codes::KERNEL_NOT_ACCEPTED,
                "policy.kernels",
                None,
                "the composed policy accepts no kernel build at all (the accepted lists do not intersect)",
            ));
        }
        out
    }
}

/// Parse a `Kotowari.toml` by the rules of this toolchain: a verifier policy, or the policy
/// of a 0.2 package (see [`parse_policy_for`]).
pub fn parse_policy(text: &str, file: FileId, role: PolicyRole) -> Result<Policy, Diagnostics> {
    parse_policy_for(text, file, role, Language::V0_2)
}

/// Parse a `Kotowari.toml` by the rules of `language`. Absent keys take the values of the
/// built-in strict policy ([`Policy::strict`]), so an incomplete file fails closed; a package
/// policy never has `reviewers` (`None`), which the verifier alone supplies. Under
/// [`Language::V0_1`] the file is read exactly as by the 0.1 toolchain; under
/// [`Language::V0_2`] `[capabilities] allow` names any of the eight capabilities and
/// `[policy]` also has `allow_partial` (ch. 05 §11.2).
pub fn parse_policy_for(text: &str, file: FileId, role: PolicyRole, language: Language) -> Result<Policy, Diagnostics> {
    let root = toml_doc::parse(text, file, "Kotowari.toml").map_err(|d| into_diagnostics(vec![d]))?;
    let mut cx = Cx::new(file);
    let mut p = Policy::strict();
    if role == PolicyRole::Package {
        p.reviewers = None;
    }
    cx.check_keys(&root, &["policy", "specification", "capabilities", "reproducibility", "updates"], codes::UNKNOWN_TABLE, "Kotowari.toml");
    for e in &root {
        // -- `[updates]` (milestone 8, package D) --
        if e.key == "updates" {
            // The update policy is read on its own (`parse_update_policy`) and is never part
            // of `Policy`, so it cannot move a policy digest or reach an Ofuda.
            if role == PolicyRole::Verifier {
                cx.key_error(
                    codes::UPDATES_IN_VERIFIER_POLICY,
                    e,
                    "`[updates]` belongs to a consuming root's own Kotowari.toml, where it governs `kamotsu update`; a verifier policy cannot contain it",
                );
            } else {
                read_updates(&mut cx, e);
            }
            continue;
        }
        // -- end `[updates]` --
        let Some(t) = (match e.key.as_str() {
            "policy" | "specification" | "capabilities" | "reproducibility" => cx.table(e, &e.key),
            _ => None,
        }) else {
            continue;
        };
        match e.key.as_str() {
            "policy" => {
                let keys: &[&str] =
                    if language.is_02() { &["minimum_stage", "kernels", "allow_partial"] } else { &["minimum_stage", "kernels"] };
                cx.check_keys(t, keys, codes::UNKNOWN_KEY, "[policy]");
                if let Some(k) = find(t, "allow_partial").filter(|_| language.is_02()) {
                    if let Some(b) = cx.boolean(k, "policy.allow_partial") {
                        p.allow_partial = b;
                    }
                }
                if let Some(k) = find(t, "minimum_stage") {
                    if let Some(s) = cx.string(k, "policy.minimum_stage") {
                        match Stage::parse(s) {
                            Some(st) => p.minimum_stage = st,
                            None => cx.value_error(
                                codes::INVALID_VALUE,
                                k,
                                format!("unknown stage \"{}\"; stages are S0 to S4", s.escape_debug()),
                            ),
                        }
                    }
                }
                if let Some(k) = find(t, "kernels") {
                    if let Some(list) = cx.string_array(k, "policy.kernels") {
                        let mut set = BTreeSet::new();
                        for (s, r) in list {
                            match s.parse::<Digest>() {
                                Ok(d) => {
                                    if !set.insert(d) {
                                        cx.error(codes::INVALID_VALUE, &r, format!("duplicate kernel build {s}"));
                                    }
                                }
                                Err(_) => cx.error(
                                    codes::INVALID_VALUE,
                                    &r,
                                    format!("\"{}\" is not a digest (`sha256:` and 64 lower-case hex digits)", s.escape_debug()),
                                ),
                            }
                        }
                        p.kernels = if set.is_empty() { None } else { Some(set) };
                    }
                }
            }
            "specification" => {
                cx.check_keys(
                    t,
                    &[
                        "public_contracts_in_spec_files",
                        "positive_examples",
                        "negative_examples",
                        "review_attestations",
                        "reviewers",
                    ],
                    codes::UNKNOWN_KEY,
                    "[specification]",
                );
                if let Some(k) = find(t, "public_contracts_in_spec_files") {
                    if let Some(b) = cx.boolean(k, "specification.public_contracts_in_spec_files") {
                        p.public_contracts_in_spec_files = b;
                    }
                }
                for (key, slot) in [
                    ("positive_examples", &mut p.positive_examples),
                    ("negative_examples", &mut p.negative_examples),
                    ("review_attestations", &mut p.review_attestations),
                ] {
                    if let Some(k) = find(t, key) {
                        if let Some(n) = cx.count(k, &format!("specification.{key}")) {
                            *slot = n;
                        }
                    }
                }
                if let Some(k) = find(t, "reviewers") {
                    if role == PolicyRole::Package {
                        cx.key_error(
                            codes::REVIEWERS_IN_PACKAGE_POLICY,
                            k,
                            "`reviewers` belongs to the verifier policy; a package cannot choose its own reviewers",
                        );
                    } else if let Some(list) = cx.string_array(k, "specification.reviewers") {
                        let mut set = BTreeSet::new();
                        for (s, r) in list {
                            if !names::is_opaque_name(s) {
                                cx.error(codes::INVALID_VALUE, &r, "a reviewer key is a non-empty string without whitespace");
                            } else if !set.insert(s.to_string()) {
                                cx.error(codes::INVALID_VALUE, &r, format!("duplicate reviewer `{s}`"));
                            }
                        }
                        p.reviewers = Some(set);
                    }
                }
            }
            "capabilities" => {
                cx.check_keys(t, &["allow"], codes::UNKNOWN_KEY, "[capabilities]");
                if let Some(k) = find(t, "allow") {
                    if let Some(list) = cx.string_array(k, "capabilities.allow") {
                        let mut set = BTreeSet::new();
                        for (s, r) in list {
                            match Capability::parse(s).filter(|c| c.in_language(language)) {
                                Some(c) => {
                                    if !set.insert(c) {
                                        cx.error(codes::INVALID_VALUE, &r, format!("duplicate capability `{s}`"));
                                    }
                                }
                                None if language.is_02() && UNSUPPORTED_02_CAPABILITIES.contains(&s) => {
                                    cx.error(codes::UNSUPPORTED, &r, format!("capability `{s}` is not supported in 0.2"))
                                }
                                None if language.is_02() => cx.error(
                                    codes::UNKNOWN_CAPABILITY,
                                    &r,
                                    format!("unknown capability \"{}\"; 0.2 has `io alloc fs net time rand env thread`", s.escape_debug()),
                                ),
                                None if FUTURE_CAPABILITIES.contains(&s) => {
                                    cx.error(codes::UNSUPPORTED, &r, format!("capability `{s}` is not supported in 0.1"))
                                }
                                None => cx.error(
                                    codes::INVALID_VALUE,
                                    &r,
                                    format!("unknown capability \"{}\"; 0.1 has only `io`", s.escape_debug()),
                                ),
                            }
                        }
                        p.capabilities = Some(set);
                    }
                }
            }
            _ => {
                cx.check_keys(t, &["rebuild"], codes::UNKNOWN_KEY, "[reproducibility]");
                if let Some(k) = find(t, "rebuild") {
                    if let Some(b) = cx.boolean(k, "reproducibility.rebuild") {
                        p.rebuild = b;
                    }
                }
            }
        }
    }
    if cx.errors.is_empty() {
        Ok(p)
    } else {
        Err(into_diagnostics(cx.errors))
    }
}

// -- `[updates]` (milestone 8, package D) --

/// The update policy of a consuming root: the `[updates]` table of its own `Kotowari.toml`
/// (`kotowari/05-toolchain.md`, "Compatibility labels and update policy").
///
/// It decides what `kamotsu update --apply` requires before it installs a proposal, and
/// nothing else. It is not a field of [`Policy`]: it never enters [`Policy::digest`] or an
/// Ofuda, it is never composed with the policy of a dependency, and a verifier policy that
/// contains it is refused (`O0202`). A dependency's own `[updates]` table is checked like
/// the rest of its file and then has no effect.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct UpdatePolicy {
    /// `require_certified`: every package whose pin or version an update changes must be
    /// labeled `certified_compatible` before the update is applied. Default `false`.
    pub require_certified: bool,
    /// The span of the `require_certified` key, when the table declares it: where a refusal
    /// under the policy points.
    pub declared: Option<Span>,
}

/// Read `[updates]` from a package's `Kotowari.toml`. The whole file must be a valid package
/// policy ([`parse_policy`] with [`PolicyRole::Package`]), so this reader accepts exactly the
/// files the package loader accepts. A file without the table, or a table without the key,
/// gives the default.
pub fn parse_update_policy(text: &str, file: FileId) -> Result<UpdatePolicy, Diagnostics> {
    parse_policy(text, file, PolicyRole::Package)?;
    let root = toml_doc::parse(text, file, "Kotowari.toml").map_err(|d| into_diagnostics(vec![d]))?;
    let mut cx = Cx::new(file);
    let updates = find(&root, "updates").map(|e| read_updates(&mut cx, e)).unwrap_or_default();
    if cx.errors.is_empty() {
        Ok(updates)
    } else {
        Err(into_diagnostics(cx.errors))
    }
}

/// The `[updates]` table: `require_certified`, a Boolean, and no other key.
fn read_updates(cx: &mut Cx, e: &toml_doc::Entry) -> UpdatePolicy {
    let mut updates = UpdatePolicy::default();
    if let Some(t) = cx.table(e, "updates") {
        cx.check_keys(t, &["require_certified"], codes::UNKNOWN_KEY, "[updates]");
        if let Some(k) = find(t, "require_certified") {
            updates.declared = Some(cx.span(&k.key_span));
            if let Some(b) = cx.boolean(k, "updates.require_certified") {
                updates.require_certified = b;
            }
        }
    }
    updates
}
// -- end `[updates]` --

/// Facts a policy is evaluated over that an Ofuda does not carry: regenerated from the
/// sources, or established by the rebuild.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Facts {
    /// Public exec functions (`module::name`) whose contract is **not** declared in a
    /// `.spec.mkt` file, regenerated from the sources. (The Ofuda schema of ch. 05 §6.2 has
    /// no field from which this follows.)
    pub public_fns_outside_spec_files: BTreeSet<String>,
    /// What rebuilding the artifact established.
    pub rebuild: Rebuild,
}

/// The outcome of rebuilding the artifact (ch. 05 §6.3 step 7, or the reproduction check of a
/// release build).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rebuild {
    /// Not performed (no native tool environment): native checks are pending, and the best
    /// possible outcome is "source-proof replay passed", never an acceptance.
    NotPerformed,
    /// Every byte of the rebuilt artifact equals the recorded and the presented artifact.
    Reproduced,
    /// The rebuild produced different bytes.
    Differed,
}

/// One reason a policy refuses a certificate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reason {
    /// The stable code ([`crate::codes`], `O09xx`).
    pub code: &'static str,
    /// The requirement that failed, e.g. `floor.proved`, `specification.negative_examples`.
    pub requirement: &'static str,
    /// What it failed for: an obligation id, a function, a capability, …
    pub subject: Option<String>,
    pub message: String,
}

impl Reason {
    fn new(code: &'static str, requirement: &'static str, subject: Option<String>, message: impl Into<String>) -> Reason {
        Reason { code, requirement, subject, message: message.into() }
    }

    /// The reason as an error diagnostic (no source span: the subject is in the message).
    pub fn to_diagnostic(&self) -> Diagnostic {
        let d = Diagnostic::error(self.code, Span::DUMMY, format!("policy refusal: {}", self.message))
            .with_note(format!("requirement `{}`", self.requirement));
        match (self.code, self.subject.as_deref().and_then(|f| f.split_once("::"))) {
            (codes::CONTRACT_NOT_SEALED, Some((module, _))) => d.with_note(format!(
                "declare it with a contract and examples in src/{module}.spec.mkt, or remove `pub` if only this package uses it"
            )),
            _ => d,
        }
    }
}

/// The result of evaluating one policy.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Verdict {
    /// True exactly when `reasons` is empty.
    pub pass: bool,
    /// Every failed requirement, in a deterministic order.
    pub reasons: Vec<Reason>,
}

impl Verdict {
    fn of(reasons: Vec<Reason>) -> Verdict {
        Verdict { pass: reasons.is_empty(), reasons }
    }

    /// True when the only reasons are pending native checks ([`codes::REBUILD_PENDING`]): the
    /// "source-proof replay passed" outcome, which is never an acceptance.
    pub fn only_native_pending(&self) -> bool {
        !self.pass && self.reasons.iter().all(|r| r.code == codes::REBUILD_PENDING)
    }

    pub fn to_diagnostics(&self) -> Vec<Diagnostic> {
        self.reasons.iter().map(Reason::to_diagnostic).collect()
    }
}

fn reason_verified_codegen(stage: Stage) -> Reason {
    Reason::new(
        codes::VERIFIED_CODEGEN,
        "verification.verified_codegen",
        None,
        format!(
            "`verified_codegen = true` demands stage S3 and verified code generation; the bootstrap toolchain provides stage {stage} rebuild evidence"
        ),
    )
}

fn reason_unproven_requested() -> Reason {
    Reason::new(
        codes::UNPROVEN_ASSUMPTIONS,
        "verification.allow_unproven_assumptions",
        None,
        "`allow_unproven_assumptions = true` is refused for release builds in 0.1",
    )
}

fn reason_attestations(n: u32) -> Reason {
    Reason::new(
        codes::ATTESTATIONS_UNAVAILABLE,
        "specification.review_attestations",
        None,
        format!("the policy requires {n} review attestation(s), but too few trusted reviewers signed these interfaces"),
    )
}

fn reason_stage(min: Stage, have: Stage) -> Reason {
    Reason::new(
        codes::STAGE_TOO_LOW,
        "policy.minimum_stage",
        None,
        format!("the policy demands stage {min} or higher; the toolchain provides stage {have}"),
    )
}

fn rebuild_reasons(ofuda: &Ofuda, facts: &Facts, requirement: &'static str, out: &mut Vec<Reason>) {
    match facts.rebuild {
        Rebuild::Reproduced => {}
        Rebuild::NotPerformed => out.push(Reason::new(
            codes::REBUILD_PENDING,
            requirement,
            None,
            "the artifact has not been rebuilt: native checks are pending",
        )),
        Rebuild::Differed => out.push(Reason::new(
            codes::NOT_REPRODUCED,
            requirement,
            None,
            "rebuilding did not reproduce the artifact bytes",
        )),
    }
    if !ofuda.codegen.reproducible {
        out.push(Reason::new(
            codes::NOT_REPRODUCED,
            requirement,
            None,
            "the certificate does not record a reproducible build (`codegen.reproducible` is false)",
        ));
    }
}

fn ledger_reasons(ofuda: &Ofuda, requirement: &'static str, out: &mut Vec<Reason>) {
    for a in &ofuda.assumptions {
        out.push(Reason::new(
            codes::LEDGER_NOT_EMPTY,
            requirement,
            Some(a.id.clone()),
            format!("the assumption ledger is not empty: {} `{}` at {}", a.kind.as_str(), a.id, a.span),
        ));
    }
}

/// Evaluate the bootstrap floor (ch. 05 §5): every obligation `proved`; the assumption ledger
/// empty; no evidence depending on an axiom outside [`ADMITTED_AXIOMS`] (so no
/// native-evaluation evidence); the artifact reproduced. Two defensive consistency checks are
/// added: the capability sets are nested and the summary counts the obligation list.
///
/// The floor's remaining requirements are established elsewhere and are preconditions of a
/// meaningful verdict: *every encoding canonical* by [`crate::read_ofuda`], and *the
/// regenerated goal list equal to the certified one* by [`crate::compare()`].
pub fn evaluate_floor(ofuda: &Ofuda, facts: &Facts) -> Verdict {
    let mut out = Vec::new();
    for o in &ofuda.obligations {
        if o.status != Status::Proved {
            out.push(Reason::new(
                codes::NOT_PROVED,
                "floor.proved",
                Some(o.id.to_string()),
                format!("obligation `{}` is {}, not proved", o.id, o.status.as_str()),
            ));
        }
    }
    ledger_reasons(ofuda, "floor.ledger", &mut out);
    for o in &ofuda.obligations {
        let extra: Vec<&str> =
            o.axioms.iter().map(String::as_str).filter(|a| !ADMITTED_AXIOMS.contains(a)).collect();
        if !extra.is_empty() {
            out.push(Reason::new(
                codes::AXIOM_NOT_ADMITTED,
                "floor.axioms",
                Some(o.id.to_string()),
                format!("the evidence for `{}` depends on axioms outside the admitted set: {}", o.id, extra.join(", ")),
            ));
        }
    }
    rebuild_reasons(ofuda, facts, "floor.reproduced", &mut out);
    let caps = &ofuda.capabilities;
    for (inner, outer, what) in [(&caps.used, &caps.granted, "used but not granted"), (&caps.reachable, &caps.used, "reachable but not used")] {
        for c in inner.difference(outer) {
            out.push(Reason::new(
                codes::CAPABILITY_CONFINEMENT,
                "floor.capabilities",
                Some(c.as_str().to_string()),
                format!("capability `{c}` is {what}"),
            ));
        }
    }
    let s = crate::ofuda::Summary::of(&ofuda.obligations);
    if s != ofuda.summary {
        out.push(Reason::new(
            codes::SUMMARY_INCONSISTENT,
            "floor.summary",
            None,
            format!(
                "the summary records {}/{}/{}/{} (total/proved/assumed/open) but the obligation list has {}/{}/{}/{}",
                ofuda.summary.total, ofuda.summary.proved, ofuda.summary.assumed, ofuda.summary.open,
                s.total, s.proved, s.assumed, s.open
            ),
        ));
    }
    Verdict::of(out)
}

/// Check the requirements that depend on the running compiler and the linked source.
pub fn compiler_reasons(policy: &Policy, stage: Stage, build: Digest, caps: &crate::ofuda::CapabilitySets) -> Vec<Reason> {
    let mut out = Vec::new();
    if policy.verified_codegen {
        out.push(reason_verified_codegen(stage));
    }
    // [policy]
    if policy.minimum_stage > stage {
        out.push(reason_stage(policy.minimum_stage, stage));
    }
    if let Some(accepted) = &policy.kernels {
        if !accepted.contains(&build) {
            out.push(Reason::new(
                codes::KERNEL_NOT_ACCEPTED,
                "policy.kernels",
                Some(build.to_string()),
                format!("kernel build {build} is not among the policy's accepted kernel builds"),
            ));
        }
    }

    // [capabilities]
    if let Some(allow) = &policy.capabilities {
        let all: BTreeSet<Capability> =
            caps.granted.iter().chain(&caps.used).chain(&caps.reachable).copied().collect();
        for c in all.difference(allow) {
            out.push(Reason::new(
                codes::CAPABILITY_NOT_ALLOWED,
                "capabilities.allow",
                Some(c.as_str().to_string()),
                format!("capability `{c}` is outside the policy's ceiling"),
            ));
        }
    }

    out
}

/// Evaluate a package or verifier policy against a certificate and the regenerated facts.
/// Each failed requirement yields a [`Reason`] with a stable code; the field
/// `ofuda.package_policy` is never read, so a package policy can be evaluated before it is
/// recorded.
pub fn evaluate(policy: &Policy, ofuda: &Ofuda, facts: &Facts) -> Verdict {
    evaluate_reviewed(policy, ofuda, facts, &BTreeSet::new())
}

/// Like the other regenerated facts, the distinct signer identities must come
/// from the verifier. Never use identities asserted by the artifact or publisher.
pub fn evaluate_reviewed(policy: &Policy, ofuda: &Ofuda, facts: &Facts, signed: &BTreeSet<String>) -> Verdict {
    Reviewed::new(ofuda, facts, signed).evaluate(policy)
}

/// Evaluate several policies on the same certificate and verifier-supplied facts.
/// The indices borrow only this certificate. Unproved rows stay in obligation order.
pub struct Reviewed<'a> {
    ofuda: &'a Ofuda,
    facts: &'a Facts,
    signed: &'a BTreeSet<String>,
    proved: OnceCell<BTreeSet<&'a str>>,
    unproved: OnceCell<Vec<&'a crate::ofuda::ObligationRecord>>,
}

impl<'a> Reviewed<'a> {
    /// Signers must be independently verified, as for [`evaluate_reviewed`].
    pub fn new(ofuda: &'a Ofuda, facts: &'a Facts, signed: &'a BTreeSet<String>) -> Self {
        Self { ofuda, facts, signed, proved: OnceCell::new(), unproved: OnceCell::new() }
    }

    /// Apply the root package or verifier policy to the complete certificate.
    pub fn evaluate(&self, policy: &Policy) -> Verdict {
        self.scoped(policy, &self.ofuda.capabilities, None)
    }

    /// Only grants, specification witnesses, unsealed contracts and partial
    /// functions are dependency-local. Obligations and assumptions remain global.
    pub fn dependency(
        &self, policy: &Policy, capabilities: &crate::ofuda::CapabilitySets, modules: &BTreeSet<String>,
    ) -> Verdict {
        self.scoped(policy, capabilities, Some(modules))
    }

    fn scoped(
        &self, policy: &Policy, capabilities: &crate::ofuda::CapabilitySets, modules: Option<&BTreeSet<String>>,
    ) -> Verdict {
        let (ofuda, facts, signed) = (self.ofuda, self.facts, self.signed);
        let mut out = compiler_reasons(policy, ofuda.stage, ofuda.toolchain.kernel.build, capabilities);
        if policy.unproven_assumptions_requested {
            out.push(reason_unproven_requested());
        }
        if policy.review_attestations > 0 {
            let trusted = signed.iter().filter(|s| policy.reviewers.as_ref().is_none_or(|keys| keys.contains(*s))).count();
            let unsealed = facts.public_fns_outside_spec_files.iter().any(|f| belongs(modules, f));
            if ofuda.interfaces.is_empty() || unsealed || trusted < policy.review_attestations as usize {
                out.push(reason_attestations(policy.review_attestations));
            }
        }

        // [specification]
        let empty = BTreeSet::new();
        let proved = if !ofuda.examples.is_empty() && (policy.positive_examples > 0 || policy.negative_examples > 0) {
            self.proved.get_or_init(|| {
                ofuda.obligations.iter().filter(|o| o.status == Status::Proved).map(|o| o.id.as_str()).collect()
            })
        } else {
            &empty
        };
        out.extend(scoped_specification_reasons(policy, &facts.public_fns_outside_spec_files, &ofuda.examples, proved, modules));

        // [reproducibility]
        if policy.rebuild {
            rebuild_reasons(ofuda, facts, "reproducibility.rebuild", &mut out);
        }

        // [verification]
        if !policy.families.is_empty() {
            let unproved = self.unproved.get_or_init(|| {
                ofuda.obligations.iter().filter(|o| o.status != Status::Proved).collect()
            });
            for o in unproved {
                let family = o.class.family();
                if policy.families.contains(&family) {
                    out.push(Reason::new(
                        codes::FAMILY_NOT_PROVED,
                        family_requirement(family),
                        Some(o.id.to_string()),
                        format!("obligation `{}` of family {family} is {}, not proved", o.id, o.status.as_str()),
                    ));
                }
            }
        }
        if policy.empty_ledger {
            ledger_reasons(ofuda, "verification.allow_unproven_assumptions", &mut out);
        }
        // [0.2] [policy] allow_partial
        out.extend(scoped_partial_reasons(policy, ofuda.partial(), modules));
        // No source capability creates threads. Preserving sequential behavior when scheduling
        // an independent native loop is part of the S0 backend's responsibility.
        // The certificate loader resolves the full closure. Kamotsu checks each dependency policy.

        Verdict::of(out)
    }
}

fn belongs(modules: Option<&BTreeSet<String>>, name: &str) -> bool {
    modules.is_none_or(|scope| name.split_once("::").is_some_and(|(module, _)| scope.contains(module)))
}

/// [0.2] `[policy] allow_partial = false` (ch. 05 §11.2): one `O0922` reason per reachable
/// partial function, in the certificate's order.
pub fn partial_reasons(policy: &Policy, partial: &[String]) -> Vec<Reason> {
    scoped_partial_reasons(policy, partial, None)
}

fn scoped_partial_reasons(policy: &Policy, partial: &[String], modules: Option<&BTreeSet<String>>) -> Vec<Reason> {
    if policy.allow_partial {
        return Vec::new();
    }
    partial
        .iter()
        .filter(|f| belongs(modules, f))
        .map(|f| {
            Reason::new(
                codes::PARTIAL_NOT_ALLOWED,
                "policy.allow_partial",
                Some(f.clone()),
                format!("`{f}` is a reachable partial function (it may diverge), and the policy does not set `allow_partial = true`"),
            )
        })
        .collect()
}

/// Evaluate the specification rules from regenerated source and replay facts.
pub fn specification_reasons(
    policy: &Policy,
    public_fns_outside_spec_files: &BTreeSet<String>,
    examples: &[crate::ofuda::ExampleRecord],
    proved: &BTreeSet<&str>,
) -> Vec<Reason> {
    scoped_specification_reasons(policy, public_fns_outside_spec_files, examples, proved, None)
}

/// For dependency closures, restrict both the function and the author of
/// each example to the selected modules. None selects the complete package.
pub fn scoped_specification_reasons(
    policy: &Policy,
    public_fns_outside_spec_files: &BTreeSet<String>,
    examples: &[crate::ofuda::ExampleRecord],
    proved: &BTreeSet<&str>,
    modules: Option<&BTreeSet<String>>,
) -> Vec<Reason> {
    let mut out = Vec::new();
    if policy.public_contracts_in_spec_files {
        for f in public_fns_outside_spec_files.iter().filter(|f| belongs(modules, f)) {
            out.push(Reason::new(
                codes::CONTRACT_NOT_SEALED,
                "specification.public_contracts_in_spec_files",
                Some(f.clone()),
                format!("public exec function `{f}` is not declared in a .spec.mkt file"),
            ));
        }
    }
    if policy.positive_examples > 0 || policy.negative_examples > 0 {
        // An example counts only when every one of its goals is in the list and proved.
        let counted = |uses: &[crate::ofuda::ExampleUse]| {
            uses.iter()
                .filter(|u| belongs(modules, &u.example) && !u.goals.is_empty() && u.goals.iter().all(|g| proved.contains(g.as_str())))
                .count()
        };
        for rec in examples.iter().filter(|rec| belongs(modules, &rec.function)) {
            let pos = counted(&rec.positive);
            if (pos as u64) < u64::from(policy.positive_examples) {
                out.push(Reason::new(
                    codes::POSITIVE_EXAMPLES,
                    "specification.positive_examples",
                    Some(rec.function.clone()),
                    format!(
                        "`{}` has {pos} proved positive example(s); the policy requires {}",
                        rec.function, policy.positive_examples
                    ),
                ));
            }
            if rec.exempt.is_none() {
                let neg = counted(&rec.negative);
                if (neg as u64) < u64::from(policy.negative_examples) {
                    out.push(Reason::new(
                        codes::NEGATIVE_EXAMPLES,
                        "specification.negative_examples",
                        Some(rec.function.clone()),
                        format!(
                            "`{}` has {neg} proved negative example(s); the policy requires {} (it is not exempt)",
                            rec.function, policy.negative_examples
                        ),
                    ));
                }
            }
        }
    }
    out
}

fn family_requirement(f: Family) -> &'static str {
    match f {
        Family::MemorySafety => "family.memory_safety",
        Family::ArithmeticSafety => "family.arithmetic_safety",
        Family::FunctionalCorrectness => "family.functional_correctness",
        Family::Termination => "family.termination",
        Family::SpecWellformedness => "family.spec_wellformedness",
        Family::SpecificationEvidence => "family.specification_evidence",
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::manifest::parse_manifest;
    use crate::ofuda::{Assumption, AssumptionKind, Exemption, Status};
    use crate::testutil::{self, sample_ofuda};

    fn facts() -> Facts {
        Facts { public_fns_outside_spec_files: BTreeSet::new(), rebuild: Rebuild::Reproduced }
    }

    fn codes_of(v: &Verdict) -> Vec<&'static str> {
        v.reasons.iter().map(|r| r.code).collect()
    }

    fn parse(text: &str, role: PolicyRole) -> Result<Policy, Vec<String>> {
        parse_policy(text, FileId(0), role).map_err(|d| d.iter().map(|d| d.code.clone()).collect())
    }

    const STRICT_TEXT: &str = r#"[policy]
minimum_stage = "S0"
kernels = []

[specification]
public_contracts_in_spec_files = true
positive_examples = 1
negative_examples = 1
review_attestations = 0
reviewers = []

[capabilities]
allow = ["io"]

[reproducibility]
rebuild = true
"#;

    #[test]
    fn the_chapter_05_file_is_the_strict_policy() {
        assert_eq!(parse(STRICT_TEXT, PolicyRole::Verifier).unwrap(), Policy::strict());
        // Absent keys take the strict values.
        assert_eq!(parse("", PolicyRole::Verifier).unwrap(), Policy::strict());
        let pkg = parse("", PolicyRole::Package).unwrap();
        assert_eq!(pkg.reviewers, None);
        assert_eq!(Policy { reviewers: Some(BTreeSet::new()), ..pkg }, Policy::strict());
    }

    #[test]
    fn policy_file_rejections() {
        let p = |s: &str| parse(s, PolicyRole::Verifier).unwrap_err();
        assert_eq!(p("[policy]\nminimum_stage = \"S9\"\n"), vec![codes::INVALID_VALUE]);
        assert_eq!(p("[policy]\nminimum_stage = 0\n"), vec![codes::WRONG_TYPE]);
        assert_eq!(p("[policy]\nkernels = [\"sha256:ABC\"]\n"), vec![codes::INVALID_VALUE]);
        assert_eq!(p("[policy]\nkernels = [1]\n"), vec![codes::WRONG_TYPE]);
        assert_eq!(p("[policy]\nstage = \"S0\"\n"), vec![codes::UNKNOWN_KEY]);
        assert_eq!(p("[policies]\n"), vec![codes::UNKNOWN_TABLE]);
        assert_eq!(p("[specification]\npositive_examples = -1\n"), vec![codes::INVALID_VALUE]);
        assert_eq!(p("[specification]\npositive_examples = 1.0\n"), vec![codes::WRONG_TYPE]);
        assert_eq!(p("[specification]\nreviewers = [\"a b\"]\n"), vec![codes::INVALID_VALUE]);
        assert_eq!(p("[specification]\nreviewers = [\"k\", \"k\"]\n"), vec![codes::INVALID_VALUE]);
        assert_eq!(p("[capabilities]\nallow = [\"io\", \"io\"]\n"), vec![codes::INVALID_VALUE]);
        // Capability names: the 0.1 rules for a 0.1 package's file, the 0.2 rules otherwise.
        let p01 = |s: &str| {
            parse_policy_for(s, FileId(0), PolicyRole::Package, Language::V0_1)
                .map_err(|d| d.iter().map(|d| d.code.clone()).collect::<Vec<_>>())
        };
        assert_eq!(p01("[capabilities]\nallow = [\"net\"]\n").unwrap_err(), vec![codes::UNSUPPORTED]);
        assert_eq!(p01("[capabilities]\nallow = [\"network\"]\n").unwrap_err(), vec![codes::INVALID_VALUE]);
        assert_eq!(p01("[policy]\nallow_partial = true\n").unwrap_err(), vec![codes::UNKNOWN_KEY]);
        assert_eq!(p01("[capabilities]\nallow = [\"io\"]\n").unwrap(), Policy { reviewers: None, ..Policy::strict() });
        assert_eq!(p("[capabilities]\nallow = [\"network\"]\n"), vec![codes::UNKNOWN_CAPABILITY]);
        assert_eq!(p("[capabilities]\nallow = [\"ffi\"]\n"), vec![codes::UNSUPPORTED]);
        assert_eq!(p("[capabilities]\nallow = [\"hw\", \"io\"]\n"), vec![codes::UNSUPPORTED]);
        assert_eq!(p("[capabilities]\nallow = [\"net\", \"net\"]\n"), vec![codes::INVALID_VALUE]);
        assert_eq!(p("[policy]\nallow_partial = 1\n"), vec![codes::WRONG_TYPE]);
        assert_eq!(p("[capabilities]\ndeny = []\n"), vec![codes::UNKNOWN_KEY]);
        assert_eq!(p("[reproducibility]\nrebuild = \"yes\"\n"), vec![codes::WRONG_TYPE]);
        assert_eq!(p("[reproducibility\n"), vec![codes::TOML_SYNTAX]);
        // reviewers is verifier policy only.
        assert_eq!(
            parse("[specification]\nreviewers = []\n", PolicyRole::Package).unwrap_err(),
            vec![codes::REVIEWERS_IN_PACKAGE_POLICY]
        );
        // Values that parse.
        let v = parse(
            &format!("[policy]\nminimum_stage = \"S3\"\nkernels = [\"{}\"]\n[specification]\nnegative_examples = 0\nreview_attestations = 2\nreviewers = [\"ed25519:ab\"]\n[capabilities]\nallow = []\n[reproducibility]\nrebuild = false\n", testutil::d(9)),
            PolicyRole::Verifier,
        )
        .unwrap();
        assert_eq!(v.minimum_stage, Stage::S3);
        assert_eq!(v.kernels, Some(BTreeSet::from([testutil::d(9)])));
        assert_eq!(v.negative_examples, 0);
        assert_eq!(v.review_attestations, 2);
        assert_eq!(v.capabilities, Some(BTreeSet::new()));
        assert!(!v.rebuild);
    }

    #[test]
    fn floor_and_strict_policy_accept_a_good_certificate() {
        let o = sample_ofuda();
        assert_eq!(evaluate_floor(&o, &facts()), Verdict { pass: true, reasons: vec![] });
        assert!(evaluate(&Policy::strict(), &o, &facts()).pass);
        assert!(evaluate(&Policy::neutral(), &o, &facts()).pass);
    }

    #[test]
    fn floor_refusals() {
        let mut o = sample_ofuda();
        o.obligations[0].status = Status::Assumed;
        o.summary = crate::ofuda::Summary::of(&o.obligations);
        assert_eq!(codes_of(&evaluate_floor(&o, &facts())), vec![codes::NOT_PROVED]);

        let mut o = sample_ofuda();
        o.assumptions.push(Assumption {
            kind: AssumptionKind::Assume,
            id: "main::helper#s3".into(),
            span: "src/main.mkt:9:5".into(),
            statement: "false".into(),
        });
        assert_eq!(codes_of(&evaluate_floor(&o, &facts())), vec![codes::LEDGER_NOT_EMPTY]);

        let mut o = sample_ofuda();
        o.obligations[1].axioms.insert("Lean.ofReduceBool".into());
        assert_eq!(codes_of(&evaluate_floor(&o, &facts())), vec![codes::AXIOM_NOT_ADMITTED]);

        let o = sample_ofuda();
        let pending = evaluate_floor(&o, &Facts { rebuild: Rebuild::NotPerformed, ..facts() });
        assert_eq!(codes_of(&pending), vec![codes::REBUILD_PENDING]);
        assert!(pending.only_native_pending());
        let differed = evaluate_floor(&o, &Facts { rebuild: Rebuild::Differed, ..facts() });
        assert_eq!(codes_of(&differed), vec![codes::NOT_REPRODUCED]);
        assert!(!differed.only_native_pending());
        let mut o = sample_ofuda();
        o.codegen.reproducible = false;
        assert_eq!(codes_of(&evaluate_floor(&o, &facts())), vec![codes::NOT_REPRODUCED]);

        let mut o = sample_ofuda();
        o.capabilities.granted.clear();
        assert_eq!(codes_of(&evaluate_floor(&o, &facts())), vec![codes::CAPABILITY_CONFINEMENT]);

        let mut o = sample_ofuda();
        o.summary.total += 1;
        assert_eq!(codes_of(&evaluate_floor(&o, &facts())), vec![codes::SUMMARY_INCONSISTENT]);
    }

    #[test]
    fn each_policy_requirement_refuses() {
        let o = sample_ofuda();
        let check = |p: Policy, f: &Facts, want: &[&str]| {
            let v = evaluate(&p, &o, f);
            assert_eq!(codes_of(&v), want, "{p:?}");
            assert_eq!(v.pass, want.is_empty());
        };
        let f = facts();
        check(Policy { minimum_stage: Stage::S1, ..Policy::strict() }, &f, &[codes::STAGE_TOO_LOW]);
        check(Policy { kernels: Some(BTreeSet::from([testutil::d(77)])), ..Policy::strict() }, &f, &[codes::KERNEL_NOT_ACCEPTED]);
        check(Policy { kernels: Some(BTreeSet::from([o.toolchain.kernel.build])), ..Policy::strict() }, &f, &[]);
        check(Policy { review_attestations: 1, ..Policy::strict() }, &f, &[codes::ATTESTATIONS_UNAVAILABLE]);
        check(Policy { capabilities: Some(BTreeSet::new()), ..Policy::strict() }, &f, &[codes::CAPABILITY_NOT_ALLOWED]);
        // Both functions of the sample have one positive example.
        check(Policy { positive_examples: 2, ..Policy::strict() }, &f, &[codes::POSITIVE_EXAMPLES, codes::POSITIVE_EXAMPLES]);
        check(Policy { verified_codegen: true, ..Policy::neutral() }, &f, &[codes::VERIFIED_CODEGEN]);
        check(Policy { unproven_assumptions_requested: true, ..Policy::neutral() }, &f, &[codes::UNPROVEN_ASSUMPTIONS]);
        let outside = Facts { public_fns_outside_spec_files: BTreeSet::from(["main::helper".to_string()]), ..facts() };
        check(Policy::strict(), &outside, &[codes::CONTRACT_NOT_SEALED]);
        check(Policy::neutral(), &outside, &[]);
        check(Policy::strict(), &Facts { rebuild: Rebuild::NotPerformed, ..facts() }, &[codes::REBUILD_PENDING]);
        check(Policy::neutral(), &Facts { rebuild: Rebuild::NotPerformed, ..facts() }, &[]);
    }

    #[test]
    fn example_minima_and_the_singleton_exemption() {
        let f = facts();
        // The sample has `main::get` (one positive, one negative) and the exempt `main::log`
        // (one positive, no negative).
        let o = sample_ofuda();
        assert!(evaluate(&Policy::strict(), &o, &f).pass);
        // Without the exemption, `main::log` fails the negative minimum.
        let mut no_exempt = o.clone();
        no_exempt.examples[1].exempt = None;
        let v = evaluate(&Policy::strict(), &no_exempt, &f);
        assert_eq!(codes_of(&v), vec![codes::NEGATIVE_EXAMPLES]);
        assert_eq!(v.reasons[0].subject.as_deref(), Some("main::log"));
        // An exempt function still owes its positive minimum.
        let mut no_pos = o.clone();
        no_pos.examples[1].positive.clear();
        let v = evaluate(&Policy::strict(), &no_pos, &f);
        assert_eq!(codes_of(&v), vec![codes::POSITIVE_EXAMPLES]);
        assert_eq!(v.reasons[0].subject.as_deref(), Some("main::log"));
        // An example whose goal is not proved does not count.
        let mut open = o.clone();
        let goal = open.examples[0].negative[0].goals[0].clone();
        let ob = open.obligations.iter_mut().find(|x| x.id == goal).unwrap();
        ob.status = Status::Open;
        ob.evidence = None;
        ob.axioms.clear();
        let v = evaluate(&Policy::strict(), &open, &f);
        assert_eq!(codes_of(&v), vec![codes::NEGATIVE_EXAMPLES]);
        // A negative minimum of 0 accepts it; the exemption reason is the only value.
        assert!(evaluate(&Policy { negative_examples: 0, ..Policy::strict() }, &no_exempt, &f).pass);
        assert_eq!(o.examples[1].exempt, Some(Exemption::SingletonOutcome));
    }

    #[test]
    fn shorthand_families_and_ledger() {
        let f = facts();
        let mut o = sample_ofuda();
        let idx = o.obligations.iter().position(|x| x.class == crate::ObligationClass::Overflow).unwrap();
        o.obligations[idx].status = Status::Open;
        o.obligations[idx].evidence = None;
        o.obligations[idx].axioms.clear();
        o.summary = crate::ofuda::Summary::of(&o.obligations);
        let arith = Policy::from_verification(&Verification { arithmetic_safety: true, ..Default::default() });
        let v = evaluate(&arith, &o, &f);
        assert_eq!(codes_of(&v), vec![codes::FAMILY_NOT_PROVED]);
        assert_eq!(v.reasons[0].requirement, "family.arithmetic_safety");
        let mem = Policy::from_verification(&Verification { memory_safety: true, ..Default::default() });
        assert!(evaluate(&mem, &o, &f).pass);
        // allow_unproven_assumptions = false: the ledger must be empty.
        let mut o = sample_ofuda();
        o.assumptions.push(Assumption {
            kind: AssumptionKind::Axiom,
            id: "main::ax".into(),
            span: "src/main.proof.mkt:1:1".into(),
            statement: "1 == 2".into(),
        });
        let strict_ledger = Policy::from_verification(&Verification { allow_unproven_assumptions: Some(false), ..Default::default() });
        assert_eq!(codes_of(&evaluate(&strict_ledger, &o, &f)), vec![codes::LEDGER_NOT_EMPTY]);
        // allow_unproven_assumptions = true is refused even with an empty ledger.
        let lax = Policy::from_verification(&Verification { allow_unproven_assumptions: Some(true), ..Default::default() });
        assert_eq!(codes_of(&evaluate(&lax, &sample_ofuda(), &f)), vec![codes::UNPROVEN_ASSUMPTIONS]);
        assert_eq!(lax.static_refusals().len(), 1);
        // concurrency_safety and verified_dependencies are satisfied in 0.1.
        let c = Policy::from_verification(&Verification { concurrency_safety: true, verified_dependencies: true, ..Default::default() });
        assert!(evaluate(&c, &sample_ofuda(), &f).pass);
        assert!(c.static_refusals().is_empty());
    }

    #[test]
    fn the_outline_verification_table_refuses_on_verified_codegen_alone() {
        // The outline's manifest is refused by the 0.1 parser for its dependencies and
        // capability names (see manifest tests). Its `[verification]` table, which is valid
        // 0.1 syntax, refuses a certificate with every proof accepted — on
        // `verified_codegen = true` and nothing else.
        let outline = testutil::OUTLINE;
        let start = outline.find("[verification]").unwrap();
        let end = outline.find("[capabilities]").unwrap();
        let text = format!(
            "[package]\nname = \"ledger\"\nversion = \"0.1.0\"\nedition = \"2027\"\n[toolchain]\nmakoto = \"0.1.0\"\n{}[capabilities]\nio = true\n",
            &outline[start..end]
        );
        let m = parse_manifest(&text, FileId(0)).unwrap();
        let pkg = Policy::package(&m, None);
        let o = sample_ofuda();
        assert!(evaluate_floor(&o, &facts()).pass);
        let v = evaluate(&pkg, &o, &facts());
        assert_eq!(codes_of(&v), vec![codes::VERIFIED_CODEGEN]);
        assert_eq!(pkg.static_refusals().iter().map(|r| r.code).collect::<Vec<_>>(), vec![codes::VERIFIED_CODEGEN]);
        // With `verified_codegen = false` the same package policy passes.
        let m2 = parse_manifest(&text.replace("verified_codegen = true", "verified_codegen = false"), FileId(0)).unwrap();
        assert!(evaluate(&Policy::package(&m2, None), &o, &facts()).pass);
    }

    #[test]
    fn composition_rules() {
        let a = Policy {
            minimum_stage: Stage::S1,
            kernels: Some(BTreeSet::from([testutil::d(1), testutil::d(2)])),
            positive_examples: 3,
            negative_examples: 0,
            capabilities: Some(BTreeSet::from([Capability::Io])),
            reviewers: Some(BTreeSet::from(["x".to_string(), "y".to_string()])),
            families: BTreeSet::from([Family::MemorySafety]),
            ..Policy::neutral()
        };
        let b = Policy {
            minimum_stage: Stage::S0,
            kernels: Some(BTreeSet::from([testutil::d(2), testutil::d(3)])),
            positive_examples: 1,
            negative_examples: 2,
            capabilities: Some(BTreeSet::new()),
            reviewers: None,
            rebuild: true,
            verified_codegen: true,
            families: BTreeSet::from([Family::Termination]),
            ..Policy::neutral()
        };
        let c = a.compose(&b);
        assert_eq!(c.minimum_stage, Stage::S1); // minima: maximum
        assert_eq!(c.kernels, Some(BTreeSet::from([testutil::d(2)]))); // allow-lists intersect
        assert_eq!(c.positive_examples, 3);
        assert_eq!(c.negative_examples, 2);
        assert_eq!(c.capabilities, Some(BTreeSet::new()));
        assert_eq!(c.reviewers, a.reviewers); // None is the identity
        assert!(c.rebuild && c.verified_codegen); // mandatory Booleans: or
        assert_eq!(c.families, BTreeSet::from([Family::MemorySafety, Family::Termination]));
        // Commutative, idempotent, neutral identity.
        assert_eq!(c, b.compose(&a));
        assert_eq!(a.compose(&a), a);
        assert_eq!(a.compose(&Policy::neutral()), a);
        // Disjoint kernel lists accept nothing, and say so statically.
        let none = Policy { kernels: Some(BTreeSet::from([testutil::d(1)])), ..Policy::neutral() }
            .compose(&Policy { kernels: Some(BTreeSet::from([testutil::d(3)])), ..Policy::neutral() });
        assert_eq!(none.kernels, Some(BTreeSet::new()));
        assert!(none.static_refusals().iter().any(|r| r.code == codes::KERNEL_NOT_ACCEPTED));
    }

    #[test]
    fn composition_is_conjunction_of_verdicts() {
        let f = facts();
        let base = sample_ofuda();
        let mut variants = vec![base.clone()];
        let mut v = base.clone();
        v.examples[0].negative.clear();
        variants.push(v);
        let mut v = base.clone();
        v.obligations[0].status = Status::Open;
        v.obligations[0].evidence = None;
        v.obligations[0].axioms.clear();
        variants.push(v);
        let policies = [
            Policy::strict(),
            Policy::neutral(),
            Policy { minimum_stage: Stage::S2, ..Policy::neutral() },
            Policy::from_verification(&Verification { memory_safety: true, arithmetic_safety: true, functional_correctness: true, ..Default::default() }),
            Policy { capabilities: Some(BTreeSet::new()), negative_examples: 0, ..Policy::strict() },
        ];
        for o in &variants {
            for p in &policies {
                for q in &policies {
                    let both = evaluate(p, o, &f).pass && evaluate(q, o, &f).pass;
                    assert_eq!(evaluate(&p.compose(q), o, &f).pass, both);
                }
            }
        }
    }

    #[test]
    fn package_policy_and_digest() {
        let m = parse_manifest(
            "[package]\nname = \"a\"\nversion = \"0.1.0\"\nedition = \"2027\"\n[toolchain]\nmakoto = \"0.1.0\"\n[verification]\nfunctional_correctness = \"required\"\n",
            FileId(0),
        )
        .unwrap();
        let shorthand = Policy::package(&m, None);
        assert!(shorthand.public_contracts_in_spec_files);
        assert_eq!((shorthand.positive_examples, shorthand.negative_examples), (1, 1));
        let implicit = Manifest { verification: Verification::default(), ..m.clone() };
        assert_eq!(Policy::package(&implicit, None), Policy::source_specification());
        let file = parse("[specification]\npositive_examples = 2\n", PolicyRole::Package).unwrap();
        let pkg = Policy::package(&m, Some(&file));
        assert_eq!(pkg.positive_examples, 2);
        assert_eq!(pkg.reviewers, None);
        // The digest is over the canonical record and changes with any requirement.
        assert_eq!(pkg.digest(), pkg.clone().digest());
        assert_ne!(pkg.digest(), shorthand.digest());
        assert_ne!(Policy::strict().digest(), Policy::neutral().digest());
        let text = Policy::strict().to_canonical_json();
        assert!(makoto_base::from_canonical(&text).is_ok());
        assert!(text.contains("\"minimum_stage\":\"S0\""));
    }

    // ---- [0.2] ch. 05 §11.2 ----------------------------------------------------------------

    #[test]
    fn a_02_policy_names_the_eight_capabilities() {
        let v = parse("[capabilities]\nallow = [\"thread\", \"io\", \"net\", \"alloc\", \"fs\", \"time\", \"rand\", \"env\"]\n", PolicyRole::Verifier).unwrap();
        assert_eq!(v.capabilities, Some(BTreeSet::from(Capability::ALL)));
        assert_eq!(v.to_json()["capabilities"], json!(["alloc", "env", "fs", "io", "net", "rand", "thread", "time"]));
        // The strict policy is unchanged: `io` only, no partial functions.
        assert_eq!(Policy::strict().capabilities, Some(BTreeSet::from([Capability::Io])));
        assert!(!Policy::strict().allow_partial);
        // The ceiling refuses a 0.2 capability outside it, and admits one inside it.
        let o = testutil::sample_ofuda_02();
        let allow = |names: &[Capability]| Policy { capabilities: Some(names.iter().copied().collect()), allow_partial: true, ..Policy::strict() };
        let v = evaluate(&allow(&[Capability::Io, Capability::Alloc, Capability::Net]), &o, &facts());
        assert_eq!(codes_of(&v), vec![codes::CAPABILITY_NOT_ALLOWED]);
        assert_eq!(v.reasons[0].subject.as_deref(), Some("thread"));
        assert!(evaluate(&allow(&Capability::ALL), &o, &facts()).pass);
    }

    #[test]
    fn dependency_verdict_matches_materialized_scopes_including_reason_order() {
        let mut o = testutil::sample_ofuda_02();
        let dep_caps = sample_ofuda().capabilities;
        o.examples[0].negative[0].example = "consumer::@example2".into();
        o.examples[1].function = "consumer::log".into();
        o.services.as_mut().unwrap().partial.push("consumer::run".into());
        o.obligations[0].status = Status::Open;
        o.obligations[2].status = Status::Assumed;
        o.assumptions.push(Assumption {
            kind: AssumptionKind::Axiom, id: "main::ax".into(),
            span: "src/main.proof.mkt:1:1".into(), statement: "1 == 2".into(),
        });
        let facts = Facts {
            public_fns_outside_spec_files: BTreeSet::from(["consumer::log".into()]),
            rebuild: Rebuild::NotPerformed,
        };
        let policy = Policy {
            review_attestations: 1,
            reviewers: Some(BTreeSet::from(["trusted".into()])),
            families: o.obligations.iter().map(|row| row.class.family()).collect(),
            empty_ledger: true,
            ..Policy::strict()
        };
        for signer in ["trusted", "unknown"] {
            let signed = BTreeSet::from([signer.to_owned()]);
            let reviewed = Reviewed::new(&o, &facts, &signed);
            reviewed.evaluate(&Policy::neutral());
            let root = reviewed.evaluate(&policy);
            for modules in [
                BTreeSet::new(), BTreeSet::from(["main".into()]), BTreeSet::from(["consumer".into()]),
                BTreeSet::from(["main".into(), "consumer".into()]),
            ] {
                // The former driver copied the certificate and retained only the
                // selected functions, example authors, unsealed facts and partials.
                let owns = |s: &str| s.split_once("::").is_some_and(|(m, _)| modules.contains(m));
                let mut scoped = o.clone();
                scoped.capabilities = dep_caps.clone();
                scoped.examples.retain(|e| owns(&e.function));
                for e in &mut scoped.examples {
                    e.positive.retain(|u| owns(&u.example));
                    e.negative.retain(|u| owns(&u.example));
                }
                scoped.services.as_mut().unwrap().partial.retain(|f| owns(f));
                let mut local = facts.clone();
                local.public_fns_outside_spec_files.retain(|f| owns(f));
                let expected = evaluate_reviewed(&policy, &scoped, &local, &signed);
                assert_eq!(reviewed.dependency(&policy, &dep_caps, &modules), expected);
                assert_eq!(reviewed.evaluate(&policy), root);
            }
        }
    }

    #[test]
    fn allow_partial_is_false_by_default_and_false_wins() {
        let o = testutil::sample_ofuda_02();
        let f = facts();
        let everything = Policy { capabilities: None, ..Policy::strict() };
        // The sample lists two partial functions: one refusal each, in the listed order.
        let v = evaluate(&everything, &o, &f);
        assert_eq!(codes_of(&v), vec![codes::PARTIAL_NOT_ALLOWED, codes::PARTIAL_NOT_ALLOWED]);
        assert_eq!(v.reasons.iter().map(|r| r.subject.as_deref().unwrap()).collect::<Vec<_>>(), ["main::main", "main::serve"]);
        assert_eq!(v.reasons[0].requirement, "policy.allow_partial");
        assert!(evaluate(&Policy { allow_partial: true, ..everything.clone() }, &o, &f).pass);
        assert_eq!(codes_of(&evaluate(&Policy::neutral(), &o, &f)), vec![codes::PARTIAL_NOT_ALLOWED; 2]);
        // No partial function: nothing to refuse.
        let mut total = o.clone();
        total.services.as_mut().unwrap().partial.clear();
        assert!(evaluate(&everything, &total, &f).pass);
        // The file decides; composition is a conjunction.
        let yes = parse("[policy]\nallow_partial = true\n", PolicyRole::Verifier).unwrap();
        let no = parse("[policy]\nallow_partial = false\n", PolicyRole::Verifier).unwrap();
        assert!(yes.allow_partial && !no.allow_partial);
        assert!(!parse("", PolicyRole::Verifier).unwrap().allow_partial);
        assert!(yes.compose(&yes).allow_partial);
        assert!(!yes.compose(&no).allow_partial && !no.compose(&yes).allow_partial);
        assert!(!yes.compose(&Policy::neutral()).allow_partial);
        // The conjunction law over certificates with and without partial functions.
        let policies = [yes.clone(), no.clone(), Policy::neutral(), Policy { allow_partial: true, ..Policy::neutral() }, Policy::strict()];
        for cert in [&o, &total] {
            for p in &policies {
                for q in &policies {
                    let both = evaluate(p, cert, &f).pass && evaluate(q, cert, &f).pass;
                    assert_eq!(evaluate(&p.compose(q), cert, &f).pass, both);
                }
            }
        }
    }

    #[test]
    fn the_package_policy_takes_allow_partial_from_its_own_file() {
        let m = parse_manifest(
            "[package]\nname = \"a\"\nversion = \"0.1.0\"\nedition = \"2027\"\n[toolchain]\nmakoto = \"0.2.0\"\n[verification]\nfunctional_correctness = \"required\"\n",
            FileId(0),
        )
        .unwrap();
        assert!(!Policy::package(&m, None).allow_partial);
        let file = parse("[policy]\nallow_partial = true\n", PolicyRole::Package).unwrap();
        let pkg = Policy::package(&m, Some(&file));
        assert!(pkg.allow_partial);
        assert_eq!(Policy { allow_partial: false, ..pkg.clone() }, Policy::package(&m, Some(&Policy { allow_partial: false, ..file })));
        // The record has the key only when partial functions are allowed.
        assert_eq!(pkg.to_json()["allow_partial"], json!(true));
        assert!(!Policy::package(&m, None).to_canonical_json().contains("allow_partial"));
        assert!(!Policy::strict().to_canonical_json().contains("allow_partial"));
        assert_ne!(pkg.digest(), Policy { allow_partial: false, ..pkg.clone() }.digest());
    }

    /// Every 0.1 policy keeps its record and digest: the strict policy, a package policy with
    /// and without a file, and a verifier policy file.
    #[test]
    fn policy_digests_of_01_are_unchanged() {
        assert_eq!(
            Policy::strict().to_canonical_json(),
            r#"{"capabilities":["io"],"empty_ledger":false,"families":[],"kernels":null,"minimum_stage":"S0","negative_examples":1,"policy":1,"positive_examples":1,"public_contracts_in_spec_files":true,"rebuild":true,"review_attestations":0,"reviewers":[],"sequential_only":false,"unproven_assumptions_requested":false,"verified_codegen":false,"verified_dependencies":false}"#
        );
        let m = parse_manifest(
            "[package]\nname = \"a\"\nversion = \"0.1.0\"\nedition = \"2027\"\n[toolchain]\nmakoto = \"0.1.0\"\n",
            FileId(0),
        )
        .unwrap();
        let file = parse_policy_for("[specification]\npositive_examples = 2\n", FileId(0), PolicyRole::Package, Language::V0_1).unwrap();
        assert_eq!(
            Policy::package(&m, Some(&file)).digest().to_string(),
            "sha256:982b52e7dc0b377bf8f8d81aa329eefe3cd2cccea16769751ca83c36f2d851fc"
        );
    }

    // -- `[updates]` (milestone 8, package D) --

    /// `[updates]` is read only by [`parse_update_policy`]. In a package's file it is checked
    /// and leaves the package policy, its canonical record and its digest exactly as they are.
    #[test]
    fn the_updates_table_is_not_package_policy() {
        let m = parse_manifest(
            "[package]\nname = \"a\"\nversion = \"0.1.0\"\nedition = \"2027\"\n[toolchain]\nmakoto = \"0.1.0\"\n",
            FileId(0),
        )
        .unwrap();
        let base = "[specification]\npositive_examples = 2\n";
        let without = Policy::package(&m, Some(&parse(base, PolicyRole::Package).unwrap()));
        // The digest of a package policy whose file has no `[updates]` table. Adding the
        // table changed neither `Policy` nor its canonical encoding, so this is the digest
        // the same file had before the table existed.
        assert_eq!(
            without.digest().to_string(),
            "sha256:982b52e7dc0b377bf8f8d81aa329eefe3cd2cccea16769751ca83c36f2d851fc"
        );
        for updates in ["[updates]\nrequire_certified = true\n", "[updates]\nrequire_certified = false\n", "[updates]\n"] {
            let text = format!("{base}{updates}");
            let with = Policy::package(&m, Some(&parse(&text, PolicyRole::Package).unwrap()));
            assert_eq!(with, without);
            assert_eq!(with.to_canonical_json(), without.to_canonical_json());
            assert!(!with.to_canonical_json().contains("updates"));
            assert_eq!(with.digest(), without.digest());
        }
        let updates = |text: &str| parse_update_policy(text, FileId(0)).map_err(|d| d.iter().map(|d| d.code.clone()).collect::<Vec<_>>());
        assert_eq!(updates(""), Ok(UpdatePolicy { require_certified: false, declared: None }));
        assert_eq!(updates(base), Ok(UpdatePolicy::default()));
        assert_eq!(updates("[updates]\n"), Ok(UpdatePolicy::default()));
        // `declared` is the span of the key, `require_certified` at bytes 10..27.
        let key = Some(Span::new(FileId(0), 10, 27));
        assert_eq!(updates("[updates]\nrequire_certified = true\n"), Ok(UpdatePolicy { require_certified: true, declared: key }));
        assert_eq!(updates("[updates]\nrequire_certified = false\n"), Ok(UpdatePolicy { require_certified: false, declared: key }));
        let text = format!("{base}[updates]\nrequire_certified = true\n");
        let at = parse_update_policy(&text, FileId(0)).unwrap().declared.unwrap();
        assert_eq!(&text[at.lo as usize..at.hi as usize], "require_certified");
        // The table is checked strictly wherever the file is read.
        for (text, code) in [
            ("[updates]\nrequire_certified = \"yes\"\n", codes::WRONG_TYPE),
            ("[updates]\nrequire = true\n", codes::UNKNOWN_KEY),
            ("updates = true\n", codes::WRONG_TYPE),
        ] {
            assert_eq!(parse(text, PolicyRole::Package).unwrap_err(), vec![code], "{text}");
            assert_eq!(updates(text).unwrap_err(), vec![code], "{text}");
        }
        // The update policy accepts only files that are valid package policies.
        assert_eq!(
            updates("[updates]\nrequire_certified = true\n[specification]\nreviewers = []\n").unwrap_err(),
            vec![codes::REVIEWERS_IN_PACKAGE_POLICY]
        );
    }

    /// A verifier policy cannot require certified updates: the table is refused there, with
    /// either value.
    #[test]
    fn a_verifier_policy_with_updates_is_refused() {
        for text in ["[updates]\nrequire_certified = true\n", "[updates]\nrequire_certified = false\n", "[updates]\n"] {
            assert_eq!(parse(text, PolicyRole::Verifier).unwrap_err(), vec![codes::UPDATES_IN_VERIFIER_POLICY], "{text}");
        }
        assert_eq!(
            parse(&format!("{STRICT_TEXT}[updates]\nrequire_certified = true\n"), PolicyRole::Verifier).unwrap_err(),
            vec![codes::UPDATES_IN_VERIFIER_POLICY]
        );
        assert_eq!(parse(STRICT_TEXT, PolicyRole::Verifier).unwrap(), Policy::strict());
    }
    // -- end `[updates]` --
}
