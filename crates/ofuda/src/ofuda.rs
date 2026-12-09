//! The Ofuda certificate (`kotowari/05-toolchain.md` §6): model, canonical writer, strict
//! reader and digest.
//!
//! The encoding is Makoto canonical JSON (§6.1) with exactly the fields of §6.2; a reader
//! rejects non-canonical bytes, unknown and missing fields, wrong types, values outside the
//! vocabulary and lists out of their canonical order. The writer checks the same rules
//! ([`Ofuda::validate`]) before it writes, so every certificate it writes reads back equal.
//!
//! Canonical list orders (the schema's own, beyond canonical JSON):
//!
//! | List | Order |
//! | --- | --- |
//! | `sources.files` | ascending by `path` (UTF-8 bytes), unique |
//! | `interfaces` | ascending by `module`, unique |
//! | `examples` | ascending by `function`, unique |
//! | `capabilities.*`, `obligations[].axioms`, `obligations[].depends_on` | ascending, unique (sets) |
//! | `environment` | the order of ch. 00 §4.2 (`E-HW E-OS E-STACK E-IO E-CC E-INPUT E-WORKSPACE`), unique |
//! | `obligations`, `assumptions`, `entry_points`, `examples[].positive/negative`, `…goals` | as produced (enumeration order), unique |
//!
//! The reader checks each record on its own (syntax, vocabulary, a class that matches its id,
//! evidence present exactly when the status is not `open`, no negative example under an
//! exemption) but not relations between parts of the certificate — that the tree digest
//! covers the files, the summary counts the obligations, or the examples' goals are listed.
//! Those are normative fields like any other and are compared against the regenerated
//! certificate ([`crate::compare()`]); the bootstrap floor also checks the summary.

use crate::inventory::SourceRecord;
use crate::names::{self, ObligationClass, ObligationId};
use crate::{canon, codes, decode, Capability, Stage};
use makoto_base::{digest, from_canonical, Diagnostic, Digest, DigestKind, Span};
use serde_json::{json, Value};
use std::collections::BTreeSet;

/// The original certificate format for an editable source tree.
pub const FORMAT_VERSION: i64 = 1;
/// A pinned release binds the source lock included in its portable bundle.
pub const PINNED_FORMAT_VERSION: i64 = 2;
/// An editable root binds its locked registry selection and is verified in place.
pub const EDITABLE_REGISTRY_FORMAT_VERSION: i64 = 3;

/// The certificate's source mode, written as its format version (ch. 05 §6.2): where a
/// verifier takes the linked sources from. The digest of a bound lock never decides the mode.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SourceMode {
    /// Version 1: an editable tree with no source selection, verified in place.
    Editable,
    /// Version 2: a pinned root. The lock with this digest and its objects ship in the
    /// portable `<name>.sources` sidecar.
    Pinned(Digest),
    /// Version 3: an editable root whose registry packages the format 3 lock with this
    /// digest selects. It is verified in place, in a checkout with that lock and its objects.
    EditableRegistry(Digest),
}

impl SourceMode {
    /// The `ofuda` format version.
    pub fn version(self) -> i64 {
        match self {
            SourceMode::Editable => FORMAT_VERSION,
            SourceMode::Pinned(_) => PINNED_FORMAT_VERSION,
            SourceMode::EditableRegistry(_) => EDITABLE_REGISTRY_FORMAT_VERSION,
        }
    }

    /// The bound source lock digest, `sources.lock`.
    pub fn lock(self) -> Option<Digest> {
        match self {
            SourceMode::Editable => None,
            SourceMode::Pinned(lock) | SourceMode::EditableRegistry(lock) => Some(lock),
        }
    }
}

/// One certificate (ch. 05 §6.2). Every field is normative and regenerable, except the
/// evidence digests, which identify the evidence that was selected.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ofuda {
    /// Language edition, `"2027"`.
    pub edition: String,
    /// Assurance stage of the implementation that produced it.
    pub stage: Stage,
    pub package: PackageInfo,
    /// Qualified entry points, `["main::main"]` for a 0.1 binary.
    pub entry_points: Vec<String>,
    pub toolchain: Toolchain,
    pub sources: Sources,
    /// One per module that has a spec file, ascending by module.
    pub interfaces: Vec<InterfaceRecord>,
    /// Core digest (kind `core`).
    pub core: Digest,
    /// Trusted definitions digest (kind `definitions`).
    pub definitions: Digest,
    /// Replay base digest (kind `base`, appendix A1 §9): what the evidence is bound to.
    pub base: Digest,
    pub capabilities: CapabilitySets,
    /// The complete, ordered obligation list.
    pub obligations: Vec<ObligationRecord>,
    pub summary: Summary,
    /// The assumption ledger; empty in a release.
    pub assumptions: Vec<Assumption>,
    /// One record per public exec function, ascending by function.
    pub examples: Vec<ExampleRecord>,
    /// Environment assumptions relied on (ch. 00 §4.2).
    pub environment: BTreeSet<EnvAssumption>,
    pub codegen: Codegen,
    pub artifact: ArtifactRecord,
    pub package_policy: PolicyRecord,
}

/// `package`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PackageInfo {
    pub name: String,
    pub version: String,
    pub kind: PackageKind,
}

/// `package.kind` selects the release artifact and the required rebuild.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PackageKind {
    Bin,
    Lib,
}

impl PackageKind {
    pub fn as_str(self) -> &'static str {
        match self {
            PackageKind::Bin => "bin",
            PackageKind::Lib => "lib",
        }
    }
}

/// The toolchain identity, as recorded in an Ofuda and in `Kamotsu.lock`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Toolchain {
    /// Toolchain version, `MAJOR.MINOR.PATCH`.
    pub makoto: String,
    /// Digest of the toolchain build (kind `tool`).
    pub build: Digest,
    pub kernel: Kernel,
    /// Logic prelude digest (kind `prelude`).
    pub prelude: Digest,
    /// Proof library digest (kind `proof-library`).
    pub proof_library: Digest,
    /// Portfolio identity, e.g. `ukehi_auto/1`.
    pub portfolio: String,
    /// Ukehi rule version.
    pub ukehi_rules: u32,
    /// Saniwa replay profile, e.g. `saniwa/0.1`.
    pub saniwa_profile: String,
}

/// `toolchain.kernel`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Kernel {
    /// e.g. `lean4`.
    pub name: String,
    /// e.g. `4.30.0`.
    pub version: String,
    /// The pinned kernel build digest.
    pub build: Digest,
}

/// `sources`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Sources {
    /// The format version and, in versions 2 and 3, the digest of the canonical source
    /// lock the build loaded (`sources.lock`).
    pub mode: SourceMode,
    /// Digest (kind `source-tree`) over the sorted `(path, role, digest)` records
    /// ([`crate::tree_digest`]).
    pub tree: Digest,
    pub files: Vec<SourceRecord>,
}

/// `interfaces[]`: a module's sealed-interface digest (ch. 02 §10.1).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct InterfaceRecord {
    pub module: String,
    pub digest: Digest,
}

/// `capabilities`: the manifest grant, the effects occurring in any function, and the
/// effects reachable from the entry point.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CapabilitySets {
    pub granted: BTreeSet<Capability>,
    pub used: BTreeSet<Capability>,
    pub reachable: BTreeSet<Capability>,
}

/// `obligations[]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ObligationRecord {
    pub id: ObligationId,
    /// Must equal the class component of `id`.
    pub class: ObligationClass,
    /// Source location `path:line:col` (one-based line, Unicode-scalar column).
    pub span: String,
    /// Goal digest (kind `goal`).
    pub goal: Digest,
    pub status: Status,
    /// The selected evidence (kind `evidence`): present exactly when `status` is not `open`.
    pub evidence: Option<Digest>,
    /// Axioms the accepted evidence depends on, as audited by Saniwa.
    pub axioms: BTreeSet<String>,
    /// Ledger entry ids the obligation is conditional on.
    pub depends_on: BTreeSet<String>,
}

/// An obligation status (ch. 04 §1.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Status {
    Proved,
    Assumed,
    Open,
}

impl Status {
    pub fn as_str(self) -> &'static str {
        match self {
            Status::Proved => "proved",
            Status::Assumed => "assumed",
            Status::Open => "open",
        }
    }

    pub fn parse(s: &str) -> Option<Status> {
        [Status::Proved, Status::Assumed, Status::Open].into_iter().find(|x| x.as_str() == s)
    }
}

/// `summary`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Summary {
    pub total: u64,
    pub proved: u64,
    pub assumed: u64,
    pub open: u64,
}

impl Summary {
    /// The summary of an obligation list.
    pub fn of(obligations: &[ObligationRecord]) -> Summary {
        let mut s = Summary { total: obligations.len() as u64, ..Summary::default() };
        for o in obligations {
            match o.status {
                Status::Proved => s.proved += 1,
                Status::Assumed => s.assumed += 1,
                Status::Open => s.open += 1,
            }
        }
        s
    }
}

/// `assumptions[]`: one assumption-ledger entry (ch. 00 §4.1).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Assumption {
    pub kind: AssumptionKind,
    /// The entry's identity (opaque here; no whitespace).
    pub id: String,
    /// `path:line:col`.
    pub span: String,
    /// The exact statement.
    pub statement: String,
}

/// Ledger kinds that exist in 0.1 (`trusted`, `extern` are future, `native` is never
/// accepted).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AssumptionKind {
    Axiom,
    Assume,
}

impl AssumptionKind {
    pub fn as_str(self) -> &'static str {
        match self {
            AssumptionKind::Axiom => "axiom",
            AssumptionKind::Assume => "assume",
        }
    }

    pub fn parse(s: &str) -> Option<AssumptionKind> {
        [AssumptionKind::Axiom, AssumptionKind::Assume].into_iter().find(|k| k.as_str() == s)
    }
}

/// `examples[]`: the example record of one public exec function (ch. 02 §10.2).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExampleRecord {
    /// `module::name`.
    pub function: String,
    pub positive: Vec<ExampleUse>,
    pub negative: Vec<ExampleUse>,
    /// `Some` for a function exempt from the negative minimum; it then has no negative
    /// examples.
    pub exempt: Option<Exemption>,
}

/// One example of a function and its goals.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExampleUse {
    /// `module::@example<k>`.
    pub example: String,
    /// The example's obligations, all of class `example`, in order.
    pub goals: Vec<ObligationId>,
}

/// Why a function is exempt from the negative-example minimum.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Exemption {
    /// The outcome carrier is statically a singleton (ch. 02 §10.2; also an `io` function
    /// returning `()`): a safety-and-totality-only interface.
    SingletonOutcome,
}

impl Exemption {
    pub fn as_str(self) -> &'static str {
        match self {
            Exemption::SingletonOutcome => "singleton outcome",
        }
    }

    pub fn parse(s: &str) -> Option<Exemption> {
        (s == "singleton outcome").then_some(Exemption::SingletonOutcome)
    }
}

/// An environment assumption (ch. 00 §4.2). The derived order is the table order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum EnvAssumption {
    Hw,
    Os,
    Stack,
    Io,
    Cc,
    Input,
    Workspace,
}

impl EnvAssumption {
    /// The environment assumptions common to binary artifacts, including compilation.
    pub const BINARY_DEFAULTS: [EnvAssumption; 5] =
        [EnvAssumption::Hw, EnvAssumption::Os, EnvAssumption::Stack, EnvAssumption::Io, EnvAssumption::Cc];
    pub const ALL: [EnvAssumption; 7] = [
        Self::Hw, Self::Os, Self::Stack, Self::Io, Self::Cc, Self::Input, Self::Workspace,
    ];

    pub fn as_str(self) -> &'static str {
        match self {
            EnvAssumption::Hw => "E-HW",
            EnvAssumption::Os => "E-OS",
            EnvAssumption::Stack => "E-STACK",
            EnvAssumption::Io => "E-IO",
            EnvAssumption::Cc => "E-CC",
            EnvAssumption::Input => "E-INPUT",
            EnvAssumption::Workspace => "E-WORKSPACE",
        }
    }

    pub fn parse(s: &str) -> Option<EnvAssumption> {
        Self::ALL.into_iter().find(|e| e.as_str() == s)
    }
}

/// `codegen`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Codegen {
    /// Only a binary has C compiler and linker inputs. A library publishes canonical Core.
    pub native: Option<NativeCodegen>,
    /// The release artifact was reproduced.
    pub reproducible: bool,
}

/// Native rebuild inputs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NativeCodegen {
    /// e.g. `arm64-apple-macos`.
    pub target: String,
    /// Generated C digest (kind `generated-c`).
    pub generated_c: Digest,
    pub recipe: RecipeRecord,
    pub tools: Tools,
}

impl Codegen {
    pub fn evidence_kind(&self) -> &'static str {
        if self.native.is_some() { "trusted-native-rebuild" } else { "canonical-core-rebuild" }
    }
}

/// `codegen.recipe`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecipeRecord {
    /// e.g. `cc-macos-arm64/1`.
    pub id: String,
    /// Recipe digest (kind `recipe`).
    pub digest: Digest,
}

/// `codegen.tools`: the tools the recipe binds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Tools {
    pub cc: ToolRecord,
    pub linker: ToolRecord,
    pub sdk: ToolRecord,
}

/// One tool identity.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ToolRecord {
    /// e.g. `Apple clang 21.0.0`.
    pub version: String,
    /// Digest (kind `tool`).
    pub digest: Digest,
}

/// `artifact`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ArtifactRecord {
    pub name: String,
    pub size: u64,
    /// Artifact digest (kind `artifact`).
    pub digest: Digest,
}

/// `package_policy`: the package policy's digest and its verdict at build time.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PolicyRecord {
    pub digest: Digest,
    pub verdict: PolicyOutcome,
}

/// `package_policy.verdict`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PolicyOutcome {
    Pass,
    Fail,
}

impl PolicyOutcome {
    pub fn as_str(self) -> &'static str {
        match self {
            PolicyOutcome::Pass => "pass",
            PolicyOutcome::Fail => "fail",
        }
    }
}

/// A diagnostic about an Ofuda field at `path` (JSON-path style, e.g. `obligations[3].span`).
pub(crate) fn err(code: &str, path: &str, msg: impl std::fmt::Display) -> Diagnostic {
    Diagnostic::error(code, Span::DUMMY, format!("Ofuda `{path}`: {msg}"))
}

impl Toolchain {
    /// The complete identity in the canonical toolchain record.
    pub fn to_json(&self) -> Value {
        json!({
            "makoto": self.makoto,
            "build": self.build.to_string(),
            "kernel": {
                "name": self.kernel.name,
                "version": self.kernel.version,
                "build": self.kernel.build.to_string(),
            },
            "prelude": self.prelude.to_string(),
            "proof_library": self.proof_library.to_string(),
            "portfolio": self.portfolio,
            "ukehi_rules": self.ukehi_rules,
            "saniwa_profile": self.saniwa_profile,
        })
    }

    /// Check the syntax of the identity fields; `path` prefixes error paths.
    pub(crate) fn validate(&self, path: &str) -> Result<(), Diagnostic> {
        let bad = |field: &str, why: &str| err(codes::OFUDA_INVALID_VALUE, &format!("{path}.{field}"), why);
        if !names::is_version(&self.makoto) {
            return Err(bad("makoto", "a toolchain version is `MAJOR.MINOR.PATCH`"));
        }
        for (field, value) in [
            ("kernel.name", &self.kernel.name),
            ("kernel.version", &self.kernel.version),
            ("portfolio", &self.portfolio),
            ("saniwa_profile", &self.saniwa_profile),
        ] {
            if !names::is_token(value) {
                return Err(bad(field, "an identity token is ASCII letters, digits and `._/+-`"));
            }
        }
        Ok(())
    }
}

impl Ofuda {
    /// The JSON value of this certificate (not validated).
    pub fn to_json(&self) -> Value {
        let caps = |s: &BTreeSet<Capability>| s.iter().map(|c| c.as_str()).collect::<Vec<_>>();
        let tool = |t: &ToolRecord| json!({ "version": t.version, "digest": t.digest.to_string() });
        let mut codegen = json!({
            "evidence_kind": self.codegen.evidence_kind(),
            "reproducible": self.codegen.reproducible,
        });
        if let Some(native) = &self.codegen.native {
            codegen["target"] = json!(native.target);
            codegen["generated_c"] = json!(native.generated_c.to_string());
            codegen["recipe"] = json!({ "id": native.recipe.id, "digest": native.recipe.digest.to_string() });
            codegen["tools"] = json!({
                "cc": tool(&native.tools.cc),
                "linker": tool(&native.tools.linker),
                "sdk": tool(&native.tools.sdk),
            });
        }
        let uses = |u: &[ExampleUse]| {
            u.iter()
                .map(|u| json!({ "example": u.example, "goals": u.goals.iter().map(|g| g.as_str()).collect::<Vec<_>>() }))
                .collect::<Vec<_>>()
        };
        let mut sources = json!({
            "tree": self.sources.tree.to_string(),
            "files": self.sources.files.iter().map(SourceRecord::to_json).collect::<Vec<_>>(),
        });
        if let Some(lock) = self.sources.mode.lock() {
            sources["lock"] = json!(lock);
        }
        json!({
            "ofuda": self.sources.mode.version(),
            "edition": self.edition,
            "stage": self.stage.as_str(),
            "package": { "name": self.package.name, "version": self.package.version, "kind": self.package.kind.as_str() },
            "entry_points": self.entry_points,
            "toolchain": self.toolchain.to_json(),
            "sources": sources,
            "interfaces": self.interfaces.iter()
                .map(|i| json!({ "module": i.module, "digest": i.digest.to_string() }))
                .collect::<Vec<_>>(),
            "core": self.core.to_string(),
            "definitions": self.definitions.to_string(),
            "base": self.base.to_string(),
            "capabilities": {
                "granted": caps(&self.capabilities.granted),
                "used": caps(&self.capabilities.used),
                "reachable": caps(&self.capabilities.reachable),
            },
            "obligations": self.obligations.iter().map(|o| json!({
                "id": o.id.as_str(),
                "class": o.class.as_str(),
                "span": o.span,
                "goal": o.goal.to_string(),
                "status": o.status.as_str(),
                "evidence": o.evidence.map(|d| d.to_string()),
                "axioms": o.axioms,
                "depends_on": o.depends_on,
            })).collect::<Vec<_>>(),
            "summary": {
                "total": self.summary.total,
                "proved": self.summary.proved,
                "assumed": self.summary.assumed,
                "open": self.summary.open,
            },
            "assumptions": self.assumptions.iter().map(|a| json!({
                "kind": a.kind.as_str(), "id": a.id, "span": a.span, "statement": a.statement,
            })).collect::<Vec<_>>(),
            "examples": self.examples.iter().map(|e| json!({
                "function": e.function,
                "positive": uses(&e.positive),
                "negative": uses(&e.negative),
                "exempt": e.exempt.map(|x| x.as_str()),
            })).collect::<Vec<_>>(),
            "environment": self.environment.iter().map(|e| e.as_str()).collect::<Vec<_>>(),
            "codegen": codegen,
            "artifact": { "name": self.artifact.name, "size": self.artifact.size, "digest": self.artifact.digest.to_string() },
            "package_policy": {
                "digest": self.package_policy.digest.to_string(),
                "verdict": self.package_policy.verdict.as_str(),
            },
        })
    }

    /// Check every rule the strict reader enforces that the Rust types do not already
    /// guarantee. The writer calls it; so does [`read_ofuda`] after decoding.
    pub fn validate(&self) -> Result<(), Diagnostic> {
        use codes::{OFUDA_INCONSISTENT as INCONSISTENT, OFUDA_INVALID_VALUE as INVALID, OFUDA_ORDER as ORDER};
        let max = i64::MAX as u64;

        if self.edition != crate::EDITION {
            return Err(err(INVALID, "edition", format!("unknown edition; the only edition is \"{}\"", crate::EDITION)));
        }
        if !names::is_package_name(&self.package.name) {
            return Err(err(INVALID, "package.name", "not a package name"));
        }
        if !names::is_version(&self.package.version) {
            return Err(err(INVALID, "package.version", "a version is `MAJOR.MINOR.PATCH`"));
        }
        let binary = self.package.kind == PackageKind::Bin;
        if binary != self.codegen.native.is_some() {
            return Err(err(INVALID, "codegen.evidence_kind", "the rebuild kind must match the package kind"));
        }
        if !binary && !self.entry_points.is_empty() {
            return Err(err(INVALID, "entry_points", "a source library has no executable entry point"));
        }
        if binary && self.entry_points.is_empty() {
            return Err(err(INVALID, "entry_points", "a binary package has an entry point"));
        }
        let mut seen = BTreeSet::new();
        for (i, e) in self.entry_points.iter().enumerate() {
            if !names::is_function_name(e) {
                return Err(err(INVALID, &format!("entry_points[{i}]"), "not a qualified function name"));
            }
            if !seen.insert(e) {
                return Err(err(ORDER, &format!("entry_points[{i}]"), format!("duplicate entry point `{e}`")));
            }
        }
        self.toolchain.validate("toolchain")?;

        for (i, f) in self.sources.files.iter().enumerate() {
            let p = format!("sources.files[{i}]");
            if let Err(why) = names::check_package_path(&f.path) {
                return Err(err(INVALID, &format!("{p}.path"), why));
            }
            if i > 0 && self.sources.files[i - 1].path >= f.path {
                return Err(err(ORDER, &p, "files must be sorted by path, without duplicates"));
            }
        }
        for (i, r) in self.interfaces.iter().enumerate() {
            if !names::is_identifier(&r.module) {
                return Err(err(INVALID, &format!("interfaces[{i}].module"), "not a module name"));
            }
            if i > 0 && self.interfaces[i - 1].module >= r.module {
                return Err(err(ORDER, &format!("interfaces[{i}]"), "interfaces must be sorted by module, without duplicates"));
            }
        }

        let mut ids = BTreeSet::new();
        for (i, o) in self.obligations.iter().enumerate() {
            let p = format!("obligations[{i}]");
            if !ids.insert(o.id.as_str()) {
                return Err(err(ORDER, &p, format!("duplicate obligation id `{}`", o.id)));
            }
            if o.class != o.id.class() {
                return Err(err(INCONSISTENT, &format!("{p}.class"), format!("class `{}` but the id `{}` names class `{}`", o.class, o.id, o.id.class())));
            }
            if !names::is_location(&o.span) {
                return Err(err(INVALID, &format!("{p}.span"), format!("\"{}\" is not `path:line:col`", o.span.escape_debug())));
            }
            match (o.status, o.evidence) {
                (Status::Open, Some(_)) => return Err(err(INCONSISTENT, &format!("{p}.evidence"), "an open obligation has no selected evidence")),
                (Status::Proved | Status::Assumed, None) => return Err(err(INCONSISTENT, &format!("{p}.evidence"), "a proved or assumed obligation names its evidence")),
                _ => {}
            }
            if o.status == Status::Open && !o.axioms.is_empty() {
                return Err(err(INCONSISTENT, &format!("{p}.axioms"), "an open obligation has no audited axioms"));
            }
            for a in o.axioms.iter().chain(&o.depends_on) {
                if !names::is_opaque_name(a) {
                    return Err(err(INVALID, &p, format!("\"{}\" is not a name", a.escape_debug())));
                }
            }
        }

        for (field, n) in [("total", self.summary.total), ("proved", self.summary.proved), ("assumed", self.summary.assumed), ("open", self.summary.open)] {
            if n > max {
                return Err(err(INVALID, &format!("summary.{field}"), "out of range"));
            }
        }

        let mut ledger = BTreeSet::new();
        for (i, a) in self.assumptions.iter().enumerate() {
            let p = format!("assumptions[{i}]");
            if !names::is_opaque_name(&a.id) {
                return Err(err(INVALID, &format!("{p}.id"), "a ledger id is a non-empty name without whitespace"));
            }
            if !ledger.insert(a.id.as_str()) {
                return Err(err(ORDER, &p, format!("duplicate ledger entry `{}`", a.id)));
            }
            if !names::is_location(&a.span) {
                return Err(err(INVALID, &format!("{p}.span"), "not `path:line:col`"));
            }
            if a.statement.is_empty() {
                return Err(err(INVALID, &format!("{p}.statement"), "empty statement"));
            }
        }

        for (i, e) in self.examples.iter().enumerate() {
            let p = format!("examples[{i}]");
            if !names::is_function_name(&e.function) {
                return Err(err(INVALID, &format!("{p}.function"), "not a qualified function name"));
            }
            if i > 0 && self.examples[i - 1].function >= e.function {
                return Err(err(ORDER, &p, "example records must be sorted by function, without duplicates"));
            }
            if e.exempt.is_some() && !e.negative.is_empty() {
                return Err(err(INCONSISTENT, &format!("{p}.negative"), "an exempt function cannot have negative examples"));
            }
            let mut names_seen = BTreeSet::new();
            for (list, uses) in [("positive", &e.positive), ("negative", &e.negative)] {
                for (j, u) in uses.iter().enumerate() {
                    let q = format!("{p}.{list}[{j}]");
                    if !names::is_example_name(&u.example) {
                        return Err(err(INVALID, &format!("{q}.example"), "not an example name `module::@example<k>`"));
                    }
                    if !names_seen.insert(u.example.as_str()) {
                        return Err(err(ORDER, &q, format!("example `{}` listed twice", u.example)));
                    }
                    if u.goals.is_empty() {
                        return Err(err(INVALID, &format!("{q}.goals"), "an example has goals"));
                    }
                    let mut goals = BTreeSet::new();
                    for (k, g) in u.goals.iter().enumerate() {
                        if g.class() != ObligationClass::Example {
                            return Err(err(INCONSISTENT, &format!("{q}.goals[{k}]"), format!("`{g}` is not of class `example`")));
                        }
                        if !goals.insert(g.as_str()) {
                            return Err(err(ORDER, &format!("{q}.goals[{k}]"), format!("duplicate goal `{g}`")));
                        }
                    }
                }
            }
        }

        if let Some(native) = &self.codegen.native {
            if !names::is_token(&native.target) {
                return Err(err(INVALID, "codegen.target", "not an identity token"));
            }
            if !names::is_token(&native.recipe.id) {
                return Err(err(INVALID, "codegen.recipe.id", "not an identity token"));
            }
            for (field, t) in [("cc", &native.tools.cc), ("linker", &native.tools.linker), ("sdk", &native.tools.sdk)] {
                if !names::is_line_text(&t.version) {
                    return Err(err(INVALID, &format!("codegen.tools.{field}.version"), "a tool version is one line of text"));
                }
            }
        }
        if !names::is_package_name(&self.artifact.name) {
            return Err(err(INVALID, "artifact.name", "not an artifact name"));
        }
        if self.artifact.size > max {
            return Err(err(INVALID, "artifact.size", "out of range"));
        }
        Ok(())
    }

    /// The canonical bytes, after [`Ofuda::validate`]. The `.ofuda` file is exactly these
    /// bytes (no trailing newline).
    pub fn to_canonical_bytes(&self) -> Result<Vec<u8>, Diagnostic> {
        self.validate()?;
        Ok(canon(&self.to_json()).into_bytes())
    }

    /// The Ofuda digest: kind `ofuda` over the canonical bytes.
    pub fn digest(&self) -> Result<Digest, Diagnostic> {
        Ok(digest(DigestKind::Ofuda, &self.to_canonical_bytes()?))
    }
}

/// Decode an Ofuda strictly (ch. 05 §6.3 step 1): UTF-8, canonical JSON, exactly the schema's
/// fields with the right types and vocabulary, lists in canonical order, each record
/// consistent. The Ofuda digest of accepted bytes is `digest(DigestKind::Ofuda, bytes)`.
pub fn read_ofuda(bytes: &[u8]) -> Result<Ofuda, Diagnostic> {
    let text = std::str::from_utf8(bytes)
        .map_err(|e| Diagnostic::error(codes::OFUDA_NOT_UTF8, Span::DUMMY, format!("the Ofuda is not UTF-8: {e}")))?;
    let value = from_canonical(text).map_err(|e| {
        Diagnostic::error(codes::OFUDA_NOT_CANONICAL, Span::DUMMY, format!("the Ofuda is not Makoto canonical JSON: {e}"))
    })?;
    let ofuda = decode::ofuda(&value)?;
    ofuda.validate()?;
    Ok(ofuda)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testutil::sample_ofuda;

    fn bytes() -> Vec<u8> {
        sample_ofuda().to_canonical_bytes().unwrap()
    }

    fn reject(text: &str) -> String {
        read_ofuda(text.as_bytes()).unwrap_err().code
    }

    /// Re-encode after an edit of the JSON value, so that the result is canonical and only
    /// the schema can reject it.
    fn edited(f: impl FnOnce(&mut Value)) -> String {
        let mut v: Value = serde_json::from_slice(&bytes()).unwrap();
        f(&mut v);
        makoto_base::to_canonical(&v).unwrap()
    }

    #[test]
    fn library_encoding_has_only_core_rebuild_fields_and_no_entry_point() {
        let mut o = sample_ofuda();
        o.package.kind = PackageKind::Lib;
        o.codegen.native = None;
        assert!(o.to_canonical_bytes().is_err());
        o.entry_points.clear();
        let bytes = o.to_canonical_bytes().unwrap();
        assert_eq!(read_ofuda(&bytes).unwrap(), o);
        let mut json = o.to_json();
        assert_eq!(json["codegen"], json!({"evidence_kind": "canonical-core-rebuild", "reproducible": true}));
        json["codegen"]["target"] = json!("arm64-apple-macos");
        assert!(read_ofuda(makoto_base::to_canonical(&json).unwrap().as_bytes()).is_err());
        o.package.kind = PackageKind::Bin;
        o.entry_points.push("main::main".into());
        assert!(o.to_canonical_bytes().is_err());
    }

    #[test]
    fn canonical_round_trip_and_digest() {
        let o = sample_ofuda();
        let b = o.to_canonical_bytes().unwrap();
        let back = read_ofuda(&b).unwrap();
        assert_eq!(back, o);
        assert_eq!(back.to_canonical_bytes().unwrap(), b);
        assert_eq!(o.digest().unwrap(), digest(DigestKind::Ofuda, &b));
        assert!(!b.ends_with(b"\n"));
        // Field order on the wire is canonical key order, whatever the struct order is.
        let text = String::from_utf8(b).unwrap();
        assert!(text.starts_with("{\"artifact\":"), "{}", &text[..40]);
        // A changed field changes the digest.
        let mut o2 = o.clone();
        o2.artifact.size += 1;
        assert_ne!(o2.digest().unwrap(), o.digest().unwrap());
    }

    /// The canonical bytes of the sample certificate in versions 1 and 2, as written before
    /// version 3 existed: their length and Ofuda digest.
    const VERSION_1_BYTES: (usize, &str) = (4802, "sha256:b91d907d949d12c73c648f7242f9da81dbe82ac0d2bb97a88bceb99d625508c3");
    const VERSION_2_BYTES: (usize, &str) = (4883, "sha256:a4ced00188cd6115b5af6a63fe39b76398e5b77239230aa570376d5920964d90");

    #[test]
    fn versions_one_and_two_keep_their_bytes_and_digests() {
        let mut certificate = sample_ofuda();
        for (mode, (len, expected)) in [
            (SourceMode::Editable, VERSION_1_BYTES),
            (SourceMode::Pinned(crate::testutil::d(241)), VERSION_2_BYTES),
        ] {
            certificate.sources.mode = mode;
            let bytes = certificate.to_canonical_bytes().unwrap();
            assert_eq!((bytes.len(), certificate.digest().unwrap().to_string().as_str()), (len, expected), "version {}", mode.version());
            let back = read_ofuda(&bytes).unwrap();
            assert_eq!(back, certificate);
            assert_eq!(back.to_canonical_bytes().unwrap(), bytes);
        }
    }

    #[test]
    fn version_three_binds_the_lock_and_differs_from_version_two_with_the_same_digest() {
        let lock = crate::testutil::d(241);
        let mut pinned = sample_ofuda();
        pinned.sources.mode = SourceMode::Pinned(lock);
        let mut editable = sample_ofuda();
        editable.sources.mode = SourceMode::EditableRegistry(lock);

        let bytes = editable.to_canonical_bytes().unwrap();
        let mut expected = pinned.to_json();
        expected["ofuda"] = json!(3);
        assert_eq!(bytes, makoto_base::to_canonical(&expected).unwrap().as_bytes());
        let back = read_ofuda(&bytes).unwrap();
        assert_eq!(back, editable);
        assert_eq!(back.sources.mode, SourceMode::EditableRegistry(lock));
        assert_eq!(back.to_canonical_bytes().unwrap(), bytes);

        assert_eq!(pinned.sources.mode.lock(), editable.sources.mode.lock());
        assert_ne!(pinned, editable);
        assert_ne!(pinned.to_canonical_bytes().unwrap(), bytes);
        assert_ne!(pinned.digest().unwrap(), editable.digest().unwrap());
        for (regenerated, presented, r, p) in [(&pinned, &editable, "2", "3"), (&editable, &pinned, "3", "2")] {
            let mismatches = crate::compare(regenerated, presented);
            assert_eq!(mismatches.len(), 1, "{mismatches:?}");
            assert_eq!(mismatches[0].part, crate::Part::Source);
            assert_eq!(mismatches[0].code, codes::FIELD_DIFFERS);
            assert_eq!(mismatches[0].field, "ofuda");
            assert_eq!((mismatches[0].regenerated.as_deref(), mismatches[0].presented.as_deref()), (Some(r), Some(p)));
        }
    }

    #[test]
    fn decoding_requires_the_lock_exactly_in_versions_two_and_three() {
        let lock = json!(crate::testutil::d(241));
        assert_eq!(reject(&edited(|v| v["sources"]["lock"] = lock.clone())), codes::OFUDA_UNKNOWN_FIELD);
        for version in [2, 3] {
            assert_eq!(reject(&edited(|v| v["ofuda"] = json!(version))), codes::OFUDA_MISSING_FIELD, "version {version}");
            let decoded = read_ofuda(edited(|v| {
                v["ofuda"] = json!(version);
                v["sources"]["lock"] = lock.clone();
            }).as_bytes()).unwrap();
            assert_eq!(decoded.sources.mode.version(), version);
            assert_eq!(decoded.sources.mode.lock(), Some(crate::testutil::d(241)));
        }
        for version in [0, 4, -1] {
            assert_eq!(reject(&edited(|v| {
                v["ofuda"] = json!(version);
                v["sources"]["lock"] = lock.clone();
            })), codes::OFUDA_VERSION, "version {version}");
        }
    }

    #[test]
    fn source_lock_is_refused_in_version_one_required_in_version_two_and_compared_before_replay() {
        let mut certificate = sample_ofuda();
        let legacy = certificate.to_json();
        assert_eq!(legacy["ofuda"], 1);
        assert_eq!(legacy["sources"].as_object().unwrap().len(), 2);
        assert!(legacy["sources"].get("tree").is_some());
        assert!(legacy["sources"].get("files").is_some());
        let lock = crate::testutil::d(241);
        assert_eq!(reject(&edited(|v| v["sources"]["lock"] = json!(lock))), codes::OFUDA_UNKNOWN_FIELD);
        assert_eq!(reject(&edited(|v| v["ofuda"] = json!(2))), codes::OFUDA_MISSING_FIELD);

        certificate.sources.mode = SourceMode::Pinned(lock);
        let bytes = certificate.to_canonical_bytes().unwrap();
        let mut expected = legacy;
        expected["ofuda"] = json!(2);
        expected["sources"]["lock"] = json!(lock);
        assert_eq!(bytes, makoto_base::to_canonical(&expected).unwrap().as_bytes());
        let mut presented = read_ofuda(&bytes).unwrap();
        assert_eq!(presented, certificate);
        presented.sources.mode = SourceMode::Pinned(crate::testutil::d(242));
        let mismatches = crate::compare(&certificate, &presented);
        assert_eq!(mismatches.len(), 1);
        assert_eq!(mismatches[0].part, crate::Part::Source);
        assert_eq!(mismatches[0].field, "sources.lock");
        assert_eq!(mismatches[0].code, codes::FIELD_DIFFERS);
    }

    #[test]
    fn optional_environment_conditions_have_a_canonical_order() {
        let mut ofuda = sample_ofuda();
        ofuda.environment.extend([EnvAssumption::Workspace, EnvAssumption::Input]);
        let bytes = ofuda.to_canonical_bytes().unwrap();
        assert_eq!(read_ofuda(&bytes).unwrap(), ofuda);
        assert_eq!(reject(&edited(|v| {
            v["environment"].as_array_mut().unwrap().extend([json!("E-WORKSPACE"), json!("E-INPUT")]);
        })), codes::OFUDA_ORDER);
    }

    #[test]
    fn rejects_non_canonical_bytes() {
        let text = String::from_utf8(bytes()).unwrap();
        // Reordered keys: the top-level object with its keys in descending order.
        let v: Value = serde_json::from_str(&text).unwrap();
        let Value::Object(m) = &v else { panic!() };
        let mut keys: Vec<&String> = m.keys().collect();
        keys.sort();
        keys.reverse();
        let mut swapped = String::from("{");
        for (i, k) in keys.iter().enumerate() {
            if i > 0 {
                swapped.push(',');
            }
            swapped.push_str(&format!("{}:{}", makoto_base::to_canonical(&Value::String((*k).clone())).unwrap(), makoto_base::to_canonical(&m[k.as_str()]).unwrap()));
        }
        swapped.push('}');
        assert_eq!(reject(&swapped), codes::OFUDA_NOT_CANONICAL);
        // Extra whitespace, anywhere.
        assert_eq!(reject(&format!("{text}\n")), codes::OFUDA_NOT_CANONICAL);
        assert_eq!(reject(&format!(" {text}")), codes::OFUDA_NOT_CANONICAL);
        assert_eq!(reject(&text.replacen(":", ": ", 1)), codes::OFUDA_NOT_CANONICAL);
        assert_eq!(reject(&text.replacen(",", " ,", 1)), codes::OFUDA_NOT_CANONICAL);
        // Pretty-printed.
        assert_eq!(reject(&serde_json::to_string_pretty(&v).unwrap()), codes::OFUDA_NOT_CANONICAL);
        // Alternate escape of a plain character.
        assert_eq!(reject(&text.replacen("\"bin\"", "\"\\u0062in\"", 1)), codes::OFUDA_NOT_CANONICAL);
        // Duplicate key.
        assert_eq!(reject(&text.replacen("{\"artifact\":", "{\"artifact\":{},\"artifact\":", 1)), codes::OFUDA_NOT_CANONICAL);
        // Negative zero, float.
        assert_eq!(reject(&text.replacen("\"ofuda\":1", "\"ofuda\":-0", 1)), codes::OFUDA_NOT_CANONICAL);
        assert_eq!(reject(&text.replacen("\"ofuda\":1", "\"ofuda\":1.0", 1)), codes::OFUDA_NOT_CANONICAL);
        // Byte-order mark, invalid UTF-8.
        assert_eq!(reject(&format!("\u{feff}{text}")), codes::OFUDA_NOT_CANONICAL);
        let mut bad = bytes();
        bad.push(0xff);
        assert_eq!(read_ofuda(&bad).unwrap_err().code, codes::OFUDA_NOT_UTF8);
        // Truncated.
        assert_eq!(reject(&text[..text.len() - 1]), codes::OFUDA_NOT_CANONICAL);
    }

    #[test]
    fn rejects_unknown_missing_and_mistyped_fields() {
        assert_eq!(reject(&edited(|v| { v["comment"] = json!("hi"); })), codes::OFUDA_UNKNOWN_FIELD);
        assert_eq!(reject(&edited(|v| { v["toolchain"]["kernel"]["flavour"] = json!("x"); })), codes::OFUDA_UNKNOWN_FIELD);
        assert_eq!(reject(&edited(|v| { v["obligations"][0]["note"] = json!(null); })), codes::OFUDA_UNKNOWN_FIELD);
        assert_eq!(reject(&edited(|v| { v.as_object_mut().unwrap().remove("environment"); })), codes::OFUDA_MISSING_FIELD);
        assert_eq!(reject(&edited(|v| { v.as_object_mut().unwrap().remove("base"); })), codes::OFUDA_MISSING_FIELD);
        assert_eq!(reject(&edited(|v| { v["codegen"]["tools"].as_object_mut().unwrap().remove("sdk"); })), codes::OFUDA_MISSING_FIELD);
        assert_eq!(reject(&edited(|v| { v["obligations"][1].as_object_mut().unwrap().remove("evidence"); })), codes::OFUDA_MISSING_FIELD);
        assert_eq!(reject(&edited(|v| { v["artifact"]["size"] = json!("33608"); })), codes::OFUDA_WRONG_TYPE);
        assert_eq!(reject(&edited(|v| { v["codegen"]["reproducible"] = json!(1); })), codes::OFUDA_WRONG_TYPE);
        assert_eq!(reject(&edited(|v| { v["entry_points"] = json!("main::main"); })), codes::OFUDA_WRONG_TYPE);
        assert_eq!(reject(&edited(|v| { v["summary"] = json!([]); })), codes::OFUDA_WRONG_TYPE);
        assert_eq!(reject(&edited(|v| { v["artifact"]["size"] = json!(-1); })), codes::OFUDA_INVALID_VALUE);
        assert_eq!(reject(&edited(|v| { v["ofuda"] = json!(4); })), codes::OFUDA_VERSION);
    }

    #[test]
    fn rejects_bad_digests_and_vocabulary() {
        let good = sample_ofuda().core.to_string();
        for bad in [good.to_uppercase(), good.replace("sha256:", "sha512:"), good[..good.len() - 1].to_string(), format!("{good}0"), good.replace("sha256:", "")] {
            assert_eq!(reject(&edited(|v| { v["core"] = json!(bad); })), codes::OFUDA_BAD_DIGEST, "{bad}");
        }
        assert_eq!(reject(&edited(|v| { v["obligations"][0]["goal"] = json!("sha256:xyz"); })), codes::OFUDA_BAD_DIGEST);
        for (path, value) in [
            ("stage", json!("S5")),
            ("edition", json!("2026")),
            ("environment", json!(["E-HW", "E-NET"])),
            ("package", json!({"name": "ledger", "version": "0.1.0", "kind": "lib"})),
        ] {
            assert_eq!(reject(&edited(|v| { v[path] = value; })), codes::OFUDA_INVALID_VALUE, "{path}");
        }
        assert_eq!(reject(&edited(|v| { v["obligations"][0]["status"] = json!("refuted"); })), codes::OFUDA_INVALID_VALUE);
        assert_eq!(reject(&edited(|v| { v["obligations"][0]["class"] = json!("overflo"); })), codes::OFUDA_INVALID_VALUE);
        assert_eq!(reject(&edited(|v| { v["obligations"][0]["id"] = json!("main::main#overflow.1"); })), codes::OFUDA_INVALID_VALUE);
        assert_eq!(reject(&edited(|v| { v["obligations"][0]["span"] = json!("<generated>"); })), codes::OFUDA_INVALID_VALUE);
        assert_eq!(reject(&edited(|v| { v["capabilities"]["granted"] = json!(["net"]); })), codes::OFUDA_INVALID_VALUE);
        assert_eq!(reject(&edited(|v| { v["codegen"]["evidence_kind"] = json!("verified"); })), codes::OFUDA_INVALID_VALUE);
        assert_eq!(reject(&edited(|v| { v["examples"][1]["exempt"] = json!("because"); })), codes::OFUDA_INVALID_VALUE);
        assert_eq!(reject(&edited(|v| { v["assumptions"] = json!([{"kind": "trusted", "id": "x", "span": "src/main.mkt:1:1", "statement": "s"}]); })), codes::OFUDA_INVALID_VALUE);
        assert_eq!(reject(&edited(|v| { v["sources"]["files"][0]["path"] = json!("../Kamotsu.toml"); })), codes::OFUDA_INVALID_VALUE);
        assert_eq!(reject(&edited(|v| { v["sources"]["files"][0]["role"] = json!("readme"); })), codes::OFUDA_INVALID_VALUE);
    }

    #[test]
    fn rejects_order_and_inconsistency() {
        assert_eq!(reject(&edited(|v| { v["environment"] = json!(["E-OS", "E-HW", "E-STACK", "E-IO", "E-CC"]); })), codes::OFUDA_ORDER);
        assert_eq!(reject(&edited(|v| { v["environment"] = json!(["E-HW", "E-HW"]); })), codes::OFUDA_ORDER);
        assert_eq!(reject(&edited(|v| { v["obligations"][0]["axioms"] = json!(["propext", "Quot.sound"]); })), codes::OFUDA_ORDER);
        assert_eq!(reject(&edited(|v| { v["capabilities"]["used"] = json!(["io", "io"]); })), codes::OFUDA_ORDER);
        assert_eq!(reject(&edited(|v| { let f = v["sources"]["files"].as_array_mut().unwrap(); f.swap(0, 1); })), codes::OFUDA_ORDER);
        assert_eq!(reject(&edited(|v| { let o = v["obligations"][0].clone(); v["obligations"].as_array_mut().unwrap().push(o); })), codes::OFUDA_ORDER);
        assert_eq!(reject(&edited(|v| { let e = v["examples"].as_array_mut().unwrap(); e.swap(0, 1); })), codes::OFUDA_ORDER);
        assert_eq!(reject(&edited(|v| { v["obligations"][0]["class"] = json!("bounds"); })), codes::OFUDA_INCONSISTENT);
        assert_eq!(reject(&edited(|v| { v["obligations"][0]["evidence"] = json!(null); })), codes::OFUDA_INCONSISTENT);
        assert_eq!(reject(&edited(|v| { v["obligations"][0]["status"] = json!("open"); })), codes::OFUDA_INCONSISTENT);
        assert_eq!(reject(&edited(|v| { let n = v["examples"][0]["negative"].clone(); v["examples"][1]["negative"] = n; })), codes::OFUDA_INCONSISTENT);
        assert_eq!(reject(&edited(|v| { v["examples"][0]["positive"][0]["goals"] = json!(["main::main#s0.overflow.1"]); })), codes::OFUDA_INCONSISTENT);
    }

    #[test]
    fn schema_valid_edits_pass_the_reader() {
        // Edits the gate tests expect to be refused by comparison (verify step 4), not by the
        // decoder: they must decode.
        for f in [
            Box::new(|v: &mut Value| { v["stage"] = json!("S1"); }) as Box<dyn Fn(&mut Value)>,
            Box::new(|v: &mut Value| { v["entry_points"] = json!(["main::start"]); }),
            Box::new(|v: &mut Value| { v["codegen"]["tools"]["cc"]["version"] = json!("Apple clang 99.0.0"); }),
            Box::new(|v: &mut Value| { v["obligations"].as_array_mut().unwrap().remove(1); }),
        ] {
            assert!(read_ofuda(edited(f).as_bytes()).is_ok());
        }
    }

    #[test]
    fn writer_refuses_invalid_models() {
        let mut o = sample_ofuda();
        o.obligations[0].span = "<generated>".into();
        assert_eq!(o.to_canonical_bytes().unwrap_err().code, codes::OFUDA_INVALID_VALUE);
        let mut o = sample_ofuda();
        o.artifact.size = u64::MAX;
        assert_eq!(o.to_canonical_bytes().unwrap_err().code, codes::OFUDA_INVALID_VALUE);
        let mut o = sample_ofuda();
        o.examples.reverse();
        assert_eq!(o.digest().unwrap_err().code, codes::OFUDA_ORDER);
    }
}

#[cfg(test)]
mod consistency;
