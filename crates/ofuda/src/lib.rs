//! Ofuda certificates, Kotowari policy, the package manifest and lock, and the source
//! inventory (`kotowari/05-toolchain.md` §3–§6).
//!
//! This crate **models, digests, compares and evaluates**. It performs no proof checking and no
//! compilation: statuses, goal digests, Core and definitions digests, capability sets and the
//! like are computed elsewhere and handed to it.
//!
//! | Module | Contents |
//! | --- | --- |
//! | [`manifest`] | strict `Kamotsu.toml` parser and model (ch. 05 §3, §5.2) |
//! | [`policy`] | `Kotowari.toml`, the bootstrap floor, the strict policy, composition, evaluation (§5) |
//! | [`lock`] | `Kamotsu.lock` model, canonical writer, strict reader, `--locked` comparison (§4) |
//! | [`inventory`](mod@inventory) | the verifier's own source inventory, tree digest and interface digests (§6.3 step 2, ch. 02 §10.1) |
//! | [`ofuda`] | the certificate model (§6.2), canonical writer, strict reader, digest |
//! | [`compare`](mod@compare) | field-by-field comparison of a regenerated and a presented Ofuda (§6.3 steps 4, 5, 7) |
//! | [`evidence`] | the evidence bundle directory `<name>.evidence/` |
//! | [`names`] | syntax of identifiers, paths, spans and obligation ids |
//! | [`codes`] | every diagnostic and reason code this crate emits |
//!
//! Everything here is in the trusted computing base at every stage (ch. 00 §4: "Ofuda
//! encoding, policy check, hashing"). Canonical JSON and digests come from `makoto-base`.

pub mod codes;
pub mod compare;
pub mod evidence;
pub mod inventory;
pub mod lock;
pub mod manifest;
pub mod names;
pub mod ofuda;
pub mod policy;

mod decode;
mod directory;
mod toml_doc;

#[cfg(test)]
mod testutil;

pub use compare::{compare, compare_parts, Mismatch, Part};
pub use evidence::EvidenceBundle;
pub use inventory::{
    interface_digests, inventory, scan, tree_digest, Declared, InterfaceInput, Inventory, Role,
    Snapshot, SourceRecord,
};
pub use lock::{Lock, LockEntry, ProofRef};
pub use manifest::{parse_manifest, Generator, Manifest, RegistryDependency, Verification};
pub use names::{Family, ObligationClass, ObligationId, VersionRange};
pub use manifest::{language_of, RuntimeConfig};
pub use ofuda::{read_ofuda, Ofuda};
pub use policy::{
    evaluate, evaluate_floor, parse_policy, parse_policy_for, partial_reasons, Facts, Policy, PolicyRole, Reason, Rebuild,
    Verdict,
};

use serde_json::Value;
use std::fmt;

/// The language edition of 0.1, the only one there is (0.2 keeps it).
pub const EDITION: &str = "2027";

/// The assurance stage of this implementation (ch. 00 §4). A verifier takes the stage from its
/// own running implementation, never from a certificate.
pub const TOOLCHAIN_STAGE: Stage = Stage::S0;

/// An assurance stage (ch. 00 §4). Ordered: `S0 < S1 < … < S4`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Stage {
    S0,
    S1,
    S2,
    S3,
    S4,
}

impl Stage {
    pub const ALL: [Stage; 5] = [Stage::S0, Stage::S1, Stage::S2, Stage::S3, Stage::S4];

    pub fn as_str(self) -> &'static str {
        match self {
            Stage::S0 => "S0",
            Stage::S1 => "S1",
            Stage::S2 => "S2",
            Stage::S3 => "S3",
            Stage::S4 => "S4",
        }
    }

    pub fn parse(s: &str) -> Option<Stage> {
        Stage::ALL.into_iter().find(|st| st.as_str() == s)
    }
}

impl fmt::Display for Stage {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// The language a package is written in, selected by its manifest's `[toolchain] makoto`
/// (`kotowari/05-toolchain.md` §3, §11.1). This toolchain builds both: a `0.1.0` package keeps
/// every 0.1 rule (manifest, policy, certificate schema and bytes, rules version 1), and a
/// `0.2.0` package uses the services profile of ch. 09.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Language {
    /// `makoto = "0.1.0"`.
    V0_1,
    /// `makoto = "0.2.0"`: the services profile (ch. 09, ch. 05 §11).
    V0_2,
}

impl Language {
    pub const ALL: [Language; 2] = [Language::V0_1, Language::V0_2];

    /// The `[toolchain] makoto` value, which is also the certificate's `toolchain.makoto`.
    pub fn as_str(self) -> &'static str {
        match self {
            Language::V0_1 => "0.1.0",
            Language::V0_2 => "0.2.0",
        }
    }

    pub fn parse(s: &str) -> Option<Language> {
        Language::ALL.into_iter().find(|l| l.as_str() == s)
    }

    /// Whether this is the services profile.
    pub fn is_02(self) -> bool {
        self == Language::V0_2
    }
}

impl fmt::Display for Language {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// A capability: an effect a package may be granted (ch. 01 §5; ch. 05 §11.1). 0.1 has
/// exactly one, `io`; 0.2 adds the seven effects of D-180 (D-194: capabilities are named
/// effects only).
///
/// The variants are declared in ascending order of their names, so the derived order is the
/// canonical order of capability sets in certificates and policy records (ascending strings).
/// The sort order of effects in Core (`makoto_core::Effect`) is a different order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Capability {
    /// [0.2] Fallible heap allocation.
    Alloc,
    /// [0.2] Read-only process environment and arguments.
    Env,
    /// [0.2] Files.
    Fs,
    /// Console output (and, in 0.1, every host operation).
    Io,
    /// [0.2] TCP and the TLS client.
    Net,
    /// [0.2] Operating-system randomness.
    Rand,
    /// [0.2] Tasks.
    Thread,
    /// [0.2] Clocks and sleeping.
    Time,
}

/// Effect names of ch. 01 §5.1 that are `[future]` in 0.1: naming one in a 0.1 manifest or
/// certificate is "not supported in 0.1".
pub const FUTURE_CAPABILITIES: [&str; 9] =
    ["alloc", "fs", "net", "time", "rand", "env", "thread", "ffi", "hw"];

/// [0.2] Effect names that stay refused in 0.2 (`capability `X` is not supported in 0.2`).
pub const UNSUPPORTED_02_CAPABILITIES: [&str; 2] = ["ffi", "hw"];

impl Capability {
    /// Every capability, in canonical (ascending name) order.
    pub const ALL: [Capability; 8] = [
        Capability::Alloc,
        Capability::Env,
        Capability::Fs,
        Capability::Io,
        Capability::Net,
        Capability::Rand,
        Capability::Thread,
        Capability::Time,
    ];

    pub fn as_str(self) -> &'static str {
        match self {
            Capability::Alloc => "alloc",
            Capability::Env => "env",
            Capability::Fs => "fs",
            Capability::Io => "io",
            Capability::Net => "net",
            Capability::Rand => "rand",
            Capability::Thread => "thread",
            Capability::Time => "time",
        }
    }

    /// Any of the eight names. A reader of a 0.1 document must also check
    /// [`Capability::in_language`].
    pub fn parse(s: &str) -> Option<Capability> {
        Capability::ALL.into_iter().find(|c| c.as_str() == s)
    }

    /// Whether `language` has this capability: `io` in 0.1, all eight in 0.2.
    pub fn in_language(self, language: Language) -> bool {
        language.is_02() || self == Capability::Io
    }

    /// [0.2] A host effect: one charged by a host operation of the reclassified table
    /// (ch. 01 §8.11): `env`, `fs`, `net`, `rand` or `time`. Console `io`, `alloc` and
    /// `thread` are not host effects. A binary with a host effect or `thread` links the host
    /// runtime and may have a `[runtime]` table (ch. 05 §11.1).
    pub fn is_host(self) -> bool {
        matches!(self, Capability::Env | Capability::Fs | Capability::Net | Capability::Rand | Capability::Time)
    }

    /// The Core effect this capability grants.
    pub fn effect(self) -> makoto_core::Effect {
        use makoto_core::Effect;
        match self {
            Capability::Alloc => Effect::Alloc,
            Capability::Env => Effect::Env,
            Capability::Fs => Effect::Fs,
            Capability::Io => Effect::Io,
            Capability::Net => Effect::Net,
            Capability::Rand => Effect::Rand,
            Capability::Thread => Effect::Thread,
            Capability::Time => Effect::Time,
        }
    }

    /// The capability that grants a Core effect (one per effect: D-194).
    pub fn of_effect(e: makoto_core::Effect) -> Capability {
        use makoto_core::Effect;
        match e {
            Effect::Io => Capability::Io,
            Effect::Alloc => Capability::Alloc,
            Effect::Fs => Capability::Fs,
            Effect::Net => Capability::Net,
            Effect::Time => Capability::Time,
            Effect::Rand => Capability::Rand,
            Effect::Env => Capability::Env,
            Effect::Thread => Capability::Thread,
        }
    }
}

/// [0.2] Whether a set of granted capabilities needs the host runtime: `thread` or a host
/// effect (ch. 05 §11.1, §11.5).
pub fn needs_host_runtime(granted: &std::collections::BTreeSet<Capability>) -> bool {
    granted.iter().any(|c| *c == Capability::Thread || c.is_host())
}

impl fmt::Display for Capability {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Encode a value that this crate built canonically.
///
/// Every value this crate builds contains only strings, Booleans, `null`, arrays, objects and
/// integers that were checked to lie in the signed 64-bit range, so encoding cannot fail; the
/// fallback is unreachable and is not a silent success (it yields text no decoder accepts).
pub(crate) fn canon(value: &Value) -> String {
    match makoto_base::to_canonical(value) {
        Ok(s) => s,
        Err(e) => format!("<unencodable: {e}>"),
    }
}

/// Sort diagnostics into the deterministic order of ch. 05 §10 (file, position, code).
pub(crate) fn sort_diagnostics(items: &mut [makoto_base::Diagnostic]) {
    items.sort_by(|a, b| {
        (a.span.file, a.span.lo, a.span.hi, &a.code, &a.message)
            .cmp(&(b.span.file, b.span.lo, b.span.hi, &b.code, &b.message))
    });
}

/// Collect diagnostics into a sorted [`makoto_base::Diagnostics`].
pub(crate) fn into_diagnostics(mut items: Vec<makoto_base::Diagnostic>) -> makoto_base::Diagnostics {
    sort_diagnostics(&mut items);
    let mut out = makoto_base::Diagnostics::new();
    for d in items {
        out.push(d);
    }
    out
}
