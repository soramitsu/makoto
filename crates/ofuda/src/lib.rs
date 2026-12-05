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
pub use ofuda::{read_ofuda, Ofuda};
pub use policy::{
    evaluate, evaluate_floor, parse_policy, Facts, Policy, PolicyRole, Reason, Rebuild, Verdict,
};

use serde_json::Value;
use std::fmt;

/// The language edition of 0.1, the only one there is.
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

/// A capability: an effect a package may be granted (ch. 01 §5). 0.1 has exactly one.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Capability {
    /// Console output.
    Io,
}

/// Effect names of ch. 01 §5.1 that are `[future]`: naming one is "not supported in 0.1".
pub const FUTURE_CAPABILITIES: [&str; 9] =
    ["alloc", "fs", "net", "time", "rand", "env", "thread", "ffi", "hw"];

impl Capability {
    pub const ALL: [Capability; 1] = [Capability::Io];

    pub fn as_str(self) -> &'static str {
        match self {
            Capability::Io => "io",
        }
    }

    pub fn parse(s: &str) -> Option<Capability> {
        Capability::ALL.into_iter().find(|c| c.as_str() == s)
    }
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
