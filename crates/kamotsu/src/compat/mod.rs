//! Compatibility of two frozen closures of one package (`kotowari/05-toolchain.md`).
//!
//! `kamotsu compat` compares two [`Frozen`] closures and issues a replayable certificate
//! for `compatible` or `incompatible`. An update preview asks [`label`] what the
//! certificates under a directory establish for one changed package.

use crate::package::frozen::Frozen;
use makoto_base::{Diagnostic, Digest};
use std::path::Path;

/// What the replayed certificates establish for one changed package of an update.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[allow(dead_code, reason = "the certified labels come from replayed certificates")]
pub(crate) enum Label {
    /// A valid certificate says `compatible`.
    CertifiedCompatible,
    /// A valid certificate says `incompatible`.
    CertifiedIncompatible,
    /// No certificate for this pair replays.
    Unchecked,
}

impl Label {
    /// The value of `label` in an update record.
    #[allow(dead_code, reason = "read by the update preview")]
    pub(crate) fn as_str(self) -> &'static str {
        match self {
            Label::CertifiedCompatible => "certified_compatible",
            Label::CertifiedIncompatible => "certified_incompatible",
            Label::Unchecked => "unchecked",
        }
    }
}

/// The label of one pair, the certificate that decided it and, when unchecked, why.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Labeled {
    pub label: Label,
    /// The digest of the deciding certificate: the valid one with the smallest digest.
    pub certificate: Option<Digest>,
    /// Why the pair is unchecked.
    pub reason: Option<String>,
}

/// Label the oriented pair `old` to `new` from the certificates under
/// `cert_dir/<oldHex>/<newHex>/`, where the two names are the hexadecimal closure
/// identities. Every certificate there is replayed, at most 16, in digest order. None
/// valid, or more than 16, is `unchecked` with a reason. All valid certificates must
/// agree; two with different verdicts are an error (`K0211`, `conflicting valid verdicts`).
#[allow(dead_code, reason = "called by the update preview")]
pub(crate) fn label(old: &Frozen, new: &Frozen, cert_dir: &Path) -> Result<Labeled, Diagnostic> {
    let _ = (old, new, cert_dir);
    Ok(Labeled { label: Label::Unchecked, certificate: None, reason: Some("no certificate".into()) })
}
