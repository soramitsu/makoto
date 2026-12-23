//! The identity of the running toolchain (`kotowari/05-toolchain.md` §6.2 `toolchain`,
//! `kotowari/04-verification.md` §7.3): what a lock and an Ofuda record, and what a verifier
//! takes from its own running implementation, never from a certificate.
//!
//! - `makoto`: the toolchain version (the workspace version, `0.1.0`).
//! - `build`: `digest(tool, toolchain source inventory)` — see `build.rs`. Rust builds are not
//!   byte-reproducible across profiles and hosts, so the bootstrap identifies its build by the
//!   sources it was compiled from (every crate's `src/`, the manifests, `Cargo.lock`, the
//!   embedded standard library and contracts, vendored mimalloc C and header files and
//!   tool-owned Lean sources) and the `rustc -vV` line. Two toolchains built from the same
//!   sources with the same compiler have the same identity.
//! - `kernel`: Lean `4.30.0`; its build digest is Saniwa's installed-file inventory digest.
//! - `prelude`: Ukehi's prelude digest; checked equal to the prelude Saniwa compiled.
//! - `proof_library`: `digest(proof-library, canonical JSON [[path, digest(source, bytes)], …])`
//!   over the tool-owned modules `formal/lean/Makoto/Proof/*.lean`, sorted by path; checked
//!   equal to the sources of the library Saniwa's producer imports.
//! - `portfolio`: `ukehi_auto/1`; `ukehi_rules`: Ukehi's rule version; `saniwa_profile`:
//!   Saniwa's replay profile.
//!
//! [0.2] A certificate of a package written in Makoto 0.2.0 records `makoto = "0.2.0"`
//! ([`for_language`]) and two more identity digests (ch. 05 §11.4, §11.5):
//!
//! - `std`: [`std_digest`], `digest(source-tree, canonical JSON [[path, sha256 hex], …])` over
//!   the `std/*.mkt` sources this toolchain carries, sorted by path (computed by `build.rs`);
//! - `intrinsic_contracts`: [`intrinsic_contracts_digest`], `digest(source, bytes)` of
//!   `std/intrinsics.spec.mkt`, the trusted contract module `std::intrinsics` (D-181).
//!
//! Both are taken from the running toolchain, never from a certificate.

use crate::codes;
use makoto_base::{digest, to_canonical, Diagnostic, Diagnostics, Digest, DigestKind, Span};
use serde_json::json;
use std::path::Path;

/// The toolchain version.
pub const MAKOTO_VERSION: &str = env!("CARGO_PKG_VERSION");
/// The portfolio identity recorded in locks and Ofudas.
pub const PORTFOLIO: &str = "ukehi_auto/1";
/// The binary target recorded by this toolchain's native release recipe.
pub const TARGET: &str = makoto_cgen::recipe::TARGET_NAME;
/// The kernel of the 0.1 profile.
pub const KERNEL_NAME: &str = "lean4";
pub const KERNEL_VERSION: &str = "4.30.0";
/// The name of the pinned termination-support module in the replay base (A1 §9).
pub const SUPPORT_MODULE: &str = "Makoto.Proof.Termination";

/// The toolchain source inventory computed by `build.rs`.
const TOOLCHAIN_SOURCES: &str = include_str!(concat!(env!("OUT_DIR"), "/toolchain_sources.json"));
/// [0.2] The inventory of the `std` sources this toolchain carries, computed by `build.rs`.
const STD_SOURCES: &str = include_str!(concat!(env!("OUT_DIR"), "/std_sources.json"));
/// [0.2] The bytes of `std/intrinsics.spec.mkt` as compiled into this toolchain.
const STD_INTRINSICS: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/std_intrinsics.spec.mkt"));

// The front end and this crate read the contract file in separate build
// steps. Refuse a mixed build at compile time, before it can emit an Ofuda.
const _: () = {
    let source = makoto_front::INTRINSIC_CONTRACTS;
    assert!(source.len() == STD_INTRINSICS.len(), "different intrinsic contracts in makoto-front and kamotsu");
    let mut i = 0;
    while i < source.len() {
        assert!(source[i] == STD_INTRINSICS[i], "different intrinsic contracts in makoto-front and kamotsu");
        i += 1;
    }
};

/// [0.2] `toolchain.std`: the digest of the `std` library this toolchain links into every 0.2
/// program.
pub fn std_digest() -> Digest {
    digest(DigestKind::SourceTree, STD_SOURCES.as_bytes())
}

/// [0.2] `toolchain.intrinsic_contracts`: the digest of `std::intrinsics`.
pub fn intrinsic_contracts_digest() -> Digest {
    digest(DigestKind::Source, STD_INTRINSICS)
}

/// [0.2] The toolchain record a certificate of a package written in `language` carries: the
/// running toolchain's identity with `makoto` naming the language (ch. 05 §11.5) and
/// `ukehi_rules` the rules its goals were generated under (`ukehi::RULE_VERSION_2`; see
/// [`crate::Package::rules`]). A 0.1 package's record is the running identity unchanged
/// (`ukehi::RULE_VERSION`, 1).
pub fn for_language(mut record: ofuda::ofuda::Toolchain, language: ofuda::Language) -> ofuda::ofuda::Toolchain {
    if language.is_02() {
        record.makoto = language.as_str().to_string();
        record.ukehi_rules = if record.saniwa_profile == crate::native_proof::PROFILE_5 {
            ukehi::CLOSED_TEST_RULE_VERSION
        } else {
            ukehi::RULE_VERSION_2
        };
    }
    record
}

macro_rules! lean {
    ($path:literal) => {
        ($path, include_bytes!(concat!("../../../formal/lean/", $path)).as_slice())
    };
}

/// The tool-owned proof library, as compiled into this toolchain.
const PROOF_LIBRARY: &[(&str, &[u8])] = &[
    lean!("Makoto/Proof/Auto.lean"),
    lean!("Makoto/Proof/Seq.lean"),
    lean!("Makoto/Proof/SeqSimp.lean"),
    lean!("Makoto/Proof/Termination.lean"),
    lean!("Makoto/Proof/Word.lean"),
    lean!("Makoto/Proof/WordSimp.lean"),
];

/// The termination-support module's source as compiled into this toolchain.
fn termination_source() -> &'static [u8] {
    PROOF_LIBRARY.iter().find(|(p, _)| *p == "Makoto/Proof/Termination.lean").map(|(_, b)| *b).unwrap_or(&[])
}

/// `toolchain.build`.
pub fn build_digest() -> Digest {
    digest(DigestKind::Tool, TOOLCHAIN_SOURCES.as_bytes())
}

/// `toolchain.proof_library`.
pub fn proof_library_digest() -> Digest {
    let records: Vec<serde_json::Value> = PROOF_LIBRARY
        .iter()
        .map(|(p, b)| json!([p, digest(DigestKind::Source, b).to_string()]))
        .collect();
    // Only ASCII strings: canonical encoding cannot fail.
    let text = to_canonical(&serde_json::Value::Array(records)).unwrap_or_default();
    digest(DigestKind::ProofLibrary, text.as_bytes())
}

/// The `support` member of the base digest (A1 §9).
pub fn support() -> Vec<(String, Digest)> {
    vec![(SUPPORT_MODULE.to_string(), ukehi::support_digest(termination_source()))]
}

/// The identity of the running toolchain, with the located kernel toolchain.
#[derive(Clone, Debug)]
pub struct Identity {
    pub record: ofuda::ofuda::Toolchain,
    pub saniwa: saniwa::Toolchain,
}

fn inconsistent(msg: impl Into<String>) -> Diagnostic {
    Diagnostic::error(codes::TOOLCHAIN_INCONSISTENT, Span::DUMMY, msg)
        .with_note("rebuild the toolchain (`cargo build`) so that every component embeds the same tool-owned Lean sources")
}

/// Locate the kernel toolchain (Saniwa provisions its tool-owned programs and library on first
/// use) and assemble the identity. Fails with [`codes::KERNEL_UNAVAILABLE`] when the pinned
/// kernel is missing, and with [`codes::TOOLCHAIN_INCONSISTENT`] when Saniwa and this crate
/// were compiled from different tool-owned sources.
pub fn locate() -> Result<Identity, Diagnostics> {
    let tc = saniwa::Toolchain::locate().map_err(|d| {
        let mut out = Diagnostics::new();
        out.push(
            Diagnostic::error(codes::KERNEL_UNAVAILABLE, Span::DUMMY, "the pinned kernel toolchain (Lean 4.30.0 and Saniwa's replay tools) is not available on this host")
                .with_note("this is an infrastructure condition, not a verdict on the program"),
        );
        out.extend(d);
        out
    })?;
    let mut errs = Diagnostics::new();
    if tc.prelude_digest() != ukehi::prelude_digest() {
        errs.push(inconsistent("Ukehi and Saniwa were compiled with different logic preludes"));
    }
    if let Err(d) = check_library(tc.proof_lib()) {
        errs.push(d);
    }
    if !errs.is_empty() {
        return Err(errs);
    }
    let record = ofuda::ofuda::Toolchain {
        makoto: MAKOTO_VERSION.to_string(),
        build: build_digest(),
        kernel: ofuda::ofuda::Kernel {
            name: KERNEL_NAME.to_string(),
            version: KERNEL_VERSION.to_string(),
            build: tc.kernel_digest(),
        },
        prelude: ukehi::prelude_digest(),
        proof_library: proof_library_digest(),
        portfolio: PORTFOLIO.to_string(),
        ukehi_rules: ukehi::RULE_VERSION,
        saniwa_profile: saniwa::evidence::PROFILE.to_string(),
    };
    Ok(Identity { record, saniwa: tc })
}

/// The library Saniwa's producer imports must be built from exactly the sources this crate
/// records as the proof library.
fn check_library(dir: &Path) -> Result<(), Diagnostic> {
    for (rel, bytes) in PROOF_LIBRARY {
        match std::fs::read(dir.join(rel)) {
            Ok(b) if b == *bytes => {}
            Ok(_) => return Err(inconsistent(format!("the proof library module {rel} that Saniwa built differs from the one this toolchain records"))),
            Err(e) => return Err(inconsistent(format!("cannot read the proof library module {rel} that Saniwa built: {e}"))),
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn identity_inputs_are_deterministic_and_canonical() {
        assert_eq!(build_digest(), build_digest());
        let v = makoto_base::from_canonical(TOOLCHAIN_SOURCES).expect("the source inventory is canonical JSON");
        let items = v.as_array().expect("an array");
        assert!(items.len() > 20);
        // Sorted by path, the rustc record last; no absolute paths.
        let paths: Vec<&str> = items.iter().map(|r| r[0].as_str().unwrap()).collect();
        assert_eq!(paths.last(), Some(&"rustc"));
        let files = &paths[..paths.len() - 1];
        assert!(files.windows(2).all(|w| w[0] < w[1]));
        assert!(files.iter().all(|p| !p.starts_with('/') && !p.contains("..")));
        assert!(files.contains(&"crates/kamotsu/src/identity.rs"));
        assert!(files.contains(&"formal/lean/Makoto/Prelude.lean"));
        // Integration tests stay out. Unit test modules belong to a crate's `src/`, which is
        // recorded whole.
        let in_crate_src = |p: &str| p.starts_with("crates/") && p.split('/').nth(2) == Some("src");
        assert!(files.iter().all(|p| !p.contains("/tests/") || in_crate_src(p)));
        assert_ne!(proof_library_digest(), build_digest());
        assert_eq!(support()[0].0, "Makoto.Proof.Termination");
    }

    #[test]
    fn the_02_identity_digests_come_from_the_running_toolchain() {
        let v = makoto_base::from_canonical(STD_SOURCES).expect("the std inventory is canonical JSON");
        let paths: Vec<&str> = v.as_array().unwrap().iter().map(|r| r[0].as_str().unwrap()).collect();
        assert!(paths.windows(2).all(|w| w[0] < w[1]));
        assert!(paths.iter().all(|p| p.starts_with("std/") && p.ends_with(".mkt")));
        assert_eq!(paths.contains(&"std/intrinsics.spec.mkt"), !STD_INTRINSICS.is_empty());
        assert_eq!(std_digest(), std_digest());
        assert_ne!(std_digest(), intrinsic_contracts_digest());
        let record = ofuda::ofuda::Toolchain {
            makoto: MAKOTO_VERSION.into(),
            build: build_digest(),
            kernel: ofuda::ofuda::Kernel { name: KERNEL_NAME.into(), version: KERNEL_VERSION.into(), build: build_digest() },
            prelude: build_digest(),
            proof_library: proof_library_digest(),
            portfolio: PORTFOLIO.into(),
            ukehi_rules: 1,
            saniwa_profile: "saniwa/0.1".into(),
        };
        assert_eq!(for_language(record.clone(), ofuda::Language::V0_1), record);
        assert_eq!(for_language(record.clone(), ofuda::Language::V0_2).makoto, "0.2.0");
        assert_eq!(for_language(record.clone(), ofuda::Language::V0_2).ukehi_rules, 2);
        assert_eq!(for_language(record.clone(), ofuda::Language::V0_1).ukehi_rules, ukehi::RULE_VERSION);
    }
}
