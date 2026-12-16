//! Detached human approval of a package's complete, sealed specification.
//! Both gates use the compiler's in-memory snapshot. The reviewer keys come
//! exclusively from the operator's verifier policy, never from the package.
use crate::commands::{Ctx, FAILURE, SUCCESS};
use crate::{Format, Package};
use ed25519_dalek::{Signature, VerifyingKey};
use makoto_base::{digest, to_canonical, Diagnostic, Digest, DigestKind, Span};
use ofuda::{Capability, Policy};
use serde_json::{json, Value};
use std::collections::BTreeSet;
use std::fs::File;
use std::io::{Read, Write};
use std::path::Path;

fn error(message: impl Into<String>) -> Diagnostic {
    Diagnostic::error(ofuda::codes::ATTESTATIONS_UNAVAILABLE, Span::DUMMY, message)
}

fn grants(caps: &BTreeSet<Capability>) -> Vec<&'static str> {
    caps.iter().map(|cap| cap.as_str()).collect()
}

/// One signature covers the whole ordered set, including removals and the
/// dependency policies that must agree to release. No digest of an executable
/// body, proof, or changing build tool is part of the review.
pub(crate) fn subject(pkg: &Package) -> Value {
    let interfaces: Vec<_> = pkg
        .interfaces
        .iter()
        .map(|i| json!({"module": i.module, "digest": i.digest}))
        .collect();
    let dependencies: Vec<_> = pkg
        .dependencies
        .iter()
        .map(|(name, dep)| {
            json!({"package": name, "modules": dep.modules,
               "policy": dep.policy.digest(), "grants": grants(&dep.capabilities.granted)})
        })
        .collect();
    let mut subject = json!({
        "schema":"makoto.specification-review.v1",
        "edition":ofuda::EDITION, "language":pkg.language().as_str(),
        "package":pkg.name(), "kind":if pkg.manifest.library.is_some() {"lib"} else {"bin"},
        "interfaces":interfaces, "policy":pkg.policy().digest(),
        "grants":grants(&pkg.granted()), "dependencies":dependencies,
    });
    // A trait can depend on an associated logical definition in the
    // implementation file. Preserve payload bytes for trait-free packages.
    if let Ok(Some(digest)) = &pkg.front.trait_review {
        subject["trait_implementations"] = json!(digest);
    }
    subject
}

fn payload(pkg: &Package) -> Result<String, Diagnostic> {
    if pkg.interfaces.is_empty() || pkg.front.public_contracts.is_empty() {
        return Err(error(
            "review requires a sealed public executable declaration",
        ));
    }
    if let Some((name, _)) = pkg
        .front
        .public_contracts
        .iter()
        .find(|(_, sealed)| !**sealed)
    {
        return Err(error(format!(
            "review requires a spec file declaration for public function `{name}`"
        )));
    }
    if let Some(name) = pkg.front.public_without_contract.first() {
        return Err(error(format!(
            "review requires a spec file declaration for public instance `{name}`"
        )));
    }
    if let Err(name) = &pkg.front.trait_review {
        return Err(error(format!(
            "review cannot resolve the sealed trait specification for `{name}`"
        )));
    }
    to_canonical(&subject(pkg))
        .map_err(|e| error(format!("cannot encode specification review: {e}")))
}

fn identity(bytes: &str) -> Digest {
    digest(DigestKind::Review, bytes.as_bytes())
}

/// A successful check exposes the candidate identity for comparison, even
/// when the operator hasn't supplied a trusted pin.
pub(crate) fn candidate(pkg: &Package) -> Option<Digest> {
    payload(pkg).ok().map(|s| identity(&s))
}

pub(crate) fn pin(ctx: &Ctx, pkg: &Package) -> Result<(), Diagnostic> {
    if let Some(expected) = ctx.request.expected_review {
        let actual = identity(&payload(pkg)?);
        if expected != actual {
            return Err(error(format!(
                "reviewed specification {expected} differs from {actual}"
            ))
            .with_note(
                "compare the approved and proposed package with kamotsu compat --from OLD --to NEW",
            ));
        }
        ctx.reporter.status(
            "Kotowari",
            format!("matched reviewed specification {actual}"),
        );
    }
    Ok(())
}

/// Export exactly the bytes the verifier will reconstruct. Never replace an
/// existing approval file, even if the caller names the wrong destination.
pub fn run(ctx: &Ctx, write: Option<&Path>) -> i32 {
    let Some(pkg) = ctx.load() else {
        return FAILURE;
    };
    let report = || -> Result<(), Diagnostic> {
        let bytes = payload(&pkg)?;
        if let Some(path) = write {
            let mut f = File::create_new(path)
                .map_err(|e| error(format!("cannot create {}: {e}", path.display())))?;
            f.write_all(bytes.as_bytes())
                .map_err(|e| error(format!("cannot write {}: {e}", path.display())))?;
        }
        let id = identity(&bytes);
        if ctx.reporter.format() == Format::Human {
            ctx.reporter.text(format!("{}  {}\n", pkg.name(), id));
            for i in &pkg.interfaces {
                ctx.reporter.text(format!("  {}  {}\n", i.module, i.digest));
            }
            ctx.reporter.status(
                "Kotowari",
                "review payload only. No proof or reviewer approval is implied.",
            );
        }
        ctx.reporter
            .record("review", json!({"digest":id,"subject":subject(&pkg)}));
        Ok(())
    };
    if let Err(d) = report() {
        ctx.reporter.diagnostic(&d, &pkg.map);
        return FAILURE;
    }
    SUCCESS
}

fn key(name: &str) -> Result<VerifyingKey, Diagnostic> {
    let bad = || error("expected a reviewer identity ed25519:<64 lowercase hexadecimal digits>");
    let hex = name.strip_prefix("ed25519:").ok_or_else(bad)?;
    let raw: Digest = format!("sha256:{hex}").parse().map_err(|_| bad())?;
    let key = VerifyingKey::from_bytes(&raw.0).map_err(|_| bad())?;
    if key.is_weak() {
        return Err(error("invalid weak reviewer public key"));
    }
    Ok(key)
}

/// Only the explicitly trusted keys can contribute. A missing signature for a
/// particular key is allowed when the remaining distinct keys meet the quorum.
pub(crate) fn verify(
    ctx: &Ctx,
    pkg: &Package,
    verifier: Option<&Policy>,
) -> Result<BTreeSet<String>, Diagnostic> {
    let required = pkg
        .dependencies
        .values()
        .map(|d| d.policy.review_attestations)
        .fold(
            pkg.policy()
                .review_attestations
                .max(verifier.map_or(0, |policy| policy.review_attestations)),
            u32::max,
        );
    let mut valid = BTreeSet::new();
    if ctx.request.unreviewed {
        if required != 0 || ctx.request.reviews.is_some() {
            return Err(error(format!(
                "--unreviewed cannot waive a policy requiring {required} signed review(s) or be combined with --reviews"
            )));
        }
        ctx.reporter
            .record("review-unreviewed", json!({"required":0}));
        ctx.reporter.status(
            "Kotowari",
            "unreviewed local rehearsal. No specification approval.",
        );
        return Ok(valid);
    }
    // The operator sets the trust roots. A package can raise the minimum,
    // but a package change can never remove the operator's last review.
    let required = required.max(1);
    let missing = || {
        error(format!(
            "release and verification require {required} signed specification review(s). \
             Supply --policy FILE and --reviews DIR"
        ))
        .with_note(
            "For a local rehearsal only, use --unreviewed if all policies permit zero reviews.",
        )
    };
    let policy = verifier.ok_or_else(missing)?;
    let dir = ctx.request.reviews.as_deref().ok_or_else(missing)?;
    let bytes = payload(pkg)?;
    // Select by the reviewed bytes. Workspace member paths may contain
    // parent components and package names need not be unique across roots.
    let group;
    let dir = if ctx.request.workspace_reviews {
        group = dir.join(identity(&bytes).to_hex());
        group.as_path()
    } else {
        dir
    };
    let reviewers = policy
        .reviewers
        .as_ref()
        .filter(|r| r.len() >= required as usize)
        .ok_or_else(|| {
            error(format!(
                "at least {required} distinct reviewer keys are required in the verifier policy"
            ))
        })?;
    for name in reviewers {
        let public = key(name)?;
        let path = dir.join(format!("{}.sig", &name["ed25519:".len()..]));
        let bad = |reason: &str| error(format!("invalid review from {name}: {reason}"));
        let meta = match path.symlink_metadata() {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
            Err(e) => return Err(bad(&e.to_string())),
            Ok(m) => m,
        };
        if !meta.is_file() || meta.len() != 64 {
            return Err(bad(
                "expected a regular file containing one 64-byte signature",
            ));
        }
        let mut signature = Vec::new();
        File::open(&path)
            .and_then(|f| f.take(65).read_to_end(&mut signature))
            .map_err(|e| bad(&e.to_string()))?;
        let signature =
            Signature::from_slice(&signature).map_err(|_| bad("wrong signature size"))?;
        public
            .verify_strict(bytes.as_bytes(), &signature)
            .map_err(|_| bad("signature does not verify for the regenerated specification"))?;
        valid.insert(name.clone());
    }
    if valid.len() < required as usize {
        return Err(error(format!(
            "received {} valid specification reviews, need {required}",
            valid.len()
        )));
    }
    let id = identity(&bytes);
    ctx.reporter.record(
        "review-verified",
        json!({"digest":id,"required":required,"reviewers":valid,"policy":policy.digest()}),
    );
    ctx.reporter.status(
        "Kotowari",
        format!("verified {} signed review(s) of {id}", valid.len()),
    );
    Ok(valid)
}
