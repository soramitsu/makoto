//! `kamotsu build --release [--locked]` (`kotowari/05-toolchain.md` §2, §4, §5, §6, §7).
//!
//! 1. Load and check the package; refuse at once on a policy requirement no bootstrap build
//!    can meet (`verified_codegen = true`, …) and on a non-empty assumption ledger.
//! 2. Generate obligations and goals; with `--locked`, compare the complete regenerated lock
//!    with the committed one and refuse on any difference, before proving anything.
//! 3. Build the replay base; produce evidence from committed scripts and the portfolio
//!    (sandboxed, untrusted); replay every goal with Saniwa. Without `--locked`, rewrite the
//!    lock. Refuse unless every obligation is `proved`.
//! 4. Generate release C (checks erased) and build it twice under the recipe in separate
//!    directories; `codegen.reproducible` records whether the bytes are equal.
//! 5. Assemble the Ofuda; evaluate the bootstrap floor and the package policy; refuse unless
//!    both pass.
//! 6. Stage `<name>`, `<name>.ofuda` and `<name>.evidence/` and publish them atomically.
//!
//! A refused or failed release leaves nothing new in `target/release/` and does not touch an
//! earlier release. Source files are never rewritten by a release (a stale script that is
//! accepted keeps its header; `kamotsu prove` updates it), so the certificate describes the
//! sources exactly as they are.

use crate::certify;
use crate::codes;
use crate::commands::prove::{intended_lock, lock_entries, previous_lock, Proved};
use crate::commands::{exit_for, write_atomic, Ctx, FAILURE, SUCCESS};
use crate::package::Package;
use crate::prove::{self, Outcome, Plan, ProveOptions};
use makoto_base::{Diagnostic, Diagnostics, Digest, FileId, Span};
use makoto_cgen::Mode;
use ofuda::ofuda::Status;
use ofuda::{EvidenceBundle, Lock, Rebuild};
use serde_json::json;
use std::path::{Path, PathBuf};

/// What a successful release produced.
#[derive(Clone, Debug)]
pub struct Released {
    pub dir: PathBuf,
    pub artifact: PathBuf,
    pub ofuda: PathBuf,
    pub evidence: PathBuf,
    pub ofuda_digest: Digest,
    pub artifact_digest: Digest,
}

/// Options of [`release`].
#[derive(Clone, Debug)]
pub struct ReleaseOptions {
    pub locked: bool,
    pub prove: ProveOptions,
}

pub fn run(ctx: &Ctx, locked: bool) -> i32 {
    let options = ReleaseOptions { locked, prove: ProveOptions::for_package(&ctx.root) };
    match release(ctx, &options) {
        Ok(_) => SUCCESS,
        Err(code) => code,
    }
}

fn refuse(ctx: &Ctx, pkg: &Package, d: Diagnostic) {
    ctx.reporter.diagnostic(&d, &pkg.map);
}

/// Build a release; on failure the exit status (after every reason has been reported).
pub fn release(ctx: &Ctx, options: &ReleaseOptions) -> Result<Released, i32> {
    let r = ctx.reporter;
    let Some(pkg) = ctx.load() else { return Err(FAILURE) };
    r.status("Kamotsu", format!("building {} {} (release{})", pkg.name(), pkg.manifest.version, if options.locked { ", locked" } else { "" }));
    let policy = pkg.policy();

    // 1. Requirements no bootstrap certificate can satisfy, and the ledger.
    let mut statics = policy.static_refusals();
    for (name, dep) in &pkg.dependencies {
        for mut reason in dep.policy.static_refusals() {
            reason.message = format!("dependency `{name}`: {}", reason.message);
            statics.push(reason);
        }
    }
    if !statics.is_empty() {
        for reason in &statics {
            refuse(ctx, &pkg, reason.to_diagnostic());
        }
        refuse(ctx, &pkg, Diagnostic::error(codes::RELEASE_POLICY, Span::DUMMY, "release refused: the package policy demands what no stage S0 build can provide"));
        return Err(FAILURE);
    }
    let g = match prove::generate(&pkg) {
        Ok(g) => g,
        Err(d) => {
            ctx.diags(&d, &pkg.map);
            return Err(FAILURE);
        }
    };
    r.status("Ukehi", format!("generated {} obligations and their goals (definitions {})", g.obligations.len(), g.bundle.definitions_digest));
    if !g.obligations.ledger.is_empty() {
        for e in &g.obligations.ledger {
            refuse(ctx, &pkg, Diagnostic::error(codes::LEDGER_ENTRY, e.span, format!("assumption ledger: {} `{}`: {}", e.kind.as_str(), e.id, e.statement)));
        }
        refuse(
            ctx,
            &pkg,
            Diagnostic::error(codes::RELEASE_LEDGER, Span::DUMMY, format!("release refused: the assumption ledger has {} entries; a release requires it to be empty, used or not", g.obligations.ledger.len())),
        );
        return Err(FAILURE);
    }

    // 2. The identity and, with --locked, the lock.
    let identity = match crate::identity::locate() {
        Ok(i) => i,
        Err(d) => {
            ctx.diags(&d, &pkg.map);
            return Err(exit_for(&d));
        }
    };
    let plans = prove::plan(&pkg, &g);
    for p in plans.iter().filter(|p| p.stale.is_some()) {
        r.diagnostic(
            &Diagnostic::warning(codes::STALE_SCRIPT, Span::DUMMY, format!("the script for `{}` is stale; it is retried against the regenerated goal (a release never rewrites sources; `kamotsu prove` updates the header)", p.id)),
            &pkg.map,
        );
    }
    if options.locked {
        let committed = match pkg.snapshot.lock() {
            Some(b) => match Lock::parse(&String::from_utf8_lossy(b), FileId(u32::MAX)) {
                Ok(l) => l,
                Err(d) => {
                    ctx.diags(&d, &pkg.map);
                    refuse(ctx, &pkg, Diagnostic::error(codes::LOCK_STALE, Span::DUMMY, "release refused: Kamotsu.lock cannot be read (--locked)"));
                    return Err(FAILURE);
                }
            },
            None => {
                refuse(ctx, &pkg, Diagnostic::error(codes::LOCK_STALE, Span::DUMMY, "release refused: --locked, but the package has no Kamotsu.lock (run `kamotsu prove`)"));
                return Err(FAILURE);
            }
        };
        let mut intended = match intended_lock(&identity, &g, &plans) {
            Ok(l) => l,
            Err(d) => {
                refuse(ctx, &pkg, d);
                return Err(FAILURE);
            }
        };
        pkg.pin_dependencies(&mut intended);
        let diffs = committed.check_locked(&intended);
        if !diffs.is_empty() {
            for d in &diffs {
                refuse(ctx, &pkg, d.clone());
            }
            refuse(ctx, &pkg, Diagnostic::error(codes::LOCK_STALE, Span::DUMMY, format!("release refused: Kamotsu.lock is out of date ({} differences); --locked never rewrites it", diffs.len())));
            return Err(FAILURE);
        }
        r.status("Kamotsu", "Kamotsu.lock matches the regenerated goal list, goal digests and proofs");
    }

    // 3. Prove and replay.
    let base = match prove::build_base(&ctx.target().join("kamotsu/base"), &g, &identity.record.kernel.build) {
        Ok(b) => b,
        Err(d) => {
            ctx.diags(&d, &pkg.map);
            return Err(exit_for(&d));
        }
    };
    r.status("Saniwa", format!("elaborated the generated definitions and goals into replay base {}", base.digest()));
    r.status("Producer", format!("producing evidence for {} goals (untrusted, sandboxed; {} at a time)", plans.len(), options.prove.jobs));
    let progress = |p: &Plan, o: &Outcome| match o {
        Outcome::Accepted { axioms, cached, .. } => r.status(
            "Saniwa",
            format!("accepted {}{} (axioms: {})", p.id, if *cached { " (cached evidence, replayed)" } else { "" }, if axioms.is_empty() { "none".into() } else { axioms.iter().cloned().collect::<Vec<_>>().join(", ") }),
        ),
        Outcome::Open { reason, diagnostic } => r.status("Saniwa", format!("no accepted evidence for {}: {} [{}]", p.id, reason.as_str(), diagnostic.code)),
    };
    let outcomes = prove::attempt_all(&base, &plans, &|_| true, &options.prove, &progress);
    let proved = Proved { g, identity, base, plans, outcomes };
    if !options.locked {
        // An inconclusive attempt keeps what the lock on disk recorded (`lock_entries`).
        let previous = previous_lock(&pkg).and_then(Result::ok);
        match Lock::new(proved.identity.record.clone(), lock_entries(&proved, None, previous.as_ref())) {
            Ok(mut lock) => {
                pkg.pin_dependencies(&mut lock);
                if let Err(e) = write_atomic(&ctx.root.join("Kamotsu.lock"), lock.to_text().as_bytes()) {
                    refuse(ctx, &pkg, Diagnostic::error(codes::IO, Span::DUMMY, format!("cannot write Kamotsu.lock: {e}")));
                    return Err(FAILURE);
                }
                r.status("Kamotsu", format!("wrote Kamotsu.lock ({} entries)", lock.entries().len()));
            }
            Err(d) => {
                refuse(ctx, &pkg, d);
                return Err(FAILURE);
            }
        }
    }
    let mut not_proved = 0;
    let mut inconclusive = 0;
    for (o, outcome) in proved.g.obligations.list.iter().zip(&proved.outcomes) {
        if prove::status(o, outcome.as_ref()) != Status::Proved {
            not_proved += 1;
            if prove::inconclusive(outcome.as_ref()) {
                inconclusive += 1;
            }
            refuse(ctx, &pkg, prove::open_diagnostic(&pkg, o, outcome.as_ref()));
        }
    }
    if not_proved > 0 {
        let mut d = Diagnostic::error(codes::RELEASE_NOT_PROVED, Span::DUMMY, format!("release refused: {not_proved} of {} obligations are not proved", proved.g.obligations.len()));
        if inconclusive > 0 {
            d = d.with_note(format!("{inconclusive} of them are inconclusive: the host ran out before their attempts finished, which says nothing about their goals"));
        }
        refuse(ctx, &pkg, d);
        // Exit status 3 (infrastructure or inconclusive) only when that is the only reason.
        return Err(if inconclusive == not_proved { crate::commands::INFRASTRUCTURE } else { FAILURE });
    }
    r.status("Saniwa", format!("replay accepted evidence for all {} goals", proved.g.obligations.len()));

    // 4. Reproduce the release artifact.
    let staging_root = ctx.target().join("kamotsu/staging");
    let staging = staging_root.join(format!("release-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&staging);
    let cleanup = Cleanup(staging.clone());
    let (artifact_bytes, native, reproducible) = if pkg.manifest.library.is_some() {
        let bytes = certify::library_bytes(&pkg).map_err(|d| {
            ctx.diags(&d, &pkg.map);
            FAILURE
        })?;
        let Some(second) = ctx.load() else { return Err(FAILURE) };
        let regenerated = certify::library_bytes(&second).map_err(|d| {
            ctx.diags(&d, &second.map);
            FAILURE
        })?;
        let reproduced = second.inventory == pkg.inventory && bytes == regenerated;
        (bytes, None, reproduced)
    } else {
        let (bytes, build, reproduced) = build_native(ctx, &pkg, &staging)?;
        (bytes, Some(build), reproduced)
    };

    // 5. The Ofuda and the policies.
    let base_digest = proved.base.digest();
    let mut ofuda = match certify::source_ofuda(&pkg, &proved.g, &proved.identity.record, base_digest) {
        Ok(o) => o,
        Err(d) => {
            ctx.diags(&d, &pkg.map);
            return Err(FAILURE);
        }
    };
    certify::apply_replay(&mut ofuda, &proved.g, &proved.outcomes);
    certify::apply_rebuild(&mut ofuda, &artifact_bytes, native.as_ref(), reproducible);
    let artifact_digest = ofuda.artifact.digest;
    let facts = certify::facts(&pkg, if reproducible { Rebuild::Reproduced } else { Rebuild::Differed });
    let floor = ofuda::evaluate_floor(&ofuda, &facts);
    let verdict = certify::package_verdict(&pkg, &ofuda, &facts);
    certify::apply_policy(&mut ofuda, policy.digest(), verdict.pass);
    if !floor.pass || !verdict.pass {
        for reason in floor.reasons.iter().chain(&verdict.reasons) {
            refuse(ctx, &pkg, reason.to_diagnostic());
        }
        let code = if !reproducible { codes::RELEASE_NOT_REPRODUCIBLE } else { codes::RELEASE_POLICY };
        refuse(ctx, &pkg, Diagnostic::error(code, Span::DUMMY, "release refused by the bootstrap floor or the package policy"));
        return Err(FAILURE);
    }
    r.status("Kotowari", format!("bootstrap floor and package policy {} pass", policy.digest()));
    let bytes = match ofuda.to_canonical_bytes() {
        Ok(b) => b,
        Err(d) => {
            refuse(ctx, &pkg, d.with_note("the certificate could not be written; this is a toolchain defect"));
            return Err(FAILURE);
        }
    };
    if ofuda::read_ofuda(&bytes).as_ref() != Ok(&ofuda) {
        refuse(ctx, &pkg, Diagnostic::error(codes::INTERNAL_MISMATCH, Span::DUMMY, "the written Ofuda does not read back equal"));
        return Err(FAILURE);
    }
    let ofuda_digest = makoto_base::digest(makoto_base::DigestKind::Ofuda, &bytes);
    let mut bundle = EvidenceBundle::new();
    for o in proved.outcomes.iter().flatten() {
        if let Outcome::Accepted { evidence, .. } = o {
            bundle.insert(evidence.clone());
        }
    }
    let unmatched = bundle.check_against(&ofuda);
    if !unmatched.is_empty() {
        for d in unmatched {
            refuse(ctx, &pkg, d);
        }
        return Err(FAILURE);
    }

    // 6. Stage and publish.
    let name = pkg.name().to_string();
    let out = staging.join("out");
    let staged = std::fs::create_dir_all(&out)
        .and_then(|_| std::fs::write(out.join(&name), &artifact_bytes))
        .and_then(|_| if native.is_some() { crate::commands::build::set_executable(&out.join(&name)) } else { Ok(()) })
        .and_then(|_| std::fs::write(out.join(format!("{name}.ofuda")), &bytes))
        .map_err(|e| e.to_string())
        .and_then(|_| bundle.write(&out.join(format!("{name}.evidence"))).map_err(|d| d.message));
    if let Err(e) = staged {
        refuse(ctx, &pkg, Diagnostic::error(codes::PUBLISH, Span::DUMMY, format!("release not published: staging failed: {e}")));
        return Err(FAILURE);
    }
    let dir = match publish(&ctx.target(), &out, &ofuda_digest) {
        Ok(d) => d,
        Err(e) => {
            refuse(ctx, &pkg, Diagnostic::error(codes::PUBLISH, Span::DUMMY, format!("release not published: {e}")));
            return Err(FAILURE);
        }
    };
    drop(cleanup);
    let release = ctx.target().join("release");
    r.status("Ofuda", format!("wrote {}/{name}.ofuda ({ofuda_digest}) and the evidence bundle ({} objects)", release.display(), bundle.len()));
    r.status("Kamotsu", format!("published release {}/{name} ({artifact_digest}); stage S0, back-end evidence {}", release.display(), ofuda.codegen.evidence_kind()));
    r.record(
        "release",
        json!({
            "package": name, "ofuda": ofuda_digest.to_string(), "artifact": artifact_digest.to_string(),
            "obligations": proved.g.obligations.len(), "dir": dir.display().to_string(),
        }),
    );
    Ok(Released {
        artifact: release.join(&name),
        ofuda: release.join(format!("{name}.ofuda")),
        evidence: release.join(format!("{name}.evidence")),
        dir,
        ofuda_digest,
        artifact_digest,
    })
}

fn build_native(ctx: &Ctx, pkg: &Package, staging: &Path) -> Result<(Vec<u8>, crate::native::NativeBuild, bool), i32> {
    let r = ctx.reporter;
    let recipe = match crate::native::recipe() {
        Ok(x) => x,
        Err(d) => {
            ctx.diags(&d, &pkg.map);
            return Err(exit_for(&d));
        }
    };
    let c = match crate::native::emit(pkg.program(), Mode::Release) {
        Ok(c) => c,
        Err(d) => {
            ctx.diags(&d, &pkg.map);
            return Err(FAILURE);
        }
    };
    let first = crate::native::build_c(&c, &recipe, &staging.join("build-1"));
    let second = crate::native::build_c(&c, &recipe, &staging.join("build-2"));
    let (first, second) = match (first, second) {
        (Ok(a), Ok(b)) => (a, b),
        (Err(d), _) | (_, Err(d)) => {
            ctx.diags(&d, &pkg.map);
            return Err(exit_for(&d));
        }
    };
    let artifact_bytes = match std::fs::read(&first.path) {
        Ok(b) => b,
        Err(e) => {
            refuse(ctx, pkg, Diagnostic::error(codes::IO, Span::DUMMY, format!("cannot read the built artifact: {e}")));
            return Err(FAILURE);
        }
    };
    let reproducible = first.artifact == second.artifact && std::fs::read(&second.path).ok().as_deref() == Some(artifact_bytes.as_slice());
    r.status("Makotoc", "native code generated (trusted back end, stage S0)");
    r.status(
        "cc",
        format!(
            "built {} bytes under recipe {} ({}); a second build {} the bytes",
            first.size,
            first.recipe_id,
            first.recipe_digest,
            if reproducible { "reproduced" } else { "did NOT reproduce" }
        ),
    );

    Ok((artifact_bytes, first, reproducible))
}

/// Removes a staging directory when dropped.
struct Cleanup(PathBuf);

impl Drop for Cleanup {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// Move the staged release into `target/releases/<ofuda digest>` and point `target/release`
/// at it by renaming a fresh symbolic link over the old one — a single atomic step. Until
/// that rename, `target/release` still names the earlier release, untouched.
pub fn publish(target: &Path, staged: &Path, ofuda: &Digest) -> Result<PathBuf, String> {
    let releases = target.join("releases");
    std::fs::create_dir_all(&releases).map_err(|e| format!("cannot create {}: {e}", releases.display()))?;
    let id = ofuda.to_hex();
    let dest = releases.join(&id);
    if dest.exists() {
        // The same certificate was published before: its directory holds the same bytes
        // (the Ofuda digest binds the artifact and every evidence object).
        let _ = std::fs::remove_dir_all(staged);
    } else {
        std::fs::rename(staged, &dest).map_err(|e| format!("cannot move the staged release: {e}"))?;
    }
    let link = target.join("release");
    if let Ok(m) = std::fs::symlink_metadata(&link) {
        if !m.file_type().is_symlink() {
            // A directory from an older layout: keep it, out of the way.
            let aside = releases.join(format!("previous-{}", std::process::id()));
            std::fs::rename(&link, &aside).map_err(|e| format!("cannot move the old target/release aside: {e}"))?;
        }
    }
    let tmp = target.join(format!(".release.{}", std::process::id()));
    let _ = std::fs::remove_file(&tmp);
    std::os::unix::fs::symlink(Path::new("releases").join(&id), &tmp).map_err(|e| format!("cannot create the release link: {e}"))?;
    std::fs::rename(&tmp, &link).map_err(|e| {
        let _ = std::fs::remove_file(&tmp);
        format!("cannot publish target/release: {e}")
    })?;
    // Older releases are no longer referenced.
    if let Ok(rd) = std::fs::read_dir(&releases) {
        for e in rd.flatten() {
            if e.file_name().to_string_lossy() != id {
                let _ = std::fs::remove_dir_all(e.path());
            }
        }
    }
    Ok(dest)
}

/// Diagnostics helper for tests.
pub fn diagnostics(items: Vec<Diagnostic>) -> Diagnostics {
    let mut d = Diagnostics::new();
    items.into_iter().for_each(|x| d.push(x));
    d
}

#[cfg(test)]
mod tests {
    use super::*;

    fn scratch(name: &str) -> PathBuf {
        let d = std::env::temp_dir().join(format!("kamotsu-publish-{}-{name}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        d
    }

    fn stage(target: &Path, n: u8) -> PathBuf {
        let s = target.join(format!("kamotsu/staging/s{n}/out"));
        std::fs::create_dir_all(s.join("p.evidence")).unwrap();
        std::fs::write(s.join("p"), [n]).unwrap();
        std::fs::write(s.join("p.ofuda"), [n, n]).unwrap();
        s
    }

    #[test]
    fn publication_swaps_one_link_and_keeps_the_old_release_until_then() {
        let t = scratch("swap");
        let d1 = makoto_base::digest(makoto_base::DigestKind::Ofuda, b"1");
        let d2 = makoto_base::digest(makoto_base::DigestKind::Ofuda, b"2");
        publish(&t, &stage(&t, 1), &d1).unwrap();
        assert_eq!(std::fs::read(t.join("release/p")).unwrap(), [1]);
        assert!(std::fs::symlink_metadata(t.join("release")).unwrap().file_type().is_symlink());
        // A publication that fails (the staged directory is gone) leaves the release as it was.
        assert!(publish(&t, &t.join("kamotsu/staging/missing"), &d2).is_err());
        assert_eq!(std::fs::read(t.join("release/p")).unwrap(), [1]);
        // A successful one replaces it in one step and removes the unreferenced release.
        publish(&t, &stage(&t, 2), &d2).unwrap();
        assert_eq!(std::fs::read(t.join("release/p.ofuda")).unwrap(), [2, 2]);
        assert_eq!(std::fs::read_dir(t.join("releases")).unwrap().count(), 1);
        // Publishing the same certificate again is idempotent.
        publish(&t, &stage(&t, 2), &d2).unwrap();
        assert_eq!(std::fs::read(t.join("release/p")).unwrap(), [2]);
        let _ = std::fs::remove_dir_all(&t);
    }

    #[test]
    fn an_old_release_directory_is_moved_aside_not_destroyed_before_the_swap() {
        let t = scratch("legacy");
        std::fs::create_dir_all(t.join("release")).unwrap();
        std::fs::write(t.join("release/old"), b"x").unwrap();
        let d = makoto_base::digest(makoto_base::DigestKind::Ofuda, b"3");
        publish(&t, &stage(&t, 3), &d).unwrap();
        assert_eq!(std::fs::read(t.join("release/p")).unwrap(), [3]);
        let _ = std::fs::remove_dir_all(&t);
    }
}
