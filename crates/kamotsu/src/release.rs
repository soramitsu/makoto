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
//! The loaded source lock decides the certificate version (§6.2): none is version 1, a
//! fully pinned lock version 2, which also stages and checks the `<name>.sources/` sidecar,
//! and the format 3 lock of an editable root version 3, which has no sidecar.
//!
//! A divergent generation refuses publication and preserves the published tree and link.
//! A successful switch retains the previous generation. A release leaves source files
//! as they are. An accepted stale script keeps its header until `kamotsu prove` updates it.

use crate::certify;
use crate::codes;
use crate::compiler::{self, VerifiedPackage};
use crate::commands::prove::{intended_lock, lock_entries, previous_lock, Proved};
use crate::commands::{exit_for, write_atomic, Ctx, FAILURE, SUCCESS};
use crate::history::{Execution, Step};
use crate::native::artifact;
use crate::package::Package;
use crate::proof_profile::Profile;
use crate::prove::{Outcome, Plan, ProveOptions};
use makoto_base::{Diagnostic, Diagnostics, Digest, FileId, Span};
use makoto_cgen::Mode;
use ofuda::ofuda::SourceMode;
use ofuda::{EvidenceBundle, Lock, Rebuild};
use serde_json::json;
#[cfg(unix)]
use std::collections::BTreeMap;
use std::fs;
use std::io::Write;
#[cfg(unix)]
use std::io::{self, Read};
#[cfg(unix)]
use std::os::unix::ffi::OsStrExt;
#[cfg(unix)]
use std::os::unix::fs::{DirBuilderExt, MetadataExt, PermissionsExt};
use std::path::{Path, PathBuf};

/// [0.2] `runtime.components` of a 0.2 binary's certificate (ch. 05 §11.5): the measured
/// runtime inputs of the recipe the artifact links, ascending by id. A verifier regenerates
/// them from its own recipe at step 4.
///
/// Source replay uses the embedded runtime digests and, for a static provider,
/// remeasures the local files. The native rebuild occurs at step 7.
pub(crate) fn runtime_components(pkg: &Package) -> Result<Vec<ofuda::ofuda::RuntimeComponent>, Diagnostics> {
    let needs = makoto_cgen::HostNeeds::of_program(pkg.program());
    if !needs.runtime() {
        return Ok(Vec::new());
    }
    if needs != makoto_cgen::HostNeeds::thread() {
        if cfg!(windows) {
            return Ok(crate::native::host_libraries(needs)?.runtime_components().into_iter()
                .map(|(id, digest)| ofuda::ofuda::RuntimeComponent { id: id.into(), digest }).collect());
        }
        if needs.within_unix_provider() {
            return Ok(crate::native::provider_components(needs)?.into_iter()
                .map(|(id, digest)| ofuda::ofuda::RuntimeComponent { id: id.into(), digest }).collect());
        }
        return Err(crate::prove::one(codes::NATIVE_UNAVAILABLE, "the services release recipe excludes the external archive of BLS signing"));
    }
    Ok(makoto_cgen::HostLibraries::embedded_runtime_components().into_iter()
        .map(|(id, digest)| ofuda::ofuda::RuntimeComponent { id: id.into(), digest }).collect())
}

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

#[cfg(windows)]
mod windows;
#[cfg(windows)]
use windows::{open_stage, publish_release};
#[cfg(windows)]
pub(crate) use windows::lock_file;

pub fn run(ctx: &Ctx, locked: bool) -> i32 {
    run_with_profile(ctx, locked, None)
}

pub fn run_with_profile(ctx: &Ctx, locked: bool, requested: Option<Profile>) -> i32 {
    run_with_report(ctx, locked, requested, false)
}

pub fn run_with_report(ctx: &Ctx, locked: bool, requested: Option<Profile>, explain_performance: bool) -> i32 {
    match release_with_profile(ctx, locked, None, requested, explain_performance) {
        Ok(_) => SUCCESS,
        Err(code) => code,
    }
}

fn refuse(ctx: &Ctx, pkg: &Package, d: Diagnostic) {
    ctx.reporter.diagnostic(&d, &pkg.map);
}

/// Build a release; on failure the exit status (after every reason has been reported).
pub fn release(ctx: &Ctx, options: &ReleaseOptions) -> Result<Released, i32> {
    release_with_profile(ctx, options.locked, Some(&options.prove), None, false)
}

fn release_with_profile(
    ctx: &Ctx, locked: bool, options: Option<&ProveOptions>, requested: Option<Profile>, explain_performance: bool,
) -> Result<Released, i32> {
    Execution::record(ctx, true, |history| build_release(ctx, locked, options, requested, history, explain_performance))
}

fn build_release(
    ctx: &Ctx, locked: bool, options: Option<&ProveOptions>, requested: Option<Profile>, history: &mut Execution, explain_performance: bool,
) -> Result<Released, i32> {
    let r = ctx.reporter;
    let Some(pkg) = history.load(ctx, requested, locked) else { return Err(FAILURE) };
    r.status("Kamotsu", format!("building {} {} (release{})", pkg.name(), pkg.manifest.version, if locked { ", locked" } else { "" }));
    let policy = pkg.policy();

    // 1. Requirements no bootstrap certificate can satisfy, and the ledger.
    let external = match ctx.request.release_policy.as_deref().map(crate::verify::read_policy).transpose() {
        Ok(p) => p,
        Err((map, ds)) => {
            ctx.diags(&ds, &map);
            return Err(FAILURE);
        }
    };
    let signed = crate::review::verify(ctx, &pkg, external.as_ref())
        .map_err(|d| { refuse(ctx, &pkg, d); FAILURE })?;
    let mut statics = policy.static_refusals();
    if let Some(p) = &external {
        statics.extend(p.static_refusals());
    }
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
    let profile = Profile::for_package(&pkg, requested);
    let compiler_options = ProveOptions {
        replay_produced: true,
        ..options.cloned().unwrap_or_else(|| ProveOptions::for_profile(&ctx.root, profile))
    };
    history.enter(Step::Goals);
    let g = match profile.generate(&pkg) {
        Ok(g) => g,
        Err(d) => {
            ctx.diags(&d, &pkg.map);
            return Err(FAILURE);
        }
    };
    r.status("Ukehi", format!("generated {} obligations and their goals (definitions {})", g.obligations.len(), g.bundle.definitions_digest));
    if let Err(diagnostics) = compiler::check_ledger(&g) {
        ctx.diags(&diagnostics, &pkg.map);
        refuse(
            ctx,
            &pkg,
            Diagnostic::error(codes::RELEASE_LEDGER, Span::DUMMY, format!("release refused: the assumption ledger has {} entries; a release requires it to be empty, used or not", g.obligations.ledger.len())),
        );
        return Err(FAILURE);
    }

    // 2. The identity and, with --locked, the lock.
    let identity = match profile.identity(&g) {
        Ok(i) => i,
        Err(d) => {
            ctx.diags(&d, &pkg.map);
            return Err(exit_for(&d));
        }
    };
    let plans = profile.plans(&pkg, &g);
    for p in plans.iter().filter(|p| p.stale.is_some()) {
        r.diagnostic(
            &Diagnostic::warning(codes::STALE_SCRIPT, Span::DUMMY, format!("the script for `{}` is stale; it is retried against the regenerated goal (a release never rewrites sources; `kamotsu prove` updates the header)", p.id)),
            &pkg.map,
        );
    }
    if locked {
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
    let base = match profile.prepare(&ctx.target().join("kamotsu/base"), &g, &identity.kernel.build, false, pkg.program()) {
        Ok(b) => b,
        Err(d) => {
            ctx.diags(&d, &pkg.map);
            return Err(exit_for(&d));
        }
    };
    history.base(base.digest());
    history.enter(Step::Search);
    r.status("Saniwa", format!("prepared {} replay base {}", identity.saniwa_profile, base.digest()));
    r.status("Producer", format!("producing evidence for {} goals ({} at a time)", plans.len(), compiler_options.jobs));
    let progress = |p: &Plan, o: &Outcome| match o {
        Outcome::Accepted { axioms, cached, .. } => r.status(
            "Saniwa",
            format!("accepted {}{} (axioms: {})", p.id, if *cached { " (cached evidence, replayed)" } else { "" }, if axioms.is_empty() { "none".into() } else { axioms.iter().cloned().collect::<Vec<_>>().join(", ") }),
        ),
        Outcome::Open { reason, diagnostic } => r.status("Saniwa", format!("no accepted evidence for {}: {} [{}]", p.id, reason.as_str(), diagnostic.code)),
    };
    if profile == Profile::Lean {
        history.lean_attempt();
    }
    let (outcomes, witness_run) = base.attempt(&g, &plans, &|_| true, &compiler_options, &progress);
    if let Some(run) = &witness_run {
        run.report(r, pkg.name());
        history.witnesses(run);
    }
    // Lean ran for the last time in this release. A release that passed --expect-plan
    // now requires the installation to still be the approved kernel, before the lock is
    // written and before anything is compiled or published.
    if profile == Profile::Lean {
        if let Err(drift) = crate::approval::kernel_after_proofs(ctx, &identity, &base) {
            ctx.diags(&drift, &pkg.map);
            return Err(FAILURE);
        }
    }
    history.enter(Step::Replay);
    let proved = Proved { g, identity, base_digest: base.digest(), plans, outcomes };
    let admission = compiler::admit(&pkg, &proved.g, &proved.outcomes, r.goal_hints(profile.name_for(&proved.g)));
    if admission.is_ok() {
        let reasons = certify::source_specification_reasons(&pkg, &proved.g);
        if !reasons.is_empty() {
            for reason in reasons {
                refuse(ctx, &pkg, reason.to_diagnostic());
            }
            refuse(ctx, &pkg, Diagnostic::error(codes::RELEASE_POLICY, Span::DUMMY, "release refused: the source specification policy did not pass"));
            return Err(FAILURE);
        }
    }
    // Only an unsuccessful, unlocked attempt can retain an older proof.
    // A locked release already checked its snapshot before replay.
    let previous = if !locked && admission.is_err() {
        previous_lock(&pkg).and_then(Result::ok)
    } else {
        None
    };
    // A change between two native profiles can change the canonical assertion
    // goals. Preserve the previous lock until the new proof run succeeds.
    let migrating = !locked && admission.is_err() && (
        previous.as_ref().is_some_and(|lock| lock.toolchain.saniwa_profile != proved.identity.saniwa_profile)
        || (requested.is_some() && profile != Profile::for_package(&pkg, None))
    );
    if !locked && !migrating {
        // An inconclusive attempt keeps what the lock on disk recorded (`lock_entries`).
        match Lock::new(proved.identity.clone(), lock_entries(&proved, None, previous.as_ref())) {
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
    let verified = match admission {
        Ok(verified) => verified,
        Err(open) => {
            ctx.diags(&open.diagnostics, &pkg.map);
            let mut diagnostic = Diagnostic::error(codes::RELEASE_NOT_PROVED, Span::DUMMY,
                format!("release refused: {} of {} obligations are not proved", open.count, proved.g.obligations.len()));
            if open.inconclusive > 0 {
                diagnostic = diagnostic.with_note(format!("{} of them are inconclusive: the host ran out before their attempts finished, which says nothing about their goals", open.inconclusive));
            }
            refuse(ctx, &pkg, diagnostic);
            return Err(open.exit_status());
        }
    };
    let obligation_count = proved.g.obligations.len();
    r.status("Saniwa", format!("{} replay accepted evidence for all {obligation_count} goals", profile.name_for(&proved.g)));
    drop(proved.plans);

    // 4. Reproduce the release artifact.
    history.enter(Step::Native);
    let work = crate::native::WorkDir::create(&ctx.target().join("kamotsu/staging")).map_err(|e| {
        refuse(ctx, &pkg, Diagnostic::error(codes::PUBLISH, Span::DUMMY, format!("cannot stage release: {e}")));
        FAILURE
    })?;
    let staging = work.path();
    let (artifact_bytes, native, reproducible) = if pkg.manifest.library.is_some() {
        let bytes = certify::library_bytes(verified.package()).map_err(|d| {
            ctx.diags(&d, &pkg.map);
            FAILURE
        })?;
        let Some(second) = ctx.load() else { return Err(FAILURE) };
        let regenerated = certify::library_bytes(&second).map_err(|d| {
            ctx.diags(&d, &second.map);
            FAILURE
        })?;
        let reproduced = second.source_lock == pkg.source_lock && second.inventory == pkg.inventory && bytes == regenerated;
        (bytes, None, reproduced)
    } else {
        let (bytes, build, reproduced) = build_native(ctx, &verified, staging, history)?;
        (bytes, Some(build), reproduced)
    };

    // 5. The Ofuda and the policies.
    history.enter(Step::Policy);
    let base_digest = proved.base_digest;
    let library_core = pkg.manifest.library.is_some().then_some(artifact_bytes.as_slice());
    let mut ofuda = match certify::source_ofuda_with_core(&pkg, &proved.g, &proved.identity, base_digest, library_core) {
        Ok(o) => o,
        Err(d) => {
            ctx.diags(&d, &pkg.map);
            return Err(FAILURE);
        }
    };
    certify::apply_replay(&mut ofuda, &proved.g, &proved.outcomes);
    drop(proved.g);
    certify::apply_rebuild(&mut ofuda, &artifact_bytes, native.as_ref(), reproducible);
    if native.as_ref().is_some_and(|build| build.artifact != ofuda.artifact.digest) {
        refuse(ctx, &pkg, Diagnostic::error(codes::INTERNAL_MISMATCH, Span::DUMMY, "the native artifact changed after the backend measured it"));
        return Err(FAILURE);
    }
    let artifact_digest = ofuda.artifact.digest;
    let facts = certify::facts(&pkg, if reproducible { Rebuild::Reproduced } else { Rebuild::Differed });
    let floor = ofuda::evaluate_floor(&ofuda, &facts);
    let reviewed = ofuda::policy::Reviewed::new(&ofuda, &facts, &signed);
    let verdict = certify::reviewed_package_verdict(&pkg, &reviewed);
    if let Some(p) = &external {
        let requested = reviewed.evaluate(p);
        if !requested.pass {
            for reason in requested.reasons { refuse(ctx, &pkg, reason.to_diagnostic()); }
            refuse(ctx, &pkg, Diagnostic::error(codes::RELEASE_POLICY, Span::DUMMY, "release refused by the external verifier policy"));
            return Err(FAILURE);
        }
    }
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
    for o in proved.outcomes.into_iter().flatten() {
        if let Outcome::Accepted { evidence, .. } = o {
            bundle.insert(evidence);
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
    history.enter(Step::Publish);
    let name = pkg.name().to_string();
    let filename = if native.as_ref().is_some_and(|build| build.target.is_windows()) {
        format!("{name}.exe")
    } else {
        name.clone()
    };
    #[cfg(windows)]
    crate::windows_fs::check_component(&name).map_err(|e| {
        refuse(ctx, &pkg, Diagnostic::error(codes::PUBLISH, Span::DUMMY, format!("invalid release filename: {e}")));
        FAILURE
    })?;
    let out = staging.join("out");
    // The publisher keeps a handle to the exclusively created stage root. On
    // Unix it is owner-private until the publisher applies the release modes.
    #[cfg(unix)]
    let created = fs::DirBuilder::new().mode(0o700).create(&out);
    #[cfg(windows)]
    let created = fs::create_dir(&out);
    let root = match created.and_then(|()| open_stage(&out)) {
        Ok(root) => root,
        Err(e) => {
            refuse(ctx, &pkg, Diagnostic::error(codes::PUBLISH, Span::DUMMY, format!("release not published: staging failed: {e}")));
            return Err(FAILURE);
        }
    };
    #[cfg(windows)]
    let write_guard = crate::windows_fs::Directory::open(&out).map_err(|e| {
        refuse(ctx, &pkg, Diagnostic::error(codes::PUBLISH, Span::DUMMY, format!("cannot pin staging directory: {e}")));
        FAILURE
    })?;
    let staged = fs::File::create_new(out.join(&filename)).and_then(|mut f| f.write_all(&artifact_bytes))
        .and_then(|_| if native.is_some() { crate::commands::build::set_executable(&out.join(&filename)) } else { Ok(()) })
        .and_then(|_| fs::File::create_new(out.join(format!("{name}.ofuda"))).and_then(|mut f| f.write_all(&bytes)))
        .map_err(|e| e.to_string())
        .and_then(|_| bundle.write(&out.join(format!("{name}.evidence"))).map_err(|d| d.message));
    if let Err(e) = staged {
        refuse(ctx, &pkg, Diagnostic::error(codes::PUBLISH, Span::DUMMY, format!("release not published: staging failed: {e}")));
        return Err(FAILURE);
    }
    // A pinned root ships its sources. An editable root's are directories, verified in place.
    if let Some(lock) = pkg.source_lock.as_ref().filter(|lock| !lock.is_editable()) {
        if let Err(e) = crate::sources::bundle::write(lock, &crate::sources::store(&ctx.root), &out.join(format!("{name}.sources"))) {
            refuse(ctx, &pkg, Diagnostic::error(codes::PUBLISH, Span::DUMMY, format!("could not stage pinned release sources: {e}")));
            return Err(FAILURE);
        }
    }
    let pinned = match ofuda.sources.mode {
        SourceMode::Pinned(digest) => Some((name.as_str(), digest)),
        SourceMode::Editable | SourceMode::EditableRegistry(_) => None,
    };
    #[cfg(windows)]
    drop(write_guard);
    let dir = match publish_release(&ctx.target(), &out, &ofuda_digest, pinned, Some(&root)) {
        Ok(dir) => dir,
        Err(error) => {
            if let PublishError::Divergent { generation, path, difference } = &error {
                let (display, path_hex) = display_path(path);
                let mut record = json!({
                    "package": name, "ofuda": ofuda_digest, "generation": generation.display().to_string(), "path": display,
                    "difference": match difference { Difference::Content => "content", #[cfg(unix)] Difference::Permissions => "permissions" },
                });
                if let Some(hex) = path_hex {
                    record["path_hex"] = json!(hex);
                }
                r.record("release-divergent", record);
            }
            refuse(ctx, &pkg, Diagnostic::error(codes::PUBLISH, Span::DUMMY, error.to_string()));
            return Err(FAILURE);
        }
    };
    let current = ctx.target().join("release");
    #[cfg(unix)]
    let release = &current;
    #[cfg(windows)]
    let release = &dir;
    r.status("Ofuda", format!("wrote {}/{name}.ofuda ({ofuda_digest}) and the evidence bundle ({} objects)", release.display(), bundle.len()));
    match ofuda.sources.mode {
        SourceMode::Editable => {}
        SourceMode::Pinned(lock) => r.status("Ofuda", format!("version 2 binds source lock {lock}; {name}.sources ships the pinned sources")),
        SourceMode::EditableRegistry(lock) => r.status("Ofuda", format!(
            "version 3 binds source lock {lock}; verify it in place in {}, with its Kamotsu.sources.lock and objects/", ctx.root.display(),
        )),
    }
    r.status("Kamotsu", format!("published release {}/{filename} ({artifact_digest}) from generation {}; stage S0, back-end evidence {}", release.display(), dir.display(), ofuda.codegen.evidence_kind()));
    r.services_assurance(&ofuda, pkg.program());
    let mut record = json!({
        "reviewed": !signed.is_empty(), "package": name, "ofuda": ofuda_digest.to_string(), "artifact": artifact_digest.to_string(),
        "obligations": obligation_count, "dir": dir.display().to_string(),
        "link": current.display().to_string(), "generation": dir.display().to_string(),
    });
    if let Some(lock) = ofuda.sources.mode.lock() {
        record["source_lock"] = json!(lock.to_string());
    }
    if explain_performance {
        crate::commands::performance::report(ctx, &verified, Mode::Release, native.as_ref().map(|n| (n.generated_c, staging)));
    }
    r.record("release", record);
    Ok(Released {
        artifact: release.join(&filename),
        ofuda: release.join(format!("{name}.ofuda")),
        evidence: release.join(format!("{name}.evidence")),
        dir,
        ofuda_digest,
        artifact_digest,
    })
}

fn build_native(ctx: &Ctx, verified: &VerifiedPackage<'_>, staging: &Path, history: &mut Execution) -> Result<(Vec<u8>, crate::native::NativeBuild, bool), i32> {
    let r = ctx.reporter;
    let pkg = verified.package();
    let recipe = match crate::native::recipe().and_then(|base| crate::native::release_recipe(verified, base)) {
        Ok(x) => x,
        Err(d) => {
            ctx.diags(&d, &pkg.map);
            return Err(exit_for(&d));
        }
    };
    history.recipe(&recipe);
    let c = match crate::native::emit(verified, Mode::Release, Some(recipe.target())) {
        Ok(c) => c,
        Err(d) => {
            ctx.diags(&d, &pkg.map);
            return Err(FAILURE);
        }
    };
    history.generated_c(makoto_cgen::generated_c_digest(&c));
    let first = crate::native::build_c(&c, &recipe, &staging.join("build-1"));
    let second = crate::native::build_c(&c, &recipe, &staging.join("build-2"));
    let (first, second) = match (first, second) {
        (Ok(a), Ok(b)) => (a, b),
        (Err(d), _) | (_, Err(d)) => {
            ctx.diags(&d, &pkg.map);
            return Err(exit_for(&d));
        }
    };
    let artifact_bytes = match artifact::read_built(&first.path, first.size) {
        Ok(b) => b,
        Err(e) => {
            refuse(ctx, pkg, Diagnostic::error(codes::IO, Span::DUMMY, format!("cannot read the built artifact: {e}")));
            return Err(FAILURE);
        }
    };
    let reproducible = first.artifact == second.artifact && first.size == second.size
        && matches!(artifact::open(&second.path).and_then(|file| artifact::difference(file, &artifact_bytes)), Ok(None));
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

/// Install or reuse the checked generation and switch the public release link.
pub fn publish(target: &Path, staged: &Path, ofuda: &Digest) -> Result<PathBuf, String> {
    publish_release(target, staged, ofuda, None, None).map_err(|e| e.to_string())
}

/// A damaged directory can contain Unix filenames that JSON strings cannot represent.
fn display_path(path: &Path) -> (String, Option<String>) {
    if let Some(path) = path.to_str() {
        return (path.to_owned(), None);
    }
    let bytes = path.as_os_str().as_encoded_bytes();
    let hex = bytes.iter().map(|byte| format!("{byte:02x}")).collect();
    (bytes.escape_ascii().to_string(), Some(hex))
}

/// Keep relative paths (including empty directories) and lstat each entry so
/// symlinks in a damaged generation are compared without following them.
#[cfg(unix)]
fn generation_entries(root: &Path) -> Result<BTreeMap<PathBuf, fs::Metadata>, (PathBuf, io::Error)> {
    let mut entries = BTreeMap::new();
    let mut pending = vec![root.to_owned()];
    while let Some(path) = pending.pop() {
        let relative = path.strip_prefix(root).expect("walk started at root");
        let at_path = |e| (relative.to_owned(), e);
        let meta = fs::symlink_metadata(&path).map_err(at_path)?;
        if meta.is_dir() {
            for entry in fs::read_dir(&path).map_err(at_path)? {
                pending.push(entry.map_err(at_path)?.path());
            }
        }
        entries.insert(relative.to_owned(), meta);
    }
    Ok(entries)
}

/// Whether two files hold the same bytes. A file that cannot be opened or read has
/// unknown bytes: that is an error naming the file, never a difference. Only an existing
/// file that is gone or shorter differs.
#[cfg(unix)]
fn same_bytes(staged: &Path, existing: &Path) -> io::Result<bool> {
    let at = |path: &Path, e: io::Error| io::Error::new(e.kind(), format!("{}: {e}", path.display()));
    let mut staged_file = artifact::open(staged).map_err(|e| at(staged, e))?;
    let mut existing_file = match artifact::open(existing) {
        Ok(file) => file,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(false),
        Err(e) => return Err(at(existing, e)),
    };
    let (mut a, mut b) = ([0; 8192], [0; 8192]);
    loop {
        let n = staged_file.read(&mut a).map_err(|e| at(staged, e))?;
        if n == 0 {
            return match existing_file.read(&mut b[..1]) {
                Ok(extra) => Ok(extra == 0),
                Err(e) => Err(at(existing, e)),
            };
        }
        match existing_file.read_exact(&mut b[..n]) {
            Ok(()) if a[..n] == b[..n] => {}
            Ok(()) => return Ok(false),
            Err(e) if e.kind() == io::ErrorKind::UnexpectedEof => return Ok(false),
            Err(e) => return Err(at(existing, e)),
        }
    }
}

/// How the first differing entry of an existing generation differs from the staged one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Difference {
    /// A missing or extra entry, another entry type, or other bytes.
    Content,
    /// The same entry with the same bytes and other execute or search bits.
    #[cfg(unix)]
    Permissions,
}

#[cfg(unix)]
fn first_difference(staged: &Path, existing: &Path, expected: &BTreeMap<PathBuf, fs::Metadata>) -> io::Result<Option<(PathBuf, Difference)>> {
    // An existing entry that cannot be inspected (another owner's 0700 directory, an
    // I/O error) is reported as that error. Its bytes are unknown, so it is not called a
    // generation that holds other bytes. Only an entry that is gone differs.
    let actual = match generation_entries(existing) {
        Ok(actual) => actual,
        Err((path, e)) if e.kind() == io::ErrorKind::NotFound => return Ok(Some((path, Difference::Content))),
        Err((path, e)) => return Err(io::Error::new(e.kind(), format!("{}: {e}", existing.join(path).display()))),
    };
    // The inventories are already sorted. At the first unequal key, the
    // smaller path is the first missing or extra entry in their union.
    let mut actual = actual.into_iter();
    for (path, a) in expected {
        let Some((other, b)) = actual.next() else {
            return Ok(Some((path.clone(), Difference::Content)));
        };
        if path != &other {
            return Ok(Some((path.min(&other).clone(), Difference::Content)));
        }
        if a.file_type() != b.file_type()
            || (!a.is_dir() && (a.len() != b.len() || !same_bytes(&staged.join(path), &existing.join(path))?))
        {
            return Ok(Some((other, Difference::Content)));
        }
        if (a.permissions().mode() ^ b.permissions().mode()) & 0o111 != 0 {
            return Ok(Some((other, Difference::Permissions)));
        }
    }
    Ok(actual.next().map(|(path, _)| (path, Difference::Content)))
}

/// The permission bits of a published entry. They follow from the entry alone, so the
/// umask of the publishing process never reaches a generation: directories and
/// executable files are 0755 and every other file is 0644.
#[cfg(unix)]
fn published_mode(meta: &fs::Metadata) -> u32 {
    if meta.is_dir() || meta.permissions().mode() & 0o111 != 0 {
        0o755
    } else {
        0o644
    }
}

/// Why a staged entry cannot be published, if it cannot. A generation holds directories
/// and files with one name each. A file with a second name shares its inode with a file
/// outside the stage, so fixing its mode would also change that file.
#[cfg(unix)]
fn unpublishable(meta: &fs::Metadata) -> Option<&'static str> {
    if meta.is_dir() || (meta.is_file() && meta.nlink() == 1) {
        None
    } else if meta.is_file() {
        Some("has another hard link")
    } else {
        Some("is neither a file nor a directory")
    }
}

/// Open a stage root for the work publication does through descriptors.
#[cfg(unix)]
fn open_stage(staged: &Path) -> io::Result<fs::File> {
    use rustix::fs::{open, Mode, OFlags};
    let flags = OFlags::RDONLY.union(OFlags::DIRECTORY).union(OFlags::NOFOLLOW).union(OFlags::CLOEXEC);
    Ok(fs::File::from(open(staged, flags, Mode::empty())?))
}

/// Give every entry of a staged generation its published mode, starting at `root`, a
/// descriptor of the stage root. `staged` only names entries in errors.
///
/// Each entry is opened below the descriptor of its parent directory without following
/// a link, and its type, link count and mode are read and changed through the
/// descriptor that open returned. The inspection and the change therefore concern one
/// file, and no path is resolved again: a change by path would follow a link that took
/// an entry's place after it was inspected and would reach a file outside the stage.
///
/// A directory gets its mode after its entries. A stage root that was created private
/// (as `release` creates it) therefore stays unreachable for other principals until
/// every entry below it has its published mode, which no other principal can change.
/// One descriptor is open per level of the tree, however many entries a directory holds.
#[cfg(unix)]
fn set_published_modes(staged: &Path, root: &fs::File) -> io::Result<()> {
    use rustix::fs::{openat, Dir, Mode, OFlags};
    // NONBLOCK: opening a FIFO in an entry's place must not wait for a writer.
    const ENTRY: OFlags = OFlags::RDONLY.union(OFlags::NOFOLLOW).union(OFlags::NONBLOCK).union(OFlags::CLOEXEC);
    fn fix(staged: &Path, relative: &Path, entry: &fs::File) -> io::Result<()> {
        let at = |path: &Path, e: io::Error| io::Error::new(e.kind(), format!("{}: {e}", staged.join(path).display()));
        let meta = entry.metadata().map_err(|e| at(relative, e))?;
        if let Some(problem) = unpublishable(&meta) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                format!("staged entry {} {problem}", staged.join(relative).display()),
            ));
        }
        if meta.is_dir() {
            let mut names = Vec::new();
            for child in Dir::read_from(entry).map_err(|e| at(relative, e.into()))? {
                let child = child.map_err(|e| at(relative, e.into()))?;
                if !matches!(child.file_name().to_bytes(), b"." | b"..") {
                    names.push(child.file_name().to_owned());
                }
            }
            for name in names {
                let path = relative.join(std::ffi::OsStr::from_bytes(name.to_bytes()));
                // NOFOLLOW refuses a link here, whatever an earlier inspection saw.
                let opened = openat(entry, name.as_c_str(), ENTRY, Mode::empty()).map_err(|e| at(&path, e.into()))?;
                fix(staged, &path, &fs::File::from(opened))?;
            }
        }
        let mode = published_mode(&meta);
        if meta.permissions().mode() & 0o7777 != mode {
            entry.set_permissions(fs::Permissions::from_mode(mode)).map_err(|e| at(relative, e))?;
        }
        Ok(())
    }
    fix(staged, Path::new(""), root)
}

/// Refuse a staged inventory that holds anything but directories and singly linked
/// files. The inventory read after the modes were fixed (`published`) must also show
/// those modes on every entry: an entry that arrived since would not have one.
#[cfg(unix)]
fn check_staged_entries(staged: &Path, entries: &BTreeMap<PathBuf, fs::Metadata>, published: bool) -> Result<(), String> {
    if let Some((path, _)) = entries.iter().find(|(_, m)| !m.is_dir() && !m.is_file()) {
        return Err(format!("unexpected file type in staged generation at {}", path.display()));
    }
    if let Some((path, _)) = entries.iter().find(|(_, m)| m.is_file() && m.nlink() != 1) {
        return Err(format!("staged file {} has another hard link", staged.join(path).display()));
    }
    if published {
        if let Some((path, _)) = entries.iter().find(|(_, m)| m.permissions().mode() & 0o7777 != published_mode(m)) {
            return Err(format!("staged entry {} does not have its published mode; the stage changed while it was published", staged.join(path).display()));
        }
    }
    Ok(())
}

/// Whether `entries`, an inventory read by path, has the directory `root` at its root.
#[cfg(unix)]
fn inventory_of(entries: &BTreeMap<PathBuf, fs::Metadata>, root: &fs::Metadata) -> bool {
    entries.get(Path::new("")).is_some_and(|m| m.is_dir() && (m.dev(), m.ino()) == (root.dev(), root.ino()))
}

#[derive(Debug)]
enum PublishError {
    Divergent { generation: PathBuf, path: PathBuf, difference: Difference },
    Other(String),
}

impl From<String> for PublishError {
    fn from(message: String) -> Self {
        Self::Other(message)
    }
}

impl std::fmt::Display for PublishError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Divergent { generation, path, difference: Difference::Content } => write!(
                f, "generation {} does not hold the bytes its name certifies (first differing path: {}). To recover, remove that directory and release again",
                generation.display(), display_path(path).0,
            ),
            // An earlier publication under a umask that removes execute or search bits
            // (077, 027) leaves such a generation. Its bytes may be the certified ones.
            #[cfg(unix)]
            Self::Divergent { generation, path, difference: Difference::Permissions } => write!(
                f, "generation {} does not have the permissions a release publishes: an execute or search bit differs (first differing path: {}). It is not rewritten. To recover, remove that directory and release again",
                generation.display(), display_path(path).0,
            ),
            Self::Other(message) => f.write_str(message),
        }
    }
}

/// Find the direct entry retained by a link, including absolute or aliased targets.
#[cfg(unix)]
fn previous_generation(releases: &Path, path: &Path) -> Option<PathBuf> {
    let parent = path.parent()?;
    if parent == releases {
        return Some(path.to_owned());
    }
    let canonical = releases.canonicalize().ok()?;
    if parent.canonicalize().ok()? == canonical {
        return Some(releases.join(path.file_name()?));
    }
    let resolved = path.canonicalize().ok()?;
    let name = resolved.file_name()?;
    (resolved.parent() == Some(&canonical)).then(|| releases.join(name))
}

fn is_generation_name(name: &std::ffi::OsStr) -> bool {
    let bytes = name.as_encoded_bytes();
    (bytes.len() == 64 && bytes.iter().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase()))
        || bytes.strip_prefix(b"previous-").is_some_and(|pid| !pid.is_empty() && pid.iter().all(u8::is_ascii_digit))
}

/// `anchor` is a descriptor of the stage root that the caller has held since it created
/// that directory. Without one the root is opened here, at the path as it is now.
#[cfg(unix)]
fn publish_release(target: &Path, staged: &Path, ofuda: &Digest, sources: Option<(&str, Digest)>, anchor: Option<&fs::File>) -> Result<PathBuf, PublishError> {
    let releases = target.join("releases");
    fs::create_dir_all(&releases).map_err(|e| format!("cannot create {}: {e}", releases.display()))?;
    let guard = fs::File::open(&releases).map_err(|e| format!("cannot open {}: {e}", releases.display()))?;
    guard.lock().map_err(|e| format!("cannot lock {}: {e}", releases.display()))?;
    let expected = generation_entries(staged)
        .map_err(|(path, e)| format!("cannot inspect staged {}: {e}", staged.join(path).display()))?;
    if !expected[Path::new("")].is_dir() {
        return Err(format!("expected a staged directory at {}", staged.display()).into());
    }
    // Discarding or renaming a stage must never move or remove published evidence.
    let store_path = releases.canonicalize().map_err(|e| format!("cannot locate {}: {e}", releases.display()))?;
    let stage_path = staged.canonicalize().map_err(|e| format!("cannot locate {}: {e}", staged.display()))?;
    if stage_path.starts_with(&store_path) || store_path.starts_with(&stage_path) {
        return Err(format!("staging directory {} overlaps release store {}", staged.display(), releases.display()).into());
    }
    // Staging never creates a link, a special file or a file with a second name.
    check_staged_entries(staged, &expected, false)?;
    // The modes are fixed through a descriptor of the stage root. The inventory above
    // must be an inventory of that directory, so a path that was redirected since the
    // root was created or inspected stops here.
    let opened;
    let root = match anchor {
        Some(root) => root,
        None => {
            opened = open_stage(staged).map_err(|e| format!("cannot open staged {}: {e}", staged.display()))?;
            &opened
        }
    };
    let identity = root.metadata().map_err(|e| format!("cannot inspect staged {}: {e}", staged.display()))?;
    let replaced = || format!("staging directory {} was replaced while the release was prepared; nothing was published", staged.display());
    if !inventory_of(&expected, &identity) {
        return Err(replaced().into());
    }
    // Staging creates files under the process umask. Fix the modes before the generation
    // is compared or installed, then read the inventory that will be published and
    // require of it what was required of the first one, and the published modes.
    set_published_modes(staged, root).map_err(|e| format!("cannot set the modes of staged {}: {e}", staged.display()))?;
    let expected = generation_entries(staged)
        .map_err(|(path, e)| format!("cannot inspect staged {}: {e}", staged.join(path).display()))?;
    if !inventory_of(&expected, &identity) {
        return Err(replaced().into());
    }
    check_staged_entries(staged, &expected, true)?;
    if let Some((name, digest)) = sources {
        // Authenticate the generation about to be installed. A byte-identical
        // existing generation inherits this check, including its original edges.
        crate::sources::bundle::check_release_sidecar(&staged.join(format!("{name}.sources")), digest)?;
    }
    let relative_dest = Path::new("releases").join(ofuda.to_hex());
    let dest = target.join(&relative_dest);
    let link = target.join("release");
    match fs::symlink_metadata(&dest) {
        Ok(_) => {
            let difference = first_difference(staged, &dest, &expected)
                .map_err(|e| format!("cannot compare staged release: {e}"))?;
            fs::remove_dir_all(staged).map_err(|e| format!("cannot discard staged release: {e}"))?;
            if let Some((path, difference)) = difference {
                let path = if path.as_os_str().is_empty() { PathBuf::from(".") } else { path };
                return Err(PublishError::Divergent { generation: dest, path, difference });
            }
        }
        Err(e) if e.kind() == io::ErrorKind::NotFound => {
            fs::rename(staged, &dest).map_err(|e| format!("cannot move the staged release: {e}"))?;
        }
        Err(e) => return Err(format!("cannot inspect {}: {e}", dest.display()).into()),
    }
    let previous = match fs::symlink_metadata(&link) {
        Ok(m) if m.is_symlink() => {
            let to = fs::read_link(&link).map_err(|e| format!("cannot read {}: {e}", link.display()))?;
            previous_generation(&releases, &target.join(to))
        }
        Ok(_) => {
            // Preserve a directory from the older layout through this switch.
            let aside = releases.join(format!("previous-{}", std::process::id()));
            fs::rename(&link, &aside).map_err(|e| format!("cannot move the old target/release aside: {e}"))?;
            Some(aside)
        }
        Err(e) if e.kind() == io::ErrorKind::NotFound => None,
        Err(e) => return Err(format!("cannot inspect {}: {e}", link.display()).into()),
    };
    if previous.as_ref() == Some(&dest) {
        return Ok(dest);
    }
    let tmp = target.join(format!(".release.{}", std::process::id()));
    let _ = std::fs::remove_file(&tmp);
    std::os::unix::fs::symlink(&relative_dest, &tmp).map_err(|e| format!("cannot create the release link: {e}"))?;
    std::fs::rename(&tmp, &link).map_err(|e| {
        let _ = std::fs::remove_file(&tmp);
        format!("cannot publish target/release: {e}")
    })?;
    // A reader can still open files through the preceding generation's pinned path.
    let prune_error = |e| format!("published {} to {}, but could not prune older generations: {e}", link.display(), dest.display());
    for entry in fs::read_dir(&releases).map_err(prune_error)? {
        let entry = entry.map_err(prune_error)?;
        let path = entry.path();
        if path != dest && previous.as_ref() != Some(&path) && is_generation_name(&entry.file_name()) {
            if entry.file_type().map_err(prune_error)?.is_dir() {
                fs::remove_dir_all(path).map_err(prune_error)?;
            } else {
                fs::remove_file(path).map_err(prune_error)?;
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

#[cfg(all(test, unix))]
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
        std::fs::write(s.join("p.evidence/witness"), [n; 3]).unwrap();
        s
    }

    #[test]
    fn publication_retains_the_preceding_generation_and_reuses_an_identical_current_one() {
        use std::os::unix::fs::MetadataExt;
        let t = scratch("swap");
        let d1 = makoto_base::digest(makoto_base::DigestKind::Ofuda, b"1");
        let d2 = makoto_base::digest(makoto_base::DigestKind::Ofuda, b"2");
        let d3 = makoto_base::digest(makoto_base::DigestKind::Ofuda, b"3");
        let first = publish(&t, &stage(&t, 1), &d1).unwrap();
        assert!(fs::symlink_metadata(t.join("release")).unwrap().is_symlink());
        assert!(publish(&t, &t.join("kamotsu/staging/missing"), &d2).is_err());
        assert_eq!(fs::read(t.join("release/p")).unwrap(), [1]);

        let second = publish(&t, &stage(&t, 2), &d2).unwrap();
        assert_eq!(fs::read(t.join("release/p.ofuda")).unwrap(), [2, 2]);
        assert_eq!(fs::read(first.join("p.ofuda")).unwrap(), [1, 1]);
        let generation = fs::File::open(&second).unwrap();
        let artifact = fs::File::open(second.join("p")).unwrap();
        let staged = stage(&t, 2);
        assert_eq!(publish(&t, &staged, &d2).unwrap(), second);
        assert_eq!(fs::metadata(&second).unwrap().ino(), generation.metadata().unwrap().ino());
        assert_eq!(fs::metadata(second.join("p")).unwrap().ino(), artifact.metadata().unwrap().ino());
        assert!(!staged.exists());
        assert_eq!(fs::read(first.join("p")).unwrap(), [1]);
        assert_eq!(fs::read_dir(t.join("releases")).unwrap().count(), 2);

        // A previous link may have an absolute spelling with an aliased parent.
        let alias = t.join("release-store");
        std::os::unix::fs::symlink(t.join("releases"), &alias).unwrap();
        fs::remove_file(t.join("release")).unwrap();
        std::os::unix::fs::symlink(alias.join(d2.to_hex()), t.join("release")).unwrap();
        fs::write(t.join("releases/README"), b"keep").unwrap();
        fs::create_dir(t.join("releases/inspection")).unwrap();
        publish(&t, &stage(&t, 3), &d3).unwrap();
        assert!(!first.exists());
        assert_eq!(fs::read(second.join("p")).unwrap(), [2]);
        assert_eq!(fs::read(t.join("release/p")).unwrap(), [3]);
        assert_eq!(fs::read(t.join("releases/README")).unwrap(), b"keep");
        assert!(t.join("releases/inspection").is_dir());
        assert_eq!(fs::read_dir(t.join("releases")).unwrap().count(), 4);
        fs::remove_dir_all(t).unwrap();
    }

    // Capture all generations, including the bytes of a symlink's target path.
    fn snapshot(root: &Path) -> BTreeMap<PathBuf, (u32, u64, Vec<u8>)> {
        use std::os::unix::fs::MetadataExt;
        generation_entries(root).unwrap().into_iter().map(|(path, meta)| {
            let entry = root.join(&path);
            let bytes = if meta.is_symlink() {
                fs::read_link(entry).unwrap().as_os_str().as_bytes().to_vec()
            } else if meta.is_file() {
                fs::read(entry).unwrap()
            } else {
                Vec::new()
            };
            (path, (meta.mode(), meta.ino(), bytes))
        }).collect()
    }

    #[test]
    fn divergence_preserves_every_generation_and_the_link_until_the_operator_removes_it() {
        let t = scratch("damaged");
        let id = makoto_base::digest(makoto_base::DigestKind::Ofuda, b"current");
        let old = makoto_base::digest(makoto_base::DigestKind::Ofuda, b"old");
        let previous = publish(&t, &stage(&t, 2), &old).unwrap();
        let dir = publish(&t, &stage(&t, 1), &id).unwrap();
        let link = t.join("release");
        let releases = t.join("releases");
        // Set before a case in which the generation differs in a permission bit alone.
        let permissions = std::cell::Cell::new(false);
        let refuses = |dest: &Path, staged: PathBuf, id: &Digest, path: &str| {
            let before = snapshot(&releases);
            let pointer = fs::read_link(&link).unwrap();
            let error = publish_release(&t, &staged, id, None, None).unwrap_err();
            let PublishError::Divergent { generation, path: p, difference } = &error else { panic!("{error:?}") };
            assert!(generation == dest && p == Path::new(path), "{error:?}");
            let message = error.to_string();
            // The refusal says whether bytes or only permission bits differ.
            let stated = match difference {
                Difference::Content => "does not hold the bytes its name certifies",
                Difference::Permissions => "does not have the permissions a release publishes",
            };
            for part in [dest.to_str().unwrap(), &format!("first differing path: {path}"), stated, "remove that directory and release again"] {
                assert!(message.contains(part), "{message}");
            }
            assert_eq!(*difference == Difference::Permissions, permissions.get(), "{message}");
            assert!(!staged.exists());
            assert_eq!(snapshot(&releases), before);
            assert_eq!(fs::read_link(&link).unwrap(), pointer);
        };
        let refuses_then_recovers = |path: &str| {
            refuses(&dir, stage(&t, 1), &id, path);
            if fs::symlink_metadata(&dir).unwrap().is_symlink() {
                fs::remove_file(&dir).unwrap();
            } else {
                fs::remove_dir_all(&dir).unwrap();
            }
            let expected = stage(&t, 1);
            // Publication moves the staged entries into place with their published modes.
            let contents: BTreeMap<_, _> = generation_entries(&expected).unwrap().into_iter().zip(snapshot(&expected))
                .map(|((_, meta), (path, (mode, inode, bytes)))| (path, (mode & !0o7777 | published_mode(&meta), inode, bytes)))
                .collect();
            assert_eq!(publish(&t, &expected, &id).unwrap(), dir);
            assert_eq!(snapshot(&dir), contents);
            assert_eq!(fs::read_dir(&releases).unwrap().count(), 2);
        };

        fs::write(dir.join("p"), [0]).unwrap();
        refuses_then_recovers("p");
        fs::remove_file(dir.join("p.evidence/witness")).unwrap();
        refuses_then_recovers("p.evidence/witness");
        fs::write(dir.join("extra"), []).unwrap();
        refuses_then_recovers("extra");
        fs::write(dir.join("z"), []).unwrap();
        refuses_then_recovers("z");
        fs::remove_file(dir.join("p.ofuda")).unwrap();
        refuses_then_recovers("p.ofuda");
        fs::create_dir(dir.join("extra")).unwrap();
        fs::write(dir.join("z"), []).unwrap();
        refuses_then_recovers("extra");
        let mode = fs::metadata(dir.join("p")).unwrap().permissions().mode();
        fs::set_permissions(dir.join("p"), fs::Permissions::from_mode(mode ^ 0o010)).unwrap();
        permissions.set(true);
        refuses_then_recovers("p");
        permissions.set(false);
        fs::remove_file(dir.join("p")).unwrap();
        fs::create_dir(dir.join("p")).unwrap();
        refuses_then_recovers("p");
        fs::rename(dir.join("p"), t.join("outside")).unwrap();
        std::os::unix::fs::symlink(t.join("outside"), dir.join("p")).unwrap();
        refuses_then_recovers("p");
        assert_eq!(fs::read(t.join("outside")).unwrap(), [1]);

        let outside = t.join("outside-tree");
        fs::rename(&dir, &outside).unwrap();
        fs::write(outside.join("marker"), b"keep").unwrap();
        let before = snapshot(&outside);
        std::os::unix::fs::symlink(&outside, &dir).unwrap();
        refuses_then_recovers(".");
        assert_eq!(snapshot(&outside), before);

        fs::write(previous.join("p"), [0]).unwrap();
        refuses(&previous, stage(&t, 2), &old, "p");
        fs::remove_dir_all(&previous).unwrap();
        assert_eq!(publish(&t, &stage(&t, 2), &old).unwrap(), previous);
        assert_eq!(fs::read(link.join("p")).unwrap(), [2]);
        fs::remove_dir_all(t).unwrap();
    }

    /// The permission bits of every entry below `root`, by relative path.
    /// Give the test stage the modes that staging under a umask of 077 leaves.
    fn make_private(staged: &Path) {
        for (path, mode) in [("p", 0o600), ("p.ofuda", 0o600), ("p.evidence/witness", 0o600), ("p.evidence", 0o700), ("", 0o700)] {
            fs::set_permissions(staged.join(path), fs::Permissions::from_mode(mode)).unwrap();
        }
    }

    fn modes(root: &Path) -> BTreeMap<PathBuf, u32> {
        generation_entries(root).unwrap().into_iter().map(|(path, meta)| (path, meta.permissions().mode() & 0o7777)).collect()
    }

    #[test]
    fn a_generation_has_the_same_modes_whatever_modes_its_stage_was_created_with() {
        let id = makoto_base::digest(makoto_base::DigestKind::Ofuda, b"modes");
        // The modes staging produces under umask 022, 077 and 002, and one arbitrary set.
        let stagings: [(u32, u32, u32); 4] = [(0o755, 0o644, 0o755), (0o700, 0o600, 0o700), (0o775, 0o664, 0o775), (0o711, 0o640, 0o710)];
        let mut published = Vec::new();
        for (n, (directory, file, executable)) in stagings.into_iter().enumerate() {
            let t = scratch(&format!("modes-{n}"));
            let staged = stage(&t, 1);
            fs::create_dir(staged.join("p.sources")).unwrap();
            fs::write(staged.join("p.sources/tool"), [7]).unwrap();
            for (path, mode) in [
                ("p", executable), ("p.sources/tool", executable), ("p.ofuda", file), ("p.evidence/witness", file),
                ("p.evidence", directory), ("p.sources", directory), ("", directory),
            ] {
                fs::set_permissions(staged.join(path), fs::Permissions::from_mode(mode)).unwrap();
            }
            let dir = publish(&t, &staged, &id).unwrap();
            published.push(modes(&dir));
            // A generation staged with other modes is the same generation: it is reused.
            let again = stage(&t, 1);
            fs::create_dir(again.join("p.sources")).unwrap();
            fs::write(again.join("p.sources/tool"), [7]).unwrap();
            for path in ["p", "p.sources/tool"] {
                fs::set_permissions(again.join(path), fs::Permissions::from_mode(0o700)).unwrap();
            }
            assert_eq!(publish(&t, &again, &id).unwrap(), dir);
            assert_eq!(modes(&dir), published[n]);
            fs::remove_dir_all(t).unwrap();
        }
        let expected: BTreeMap<PathBuf, u32> = [
            ("", 0o755), ("p", 0o755), ("p.ofuda", 0o644), ("p.evidence", 0o755), ("p.evidence/witness", 0o644),
            ("p.sources", 0o755), ("p.sources/tool", 0o755),
        ]
        .into_iter()
        .map(|(path, mode)| (PathBuf::from(path), mode))
        .collect();
        for modes in &published {
            assert_eq!(modes, &expected);
        }
    }

    #[test]
    fn a_generation_published_with_other_modes_is_reused_or_refused_and_never_rewritten() {
        let t = scratch("legacy-modes");
        let id = makoto_base::digest(makoto_base::DigestKind::Ofuda, b"legacy");
        let dir = publish(&t, &stage(&t, 1), &id).unwrap();
        // An earlier Kamotsu under umask 077 left files without group and other access.
        // Their execute bits and bytes are those of the generation, so it is reused as it is.
        for path in ["p", "p.ofuda", "p.evidence/witness"] {
            fs::set_permissions(dir.join(path), fs::Permissions::from_mode(0o600)).unwrap();
        }
        let legacy = modes(&dir);
        assert_eq!(publish(&t, &stage(&t, 1), &id).unwrap(), dir);
        assert_eq!(modes(&dir), legacy);
        // Its directories were 0700. A directory's search bits take part in the comparison,
        // so that generation is refused, named with the path, and left untouched.
        for path in ["p.evidence", ""] {
            fs::set_permissions(dir.join(path), fs::Permissions::from_mode(0o700)).unwrap();
            let legacy = modes(&dir);
            let error = publish_release(&t, &stage(&t, 1), &id, None, None).unwrap_err();
            let expected = if path.is_empty() { "." } else { path };
            assert!(
                matches!(&error, PublishError::Divergent { generation, path, difference: Difference::Permissions } if generation == &dir && path == Path::new(expected)),
                "{error:?}"
            );
            assert!(error.to_string().contains("does not have the permissions a release publishes") && !error.to_string().contains("bytes"), "{error}");
            assert_eq!(modes(&dir), legacy);
            fs::set_permissions(dir.join(path), fs::Permissions::from_mode(0o755)).unwrap();
        }
        // The stated recovery installs the generation with its published modes.
        fs::remove_dir_all(&dir).unwrap();
        assert_eq!(publish(&t, &stage(&t, 1), &id).unwrap(), dir);
        assert!(modes(&dir).iter().all(|(path, mode)| *mode == if dir.join(path).is_dir() { 0o755 } else { 0o644 }));
        fs::remove_dir_all(t).unwrap();
    }

    #[test]
    fn a_staged_file_with_another_hard_link_is_refused_before_its_mode_changes() {
        let t = scratch("linked-stage");
        let id = makoto_base::digest(makoto_base::DigestKind::Ofuda, b"linked");
        let staged = stage(&t, 1);
        let outside = t.join("outside");
        fs::remove_file(staged.join("p.ofuda")).unwrap();
        fs::write(&outside, [1, 1]).unwrap();
        fs::set_permissions(&outside, fs::Permissions::from_mode(0o600)).unwrap();
        fs::hard_link(&outside, staged.join("p.ofuda")).unwrap();
        let error = publish(&t, &staged, &id).unwrap_err();
        assert!(error.contains("p.ofuda has another hard link"), "{error}");
        assert_eq!(fs::metadata(&outside).unwrap().permissions().mode() & 0o7777, 0o600);
        assert!(!t.join("releases").join(id.to_hex()).exists() && !t.join("release").exists());
        fs::remove_dir_all(t).unwrap();
    }

    #[test]
    fn a_link_that_takes_a_staged_entrys_place_never_carries_a_mode_change_outside_the_stage() {
        let mode = |path: &Path| fs::metadata(path).unwrap().permissions().mode() & 0o7777;
        for (n, entry) in ["p.ofuda", "p.evidence"].into_iter().enumerate() {
            let t = scratch(&format!("swapped-entry-{n}"));
            let staged = stage(&t, 1);
            // A private file and a private directory of the publisher, outside the stage.
            let outside = t.join("outside");
            fs::create_dir(&outside).unwrap();
            fs::write(outside.join("witness"), [9]).unwrap();
            fs::set_permissions(outside.join("witness"), fs::Permissions::from_mode(0o600)).unwrap();
            fs::set_permissions(&outside, fs::Permissions::from_mode(0o700)).unwrap();
            // Publication inspected the stage; then a link takes the place of one entry.
            let inspected = generation_entries(&staged).unwrap();
            check_staged_entries(&staged, &inspected, false).unwrap();
            fs::set_permissions(&staged, fs::Permissions::from_mode(0o700)).unwrap();
            let root = open_stage(&staged).unwrap();
            let target = if entry == "p.ofuda" { outside.join("witness") } else { outside.clone() };
            if staged.join(entry).is_dir() {
                fs::remove_dir_all(staged.join(entry)).unwrap();
            } else {
                fs::remove_file(staged.join(entry)).unwrap();
            }
            std::os::unix::fs::symlink(&target, staged.join(entry)).unwrap();
            let error = set_published_modes(&staged, &root).unwrap_err().to_string();
            assert!(error.contains(entry), "{error}");
            assert_eq!((mode(&outside), mode(&outside.join("witness"))), (0o700, 0o600));
            // A directory gets its mode after its entries: the root is still private.
            assert_eq!(mode(&staged), 0o700);
            // The publication as a whole refuses the stage and installs nothing.
            let id = makoto_base::digest(makoto_base::DigestKind::Ofuda, b"swapped");
            assert!(publish(&t, &staged, &id).is_err());
            assert_eq!((mode(&outside), mode(&outside.join("witness"))), (0o700, 0o600));
            assert!(!t.join("releases").join(id.to_hex()).exists() && !t.join("release").exists());
            fs::remove_dir_all(t).unwrap();
        }
    }

    #[test]
    fn a_stage_path_that_leads_elsewhere_stops_before_any_mode_changes() {
        let mode = |path: &Path| fs::metadata(path).unwrap().permissions().mode() & 0o7777;
        let t = scratch("redirected-stage");
        let id = makoto_base::digest(makoto_base::DigestKind::Ofuda, b"redirected");
        // The command created this stage root and has held its descriptor since.
        let staged = stage(&t, 1);
        make_private(&staged);
        let root = open_stage(&staged).unwrap();
        // The path now leads to another directory of the publisher with a private file.
        fs::rename(&staged, t.join("moved")).unwrap();
        let held = modes(&t.join("moved"));
        fs::create_dir(&staged).unwrap();
        fs::write(staged.join("private"), [9]).unwrap();
        fs::set_permissions(staged.join("private"), fs::Permissions::from_mode(0o600)).unwrap();
        fs::set_permissions(&staged, fs::Permissions::from_mode(0o700)).unwrap();
        let error = publish_release(&t, &staged, &id, None, Some(&root)).unwrap_err().to_string();
        assert!(error.contains("was replaced while the release was prepared"), "{error}");
        assert_eq!((mode(&staged), mode(&staged.join("private"))), (0o700, 0o600));
        // The refusal came before the walk: the directory the descriptor names kept
        // its modes as well.
        assert_eq!(modes(&t.join("moved")), held);
        assert!(!t.join("releases").join(id.to_hex()).exists() && !t.join("release").exists());
        fs::remove_dir_all(t).unwrap();
    }

    #[test]
    fn the_modes_change_on_the_tree_the_descriptor_names_whatever_the_path_names() {
        let t = scratch("descriptor-not-path");
        // The stage as a umask of 077 leaves it, and a second tree with the same names.
        let (staged, other) = (stage(&t, 1), stage(&t, 2));
        make_private(&staged);
        make_private(&other);
        let before = modes(&other);
        // The walk gets the descriptor of the stage and the path of the other tree: a
        // path can come to name another tree after the descriptor was opened, at any
        // point of the walk. A change made by path would land in that tree.
        set_published_modes(&other, &open_stage(&staged).unwrap()).unwrap();
        assert_eq!(modes(&other), before);
        assert!(modes(&staged).iter().all(|(path, mode)| *mode == if staged.join(path).is_dir() { 0o755 } else { 0o644 }));
        fs::remove_dir_all(t).unwrap();
    }

    #[test]
    fn an_entry_without_its_published_mode_after_the_modes_were_fixed_is_refused() {
        let t = scratch("late-entry");
        let staged = stage(&t, 1);
        set_published_modes(&staged, &open_stage(&staged).unwrap()).unwrap();
        check_staged_entries(&staged, &generation_entries(&staged).unwrap(), true).unwrap();
        // An entry that arrives after the modes were fixed has whatever mode it came with.
        fs::write(staged.join("late"), [3]).unwrap();
        fs::set_permissions(staged.join("late"), fs::Permissions::from_mode(0o600)).unwrap();
        let error = check_staged_entries(&staged, &generation_entries(&staged).unwrap(), true).unwrap_err();
        assert!(error.contains("late does not have its published mode"), "{error}");
        fs::remove_dir_all(t).unwrap();
    }

    #[test]
    fn a_directory_with_many_entries_needs_one_descriptor_per_level() {
        let t = scratch("wide-stage");
        let id = makoto_base::digest(makoto_base::DigestKind::Ofuda, b"wide");
        let staged = stage(&t, 1);
        // More entries in one directory than a process may hold descriptors by default
        // on macOS (256) and Linux (1024). Where the limit was raised above this count,
        // the test shows only that such a directory is published.
        for n in 0..1500 {
            fs::write(staged.join("p.evidence").join(format!("object-{n}")), [1]).unwrap();
        }
        fs::set_permissions(staged.join("p.evidence/object-7"), fs::Permissions::from_mode(0o600)).unwrap();
        let dir = publish(&t, &staged, &id).unwrap();
        assert!(modes(&dir).iter().all(|(path, mode)| *mode == if dir.join(path).is_dir() { 0o755 } else { 0o644 }));
        fs::remove_dir_all(t).unwrap();
    }

    #[test]
    fn a_generation_that_cannot_be_read_is_an_access_error_and_not_other_bytes() {
        let t = scratch("unreadable-generation");
        let id = makoto_base::digest(makoto_base::DigestKind::Ofuda, b"unreadable");
        let dir = publish(&t, &stage(&t, 1), &id).unwrap();
        // Another owner's private directory looks like this to a second publisher.
        for (path, mode) in [("p.evidence", 0o000), ("p.ofuda", 0o000)] {
            let restore = fs::metadata(dir.join(path)).unwrap().permissions();
            fs::set_permissions(dir.join(path), fs::Permissions::from_mode(mode)).unwrap();
            // A privileged user reads such an entry, and then this test shows nothing.
            let denied = if dir.join(path).is_dir() { fs::read_dir(dir.join(path)).is_err() } else { fs::File::open(dir.join(path)).is_err() };
            let error = publish_release(&t, &stage(&t, 1), &id, None, None);
            fs::set_permissions(dir.join(path), restore).unwrap();
            assert!(denied, "this test needs a user who is denied access by mode 000; run it without privileges");
            let error = error.unwrap_err();
            assert!(matches!(&error, PublishError::Other(message) if message.contains("cannot compare staged release") && message.contains(path)), "{error:?}");
            assert!(!error.to_string().contains("does not hold the bytes"), "{error}");
        }
        fs::remove_dir_all(t).unwrap();
    }

    #[test]
    fn a_published_tree_or_its_parent_cannot_be_discarded_as_staging() {
        let t = scratch("overlapping-stage");
        let id = makoto_base::digest(makoto_base::DigestKind::Ofuda, b"current");
        let dir = publish(&t, &stage(&t, 1), &id).unwrap();
        let releases = t.join("releases");
        let alias = t.join("alias");
        std::os::unix::fs::symlink(&releases, &alias).unwrap();
        let before = snapshot(&releases);
        let pointer = fs::read_link(t.join("release")).unwrap();
        for staged in [&dir, &alias.join(id.to_hex()).join("p.evidence"), &releases, &t] {
            let error = publish(&t, staged, &id).unwrap_err();
            assert!(error.contains("overlaps release store"), "{error}");
            assert_eq!(snapshot(&releases), before);
            assert_eq!(fs::read_link(t.join("release")).unwrap(), pointer);
        }
        fs::remove_dir_all(t).unwrap();
    }

    #[test]
    fn divergence_messages_preserve_the_bytes_of_non_utf8_paths() {
        use std::ffi::OsStr;
        let raw = Path::new(OsStr::from_bytes(b"dir/\xff"));
        assert_eq!(display_path(raw), (r"dir/\xff".into(), Some("6469722fff".into())));
        assert_eq!(display_path(Path::new(r"dir/\xff")), (r"dir/\xff".into(), None));
        assert_eq!(display_path(Path::new("証拠")), ("証拠".into(), None));
    }

    #[test]
    fn a_staged_generation_requires_ordinary_entries_and_the_bound_sidecar() {
        let t = scratch("bad-staging");
        let id = makoto_base::digest(makoto_base::DigestKind::Ofuda, b"bad");
        let staged = stage(&t, 1);
        std::os::unix::fs::symlink("p", staged.join("extra")).unwrap();
        assert!(publish(&t, &staged, &id).unwrap_err().contains("extra"));
        fs::remove_file(staged.join("extra")).unwrap();
        assert!(publish_release(&t, &staged, &id, Some(("p", id)), None).unwrap_err().to_string().contains("p.sources"));
        assert!(!t.join("release").exists());
        let _ = fs::remove_dir_all(t);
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
