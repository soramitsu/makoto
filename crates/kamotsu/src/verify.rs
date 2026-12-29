//! `kamotsu verify <ofuda> <artifact> [--policy P]`: independent re-verification
//! (`kotowari/05-toolchain.md` §6.3), in the package's source tree, on one snapshot of it.
//!
//! 1. Decode the Ofuda strictly.
//! 2. Select the sources the certificate's version names and check that their selection is
//!    the bound one, before compiling ([`select_sources`]); inventory them by the verifier's
//!    own rules (never from the Ofuda's file list).
//! 3. Regenerate Core, definitions, interfaces, capabilities, ledger, examples and the entire
//!    goal list; take stage, toolchain and kernel identities from the running toolchain.
//! 4. Compare every regenerated source, goal and toolchain field; any mismatch refuses.
//! 5. Check the bundle's digests, replay every selected evidence object under the certificate's proof profile (no
//!    cache, no search, no script), and compare statuses, axioms, dependencies and summary.
//! 6. Evaluate the bootstrap floor, the recomputed package policy and *P* (or the built-in
//!    strict policy), the native predicates pending.
//! 7. Rebuild: regenerate C, select the verifier's own recipe, compare the recorded C, recipe
//!    and tool identities, build (the import check included), and compare every byte with
//!    the recorded digest and the presented artifact. Without the native tool environment,
//!    stop: *source-proof replay passed*.
//! 8. Evaluate the remaining predicates with the rebuild's outcome.
//!
//! Outcomes: **accepted** only after every step and all three policies passed; **source-proof
//! replay passed** (never an acceptance); **refused**, with every reason found.

use crate::certify;
use crate::codes;
use crate::commands::{Ctx, FAILURE, INFRASTRUCTURE, SOURCE_PROOF_REPLAY_PASSED, SUCCESS};
use crate::package::Package;
use crate::prove::{self, Outcome};
use makoto_base::{Diagnostic, Diagnostics, Digest, DigestKind, SourceMap, Span};
use makoto_cgen::Mode;
use ofuda::ofuda::SourceMode;
use ofuda::policy::PolicyRole;
use ofuda::{compare_parts, EvidenceBundle, Ofuda, Part, Policy, Rebuild, Verdict};
use serde_json::json;
use std::fs::File;
use std::io::{self, Read};
use std::path::{Path, PathBuf};

#[cfg(unix)]
fn with_input<T>(path: &Path, read: impl FnOnce(File) -> io::Result<T>) -> io::Result<T> {
    use rustix::fs::{open, Mode, OFlags};

    // Preserve paths through the release symlink. Check the opened descriptor
    // and never wait for a FIFO writer while opening a verifier input.
    let flags = OFlags::RDONLY | OFlags::NONBLOCK | OFlags::CLOEXEC | OFlags::NOCTTY;
    let file = File::from(open(path, flags, Mode::empty())?);
    if !file.metadata()?.is_file() {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "expected a regular file"));
    }
    read(file)
}

#[cfg(windows)]
fn with_input<T>(path: &Path, read: impl FnOnce(File) -> io::Result<T>) -> io::Result<T> {
    use crate::windows_fs::{check_component, regular, Directory};

    let name = path.file_name().and_then(|n| n.to_str())
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidInput, "expected a file name"))?;
    check_component(name)?;
    let parent = path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new("."));
    let dir = Directory::open(parent)?;
    read(regular(&dir.path().join(name))?)
}

fn read_input(path: &Path) -> io::Result<Vec<u8>> {
    with_input(path, |mut file| {
        let mut bytes = Vec::new();
        file.read_to_end(&mut bytes)?;
        Ok(bytes)
    })
}

const ARTIFACT_CHUNK: usize = 256 * 1024;

/// Read at most one byte beyond the independently rebuilt artifact. The
/// presented file and certificate control neither the allocation nor the limit.
fn artifact_difference(mut input: impl Read, rebuilt: &[u8]) -> io::Result<Option<String>> {
    let mut buffer = vec![0u8; ARTIFACT_CHUNK.min(rebuilt.len() + 1)];
    let mut offset = 0;
    loop {
        let remaining = &rebuilt[offset..];
        let limit = buffer.len().min(remaining.len() + 1);
        let n = match input.read(&mut buffer[..limit]) {
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            result => result?,
        };
        let common = n.min(remaining.len());
        let chunk = &buffer[..common];
        if chunk != &remaining[..common] {
            let i = chunk.iter().zip(remaining).position(|(a, b)| a != b)
                .expect("unequal byte slices of the same length");
            return Ok(Some(format!("first differing byte at offset {}", offset + i)));
        }
        if n == 0 && remaining.is_empty() {
            return Ok(None);
        }
        if n == 0 || n > remaining.len() {
            return Ok(Some("the lengths differ".to_string()));
        }
        offset += n;
    }
}

/// The outcome of a verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome3 {
    /// Every normative comparison and all three policies passed. The decision is for the
    /// triple (Ofuda digest, artifact digest, policy digest).
    Accepted { ofuda: Digest, artifact: Digest, policy: Digest },
    /// Steps 1–6 passed; the native tool environment is unavailable. Not an acceptance.
    SourceProofReplayPassed,
    /// Refused; every reason was reported. `step` is the step that refused first.
    Refused { step: u8 },
    /// The kernel toolchain was unavailable or replay was inconclusive: no verdict.
    Inconclusive,
}

impl Outcome3 {
    pub fn exit_code(&self) -> i32 {
        match self {
            Outcome3::Accepted { .. } => SUCCESS,
            Outcome3::SourceProofReplayPassed => SOURCE_PROOF_REPLAY_PASSED,
            Outcome3::Refused { .. } => FAILURE,
            Outcome3::Inconclusive => INFRASTRUCTURE,
        }
    }
}

/// Options that tests use to simulate a verifier without the native environment.
#[derive(Clone, Debug, Default)]
pub struct VerifyOptions {
    /// Behave as if the native tool environment were unavailable.
    pub no_native: bool,
    pub jobs: Option<usize>,
}

pub fn run(ctx: &Ctx, ofuda: &Path, artifact: &Path, policy: Option<&Path>) -> i32 {
    verify(ctx, ofuda, artifact, policy, &VerifyOptions::default()).exit_code()
}

struct Refusals<'a> {
    ctx: &'a Ctx<'a>,
    map: SourceMap,
    count: usize,
    first_step: Option<u8>,
}

impl Refusals<'_> {
    fn refuse(&mut self, step: u8, d: Diagnostic) {
        self.count += 1;
        self.first_step.get_or_insert(step);
        self.ctx.reporter.diagnostic(&d.with_note(format!("refused at verification step {step}")), &self.map);
    }
    fn all(&mut self, step: u8, d: &Diagnostics) {
        for x in d.iter() {
            self.refuse(step, x.clone());
        }
    }
    fn refused(&self) -> Option<Outcome3> {
        self.first_step.map(|step| Outcome3::Refused { step })
    }
}

/// The bundle directory that accompanies an Ofuda file: `<dir>/<stem>.evidence`.
pub fn bundle_dir(ofuda: &Path) -> PathBuf {
    let stem = ofuda.file_stem().map(|s| s.to_string_lossy().into_owned()).unwrap_or_default();
    ofuda.with_file_name(format!("{stem}.evidence"))
}

/// Why step 2 did not produce the package.
enum Unselected {
    /// The sources are not the ones the certificate binds. Nothing was compiled.
    Refused(String),
    /// The selected sources did not load.
    Load(crate::LoadError),
}

/// Step 2: load the sources from where the certificate's version says they are. Every check
/// of the source selection comes before anything is compiled.
///
/// - Version 1 reads the editable tree in the invocation directory, which must have no
///   source lock: a lock would select sources the certificate does not bind.
/// - Version 2 reads the `<name>.sources` sidecar beside the Ofuda. A source lock in the
///   invocation directory must be the bound one.
/// - Version 3 reads the editable root in the invocation directory through its format 3
///   lock, which must be the bound one. Editable files are read in place and every pinned
///   object is rehashed. No sidecar is read and nothing is acquired.
fn select_sources(ctx: &Ctx, presented: &Ofuda, ofuda_path: &Path, expected: Option<Digest>) -> Result<Package, Unselected> {
    use crate::sources::{SourceLock, LOCK_FILE};
    let refused = |message: String| Unselected::Refused(message);
    let lock_file = ctx.root.join(LOCK_FILE);
    match presented.sources.mode {
        SourceMode::Editable => {
            if expected.is_some() {
                return Err(refused("the certificate does not bind the expected source lock".into()));
            }
            match SourceLock::read_at(&ctx.root) {
                Ok(None) => {}
                Ok(Some(lock)) => {
                    let local = lock.digest().map_err(refused)?;
                    return Err(refused(format!(
                        "the project selects source lock {local} ({}), which a version 1 certificate does not bind; verify it in an editable tree without a source lock",
                        lock_file.display(),
                    )));
                }
                Err(e) => return Err(refused(format!("{e}; a version 1 certificate binds no source lock"))),
            }
            crate::package::load(&ctx.root).map_err(Unselected::Load)
        }
        SourceMode::Pinned(bound) => {
            if expected.is_some_and(|expected| expected != bound) {
                return Err(refused("the certificate does not bind the expected source lock".into()));
            }
            // When invoked in a pinned project, also require the local reviewer's pins.
            if let Some(lock) = SourceLock::read_optional(&ctx.root).map_err(refused)? {
                let local = lock.digest().map_err(refused)?;
                if local != bound {
                    return Err(refused(format!("the project selects source lock {local}, but the certificate binds {bound}")));
                }
            }
            crate::sources::bundle::load(&ofuda_path.with_extension("sources"), Some(bound)).map_err(refused)
        }
        SourceMode::EditableRegistry(bound) => {
            if let Some(expected) = expected.filter(|expected| *expected != bound) {
                return Err(refused(format!("the certificate binds source lock {bound}, but --expect-source-lock requires {expected}")));
            }
            let lock = match SourceLock::read_at(&ctx.root) {
                Ok(Some(lock)) => lock,
                Ok(None) => return Err(refused(format!(
                    "{} does not exist; a version 3 certificate is verified in place, in the editable root whose source lock {bound} it binds",
                    lock_file.display(),
                ))),
                Err(e) => return Err(refused(format!("{e}; the certificate binds source lock {bound}"))),
            };
            let local = lock.digest().map_err(refused)?;
            if !lock.is_editable() {
                return Err(refused(format!(
                    "{} is the format 1 or 2 lock {local} of a fully pinned root, but a version 3 certificate binds the format 3 lock {bound} of an editable root",
                    lock_file.display(),
                )));
            }
            if local != bound {
                return Err(refused(format!(
                    "the project selects source lock {local} ({}), but the certificate binds {bound}; verify it in a checkout with that lock and its objects",
                    lock_file.display(),
                )));
            }
            ctx.reporter.status("Kamotsu", format!("{} is the certificate's source lock {bound}; loading the editable root in place", lock_file.display()));
            crate::package::load(&ctx.root).map_err(Unselected::Load)
        }
    }
}

pub(crate) fn read_policy(path: &Path) -> Result<Policy, (SourceMap, Diagnostics)> {
    let text = read_input(path).and_then(|bytes| String::from_utf8(bytes)
        .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e)))
        .map_err(|e| (SourceMap::new(), prove::one(codes::IO, format!("cannot read the verifier policy {}: {e}", path.display()))))?;
    let mut map = SourceMap::new();
    let file = map.add(path.display().to_string(), text.clone());
    ofuda::parse_policy(&text, file, PolicyRole::Verifier).map_err(|d| (map, d))
}

/// Run the eight steps. Every reason found is reported through the context's reporter.
pub fn verify(ctx: &Ctx, ofuda_path: &Path, artifact_path: &Path, policy_path: Option<&Path>, options: &VerifyOptions) -> Outcome3 {
    verify_expected(ctx, ofuda_path, artifact_path, policy_path, options, None)
}

/// An optional independently supplied lock digest pins the source acquisition record.
pub fn verify_expected(ctx: &Ctx, ofuda_path: &Path, artifact_path: &Path, policy_path: Option<&Path>, options: &VerifyOptions, expected: Option<Digest>) -> Outcome3 {
    let r = ctx.reporter;
    let mut refusals = Refusals { ctx, map: SourceMap::new(), count: 0, first_step: None };

    // The verifier policy (before anything else: a bad policy is not a verdict).
    let verifier_policy = match policy_path.map(read_policy).transpose() {
        Ok(p) => p.unwrap_or_else(Policy::strict),
        Err((map, diagnostics)) => {
            refusals.map = map;
            refusals.all(6, &diagnostics);
            return refusals.refused().unwrap_or(Outcome3::Inconclusive);
        }
    };

    // Step 1: decode strictly.
    let bytes = match read_input(ofuda_path) {
        Ok(b) => b,
        Err(e) => {
            refusals.refuse(1, Diagnostic::error(codes::IO, Span::DUMMY, format!("cannot read {}: {e}", ofuda_path.display())));
            return refusals.refused().unwrap_or(Outcome3::Inconclusive);
        }
    };
    let presented = match ofuda::read_ofuda(&bytes) {
        Ok(o) => o,
        Err(d) => {
            refusals.refuse(1, d);
            return refusals.refused().unwrap_or(Outcome3::Inconclusive);
        }
    };
    let ofuda_digest = makoto_base::digest(DigestKind::Ofuda, &bytes);
    drop(bytes);
    r.status("Ofuda", format!("decoded {} strictly ({ofuda_digest})", ofuda_path.display()));

    // Steps 2–3: select the sources the certificate's version names, inventory and regenerate.
    let pkg = match select_sources(ctx, &presented, ofuda_path, expected) {
        Ok(p) => p,
        Err(Unselected::Refused(message)) => {
            refusals.refuse(2, Diagnostic::error(codes::SOURCE, Span::DUMMY, message));
            return Outcome3::Refused { step: 2 };
        }
        Err(Unselected::Load(e)) => {
            refusals.map = e.map;
            refusals.all(2, &e.diagnostics);
            return refusals.refused().unwrap_or(Outcome3::Inconclusive);
        }
    };
    refusals.map = pkg.map.clone();
    r.status("Kamotsu", format!("inventoried {} sources by the verifier's own rules (tree {})", pkg.inventory.files.len(), pkg.inventory.tree));
    let Some(profile) = crate::proof_profile::Profile::named(&presented.toolchain.saniwa_profile) else {
        refusals.refuse(4, Diagnostic::error(ofuda::codes::FIELD_DIFFERS, Span::DUMMY,
            format!("unsupported replay profile `{}`", presented.toolchain.saniwa_profile)));
        return Outcome3::Refused { step: 4 };
    };
    let g = match profile.regenerate(&pkg, &presented.toolchain.saniwa_profile) {
        Ok(g) => g,
        Err(d) => {
            refusals.all(3, &d);
            return refusals.refused().unwrap_or(Outcome3::Inconclusive);
        }
    };
    let profile_name = profile.name_for(&g);
    let identity = match profile.identity(&g) {
        Ok(i) => i,
        Err(d) => {
            r.diagnostics(&d, &pkg.map);
            return Outcome3::Inconclusive;
        }
    };
    let base_digest = profile.base_digest(&g, &identity.kernel.build);
    let library_core = match pkg.manifest.library.as_ref().map(|_| certify::library_bytes(&pkg)).transpose() {
        Ok(bytes) => bytes,
        Err(d) => {
            refusals.all(3, &d);
            return refusals.refused().unwrap_or(Outcome3::Inconclusive);
        }
    };
    let mut regen = match certify::source_ofuda_with_core(&pkg, &g, &identity, base_digest, library_core.as_deref()) {
        Ok(o) => o,
        Err(d) => {
            refusals.all(3, &d);
            return refusals.refused().unwrap_or(Outcome3::Inconclusive);
        }
    };
    r.status(
        "Makotoc",
        format!("regenerated Core {} from the sources; Ukehi regenerated {} goals (definitions {})", regen.core, g.obligations.len(), regen.definitions),
    );

    // Step 4: compare the source part.
    let mism = compare_parts(&regen, &presented, &[Part::Source]);
    if !mism.is_empty() {
        for m in &mism {
            refusals.refuse(4, m.to_diagnostic());
        }
        r.status("Kamotsu", format!("refused: {} source, goal or toolchain fields differ from what was regenerated", mism.len()));
        return refusals.refused().unwrap_or(Outcome3::Inconclusive);
    }
    r.status("Kamotsu", "every regenerated source, goal and toolchain field equals the certificate's (none missing, none extra)");

    // Step 5: replay.
    let bundle_path = bundle_dir(ofuda_path);
    let max_bytes = match profile {
        crate::proof_profile::Profile::Linear => crate::native_proof::MAX_EVIDENCE_BYTES,
        crate::proof_profile::Profile::Lean => saniwa::evidence::MAX_EVIDENCE_BYTES,
    };
    // Check the exact set of selected names before reading any payload, then
    // enforce the profile limit and verify the digest of each object as read.
    let bundle = match EvidenceBundle::read_selected(&bundle_path, &presented, max_bytes) {
        Ok(b) => b,
        Err(d) => {
            refusals.all(5, &d);
            return refusals.refused().unwrap_or(Outcome3::Inconclusive);
        }
    };
    let base = match profile.prepare(&ctx.target().join("kamotsu/base"), &g, &identity.kernel.build, false, pkg.program()) {
        Ok(b) => b,
        Err(d) => {
            if crate::commands::exit_for(&d) == INFRASTRUCTURE {
                r.diagnostics(&d, &pkg.map);
                return Outcome3::Inconclusive;
            }
            refusals.all(5, &d);
            return refusals.refused().unwrap_or(Outcome3::Inconclusive);
        }
    };
    r.status("Saniwa", format!("prepared the regenerated {profile_name} replay base {}", base.digest()));
    let selected: Vec<_> = presented.obligations.iter().map(|o| o.evidence.and_then(|d| bundle.get(&d))).collect();
    let selected_count = selected.iter().flatten().count();
    let jobs = options.jobs.unwrap_or_else(prove::default_jobs);
    let outcomes = base.replay(&g, &selected, jobs);
    drop(selected);
    drop(bundle);
    drop(base);
    let mut inconclusive = 0;
    let mut accepted = 0;
    for (o, out) in g.obligations.list.iter().zip(&outcomes) {
        match out {
            Some(Outcome::Accepted { .. }) => accepted += 1,
            Some(Outcome::Open { reason: ukehi::OpenReason::Inconclusive, diagnostic }) => {
                // The host ran out: no verdict either way, never a refusal of the evidence.
                inconclusive += 1;
                r.diagnostic(
                    &Diagnostic::error(codes::VERIFY_REPLAY, o.span, format!("replay of the selected evidence for `{}` was inconclusive", o.id))
                        .with_note(format!("{} [{}]", diagnostic.message, diagnostic.code))
                        .with_note("an infrastructure condition, not a verdict on the evidence"),
                    &pkg.map,
                );
            }
            Some(Outcome::Open { reason, diagnostic }) => refusals.refuse(
                5,
                Diagnostic::error(codes::VERIFY_REPLAY, o.span, format!("{profile_name} did not accept the selected evidence for `{}`: {}", o.id, reason.as_str()))
                    .with_note(format!("{} [{}]", diagnostic.message, diagnostic.code)),
            ),
            None => {}
        }
    }
    r.status("Saniwa", format!("replayed {selected_count} selected evidence objects with no cache and no search: {accepted} accepted"));
    if refusals.count == 0 && inconclusive > 0 {
        return Outcome3::Inconclusive;
    }
    certify::apply_replay(&mut regen, &g, &outcomes);
    for m in compare_parts(&regen, &presented, &[Part::Replay]) {
        refusals.refuse(5, m.to_diagnostic());
    }
    if let Some(refused) = refusals.refused() {
        return refused;
    }

    // Step 6: policies with the native checks pending.
    let package_policy = pkg.policy();
    if package_policy.digest() != presented.package_policy.digest {
        refusals.refuse(
            6,
            Diagnostic::error(ofuda::codes::FIELD_DIFFERS, Span::DUMMY, "Ofuda field `package_policy.digest` differs from the recomputed package policy")
                .with_note(format!("regenerated: {}", package_policy.digest()))
                .with_note(format!("presented:   {}", presented.package_policy.digest)),
        );
    }
    let signed = match crate::review::pin(ctx, &pkg).and_then(|_| crate::review::verify(ctx, &pkg, Some(&verifier_policy))) {
        Ok(signed) => signed,
        Err(d) => {
            refusals.refuse(6, d);
            return refusals.refused().unwrap_or(Outcome3::Inconclusive);
        }
    };
    let pending = certify::facts(&pkg, Rebuild::NotPerformed);
    let evaluate = |facts: &ofuda::Facts, o: &ofuda::Ofuda| -> [Verdict; 3] {
        [ofuda::evaluate_floor(o, facts), certify::reviewed_package_verdict(&pkg, o, facts, &signed),
            ofuda::policy::evaluate_reviewed(&verifier_policy, o, facts, &signed)]
    };
    // The native fields are not regenerated yet: evaluate the source-checkable predicates on
    // the regenerated certificate with the presented native record.
    let mut provisional = regen.clone();
    provisional.codegen = presented.codegen.clone();
    provisional.artifact = presented.artifact.clone();
    let verdicts = evaluate(&pending, &provisional);
    drop(provisional);
    let names = ["bootstrap floor", "package policy", "verifier policy"];
    let mut only_pending = true;
    for v in &verdicts {
        for reason in &v.reasons {
            if reason.code != ofuda::codes::REBUILD_PENDING {
                only_pending = false;
                refusals.refuse(6, reason.to_diagnostic());
            }
        }
    }
    if !only_pending || refusals.count > 0 {
        return refusals.refused().unwrap_or(Outcome3::Inconclusive);
    }
    r.status("Kotowari", format!("{}, {} and {} pass their source-checkable predicates", names[0], names[1], names[2]));

    // Verification must replay the presented evidence, not suggest switching profiles.
    let verified = match crate::compiler::admit(&pkg, &g, &outcomes, crate::report::GoalHints::default()) {
        Ok(verified) => verified,
        Err(open) => {
            refusals.all(6, &open.diagnostics);
            return refusals.refused().unwrap_or(Outcome3::Inconclusive);
        }
    };

    // Admission retains only the checked package. Release the proof bytes and
    // generated goals before allocating the rebuilt artifact.
    drop(outcomes);
    drop(g);

    // Step 7. Rebuild the artifact selected by the regenerated package kind.
    let (rebuilt_bytes, native) = if let Some(bytes) = library_core {
        (bytes, None)
    } else {
        let recipe = if options.no_native { None } else { crate::native::recipe().ok() };
        let Some(recipe) = recipe else {
            r.status("Kamotsu", "source-proof replay passed: the native tool environment is unavailable, so the native checks are pending; this is not an acceptance");
            r.record("verify", json!({ "outcome": "source-proof replay passed", "ofuda": ofuda_digest.to_string() }));
            return Outcome3::SourceProofReplayPassed;
        };
        let rebuilt = crate::native::WorkDir::create(&ctx.target().join("kamotsu/verify"))
            .map_err(|e| prove::one(codes::VERIFY_ARTIFACT_IO, format!("cannot stage verifier rebuild: {e}")))
            .and_then(|work| {
                let b = crate::native::build(&verified, Mode::Release, &recipe, work.path())?;
                let bytes = read_input(&b.path).map_err(|e| prove::one(codes::VERIFY_ARTIFACT_IO, format!("cannot read rebuilt artifact: {e}")))?;
                Ok((bytes, Some(b)))
            });
        match rebuilt {
            Ok(result) => result,
            Err(d) => {
                refusals.all(7, &d);
                return Outcome3::Refused { step: 7 };
            }
        }
    };
    // Compute the rebuilt identity once. Reproduction remains pending until
    // both the recorded digest and the presented bytes have matched.
    certify::apply_rebuild(&mut regen, &rebuilt_bytes, native.as_ref(), false);
    let same_as_recorded = regen.artifact.digest == presented.artifact.digest;
    let same_as_presented = match with_input(artifact_path, |file| artifact_difference(file, &rebuilt_bytes)) {
        Ok(None) => true,
        Ok(Some(note)) => {
            refusals.refuse(
                7,
                Diagnostic::error(codes::VERIFY_ARTIFACT, Span::DUMMY, "the rebuilt artifact differs from the presented artifact")
                    .with_note(note),
            );
            false
        }
        Err(e) => {
            refusals.refuse(7, Diagnostic::error(codes::VERIFY_ARTIFACT_IO, Span::DUMMY, format!("cannot read the presented artifact {}: {e}", artifact_path.display())));
            false
        }
    };
    let reproduced = same_as_recorded && same_as_presented;
    regen.codegen.reproducible = reproduced;
    for m in compare_parts(&regen, &presented, &[Part::Native]) {
        let mut d = m.to_diagnostic().with_note(format!("[{}]", codes::VERIFY_NATIVE));
        if m.field.starts_with("codegen.recipe") || m.field.starts_with("codegen.tools") {
            d = d.with_note(
                "steps 1–6 passed (source-proof replay), but the recipe or native tools this verifier selects do not match the recorded identities, so the native checks cannot be completed here",
            );
        }
        refusals.refuse(7, d);
    }
    if reproduced {
        let kind = if native.is_some() { "native code generated (trusted back end, stage S0)" } else { "canonical library Core regenerated" };
        r.status("Makotoc", format!("{kind}; the rebuild reproduced the recorded and the presented artifact byte for byte"));
    }

    // Step 8: the remaining predicates.
    let facts = certify::facts(&pkg, if reproduced { Rebuild::Reproduced } else { Rebuild::Differed });
    let verdicts = evaluate(&facts, &regen);
    for v in &verdicts {
        for reason in &v.reasons {
            refusals.refuse(8, reason.to_diagnostic());
        }
    }
    certify::apply_policy(&mut regen, package_policy.digest(), verdicts[1].pass);
    for m in compare_parts(&regen, &presented, &[Part::Policy]) {
        refusals.refuse(8, m.to_diagnostic());
    }
    if let Some(refused) = refusals.refused() {
        r.status("Kamotsu", format!("refused ({} reasons)", refusals.count));
        r.record("verify", json!({ "outcome": "refused", "reasons": refusals.count }));
        return refused;
    }
    let triple = Outcome3::Accepted { ofuda: ofuda_digest, artifact: presented.artifact.digest, policy: verifier_policy.digest() };
    r.services_assurance(&regen, pkg.program());
    r.status(
        "Kotowari",
        format!(
            "accepted: Ofuda {ofuda_digest}, artifact {}, policy {} — every regenerated field matched, {profile_name} accepted every goal, and all three policies passed (stage S0; see the Ofuda for the trusted base and assumptions)",
            presented.artifact.digest,
            verifier_policy.digest()
        ),
    );
    r.record(
        "verify",
        json!({ "outcome": "accepted", "reviewed": !signed.is_empty(), "ofuda": ofuda_digest.to_string(), "artifact": presented.artifact.digest.to_string(), "policy": verifier_policy.digest().to_string() }),
    );
    triple
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn artifact_comparison_checks_eof_and_reports_the_first_difference() {
        let rebuilt = vec![7; 2 * ARTIFACT_CHUNK];
        assert_eq!(artifact_difference(&[][..], &[]).unwrap(), None);
        assert_eq!(artifact_difference(&rebuilt[..], &rebuilt).unwrap(), None);
        let short = &rebuilt[1..];
        for (input, expected) in [(short, &rebuilt[..]), (&rebuilt[..], short)] {
            assert_eq!(artifact_difference(input, expected).unwrap().as_deref(), Some("the lengths differ"));
        }
        let mut changed = rebuilt.clone();
        changed[ARTIFACT_CHUNK] = 8;
        changed[ARTIFACT_CHUNK + 1] = 9;
        assert_eq!(
            artifact_difference(&changed[..], short).unwrap(),
            Some(format!("first differing byte at offset {ARTIFACT_CHUNK}")),
        );
        // Even if the file continues, only one extra byte is needed to reject it.
        let mut long = io::Cursor::new(&rebuilt);
        assert_eq!(artifact_difference(&mut long, &[7; 3]).unwrap().as_deref(), Some("the lengths differ"));
        assert_eq!(long.position(), 4);
    }

    #[test]
    fn artifact_comparison_handles_short_reads_and_propagates_io_errors() {
        let chunks = || (&b"abc"[..]).chain(&b"def"[..]);
        assert_eq!(artifact_difference(chunks(), b"abcdef").unwrap(), None);
        assert_eq!(artifact_difference(chunks(), b"abcdeg").unwrap().as_deref(), Some("first differing byte at offset 5"));

        struct Failed;
        impl Read for Failed {
            fn read(&mut self, _: &mut [u8]) -> io::Result<usize> {
                Err(io::Error::other("failed to check EOF"))
            }
        }
        assert!(artifact_difference(chunks().chain(Failed), b"abcdef").is_err());
    }

    #[cfg(unix)]
    #[test]
    fn verifier_inputs_must_be_regular_files() {
        assert_eq!(read_input(Path::new("/dev/null")).unwrap_err().kind(), io::ErrorKind::InvalidInput);
        assert_eq!(read_input(Path::new(".")).unwrap_err().kind(), io::ErrorKind::InvalidInput);
    }

    #[test]
    fn the_bundle_is_found_next_to_the_ofuda() {
        assert_eq!(bundle_dir(Path::new("target/release/transfer.ofuda")), PathBuf::from("target/release/transfer.evidence"));
        assert_eq!(bundle_dir(Path::new("x.ofuda")), PathBuf::from("x.evidence"));
    }

    #[test]
    fn outcomes_have_distinct_exit_codes() {
        let d = makoto_base::digest(DigestKind::Ofuda, b"");
        let codes = [
            Outcome3::Accepted { ofuda: d, artifact: d, policy: d }.exit_code(),
            Outcome3::SourceProofReplayPassed.exit_code(),
            Outcome3::Refused { step: 4 }.exit_code(),
            Outcome3::Inconclusive.exit_code(),
        ];
        assert_eq!(codes[0], 0);
        for i in 0..codes.len() {
            for j in i + 1..codes.len() {
                assert_ne!(codes[i], codes[j]);
            }
        }
    }

    #[test]
    fn a_missing_or_non_canonical_ofuda_is_refused_at_step_1() {
        let dir = std::env::temp_dir().join(format!("kamotsu-verify-unit-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let reporter = crate::Reporter::silent();
        let ctx = Ctx::new(dir.clone(), &reporter);
        let o = dir.join("p.ofuda");
        let a = dir.join("p");
        assert_eq!(verify(&ctx, &o, &a, None, &VerifyOptions::default()), Outcome3::Refused { step: 1 });
        std::fs::write(&o, b"{ }").unwrap();
        assert_eq!(verify(&ctx, &o, &a, None, &VerifyOptions::default()), Outcome3::Refused { step: 1 });
        // A verifier policy that does not parse refuses before anything is read.
        let p = dir.join("Kotowari.toml");
        std::fs::write(&p, "[policy]\nunknown = 1\n").unwrap();
        assert!(matches!(verify(&ctx, &o, &a, Some(&p), &VerifyOptions::default()), Outcome3::Refused { .. }));
        let _ = std::fs::remove_dir_all(&dir);
    }
}
