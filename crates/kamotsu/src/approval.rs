//! Plan approval (`--expect-plan`). An executing command computes the plan of the exact
//! operation it is about to run and compares its approval digest with a reviewed one
//! before any generator replay, proof search, replay or native compile.
//!
//! The approval digest binds the portable source plan digest to the identity of every
//! external tool the command may run: the measured native recipe when the command can
//! compile or link native code, and the measured Lean kernel when the proof profile in
//! effect is `saniwa/0.1`. A checked native build of a program whose sources name a TLS
//! or cryptographic host operation also links installed libraries; their header and
//! archive contents are part of its native identity. A tool the command never runs is an
//! explicit null. A required identity that cannot be measured leaves the plan
//! incomplete, and an incomplete plan satisfies no digest.

use crate::codes;
use crate::commands::Ctx;
use crate::package::plan::{HostInputs, KernelIdentity, NativeTools, PlanChange, PlanInputs, PlanRecord};
use crate::package::Replacement;
use crate::proof_profile::Profile;
use makoto_base::{Diagnostic, Diagnostics, Digest, SourceMap, Span};
use serde_json::json;
use std::path::{Path, PathBuf};

/// What the command line asks of a root's plan before it builds.
#[derive(Clone, Debug, Default)]
pub struct Request {
    /// Local replacements (`--replace NAME=PATH`).
    pub replace: Vec<Replacement>,
    /// The reviewed plan (`--expect-plan`).
    pub expect: Option<Expectation>,
    /// The reviewed interface set. This pin deliberately survives changes to function bodies.
    pub expected_review: Option<Digest>,
    /// Detached signatures from the verifier's reviewer set.
    pub reviews: Option<PathBuf>,
    /// Workspace signatures are grouped by the regenerated subject digest.
    pub workspace_reviews: bool,
    /// Explicit local rehearsal. Cannot waive any policy requirement.
    pub unreviewed: bool,
    /// Optional external verifier policy to enforce before publishing a release.
    pub release_policy: Option<PathBuf>,
}

#[derive(Clone, Debug)]
pub struct Expectation {
    /// The approved approval digest.
    pub digest: Digest,
    /// A record written by `plan --emit`. It names changed inputs only after its own
    /// recomputed approval digest equals the approved one.
    pub plan_file: Option<PathBuf>,
}

/// Whether an operation runs the native tools of the target recipe.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum NativeUse {
    Never,
    /// Only a binary root reaches native code generation.
    BinaryRoot,
    Always,
}

/// The operation whose plan is approved: the arguments of `kamotsu plan` that print it.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Operation {
    pub command: &'static str,
    pub release: bool,
    pub profile: Option<Profile>,
    pub locked: bool,
    pub native: NativeUse,
}

impl Operation {
    pub fn source(command: &'static str) -> Self {
        Self { command, release: false, profile: None, locked: false, native: NativeUse::Never }
    }

    pub fn build() -> Self {
        Self { native: NativeUse::BinaryRoot, ..Self::source("build") }
    }

    pub fn release(profile: Option<Profile>, locked: bool) -> Self {
        Self { command: "build --release", release: true, profile, locked, native: NativeUse::BinaryRoot }
    }

    pub fn test(native: bool) -> Self {
        if native {
            Self { native: NativeUse::Always, ..Self::source("test --native") }
        } else {
            Self::source("test")
        }
    }

    /// Whether this operation on a root of this kind may compile or link native code.
    pub fn native(&self, library: bool) -> bool {
        match self.native {
            NativeUse::Never => false,
            NativeUse::BinaryRoot => !library,
            NativeUse::Always => true,
        }
    }

    /// Whether the proof profile in effect may run the Lean kernel. Ordinary compilation
    /// falls back to it for a root whose lock or manifest selects `saniwa/0.1`.
    pub fn kernel(&self, inputs: &PlanInputs) -> bool {
        self.profile.unwrap_or(inputs.profile) == Profile::Lean
    }
}

/// Commands whose approval digests coincide for one root and one planned operation.
#[derive(Clone, Debug)]
pub(crate) struct Class {
    /// The `plan --emit --for` spellings that select this class.
    pub names: Vec<&'static str>,
    pub commands: Vec<&'static str>,
    pub native: bool,
    pub kernel: bool,
}

impl Class {
    pub fn commands(&self) -> String {
        self.commands.join(", ")
    }
}

/// The `--for` spellings of `plan --emit`.
pub const CLASS_NAMES: [&str; 4] = ["check", "build", "test-native", "release"];

/// The command classes of a planned operation. Classes with the same tool identities are
/// collapsed. Within one operation every class shares the proof profile.
pub(crate) fn classes(release: bool, library: bool, lean: bool) -> Vec<Class> {
    let commands: Vec<(&str, &str, bool)> = if release {
        vec![("release", "build --release", !library)]
    } else {
        vec![
            ("check", "check", false),
            ("check", "run", false),
            ("check", "test", false),
            ("build", "build", !library),
            ("test-native", "test --native", true),
        ]
    };
    let mut out: Vec<Class> = Vec::new();
    for (name, command, native) in commands {
        match out.iter_mut().find(|c| c.native == native) {
            Some(class) => {
                if !class.names.contains(&name) {
                    class.names.push(name);
                }
                class.commands.push(command);
            }
            None => out.push(Class { names: vec![name], commands: vec![command], native, kernel: lean }),
        }
    }
    out
}

/// The `kamotsu plan` invocation that prints the approval digests of an operation.
pub(crate) fn plan_command(release: bool, locked: bool, profile: Option<Profile>, replace: &[Replacement], measure: bool) -> String {
    let mut command = String::from("kamotsu plan");
    if release {
        command.push_str(" --release");
    }
    if locked {
        command.push_str(" --locked");
    }
    match profile {
        Some(Profile::Linear) => command.push_str(" --native-proofs"),
        Some(Profile::Lean) => command.push_str(" --lean-proofs"),
        None => {}
    }
    for r in replace {
        command.push_str(&format!(" --replace {}={}", r.package, r.directory.display()));
    }
    if measure {
        command.push_str(" --resolve-tools");
    }
    command
}

/// What `Unmeasured` calls the inputs a checked native build has beyond the recipe: the
/// installed libraries it links and the headers its host runtime reads.
pub(crate) const HOST_LIBRARIES: &str = "host libraries and host runtime headers of the checked native build";

/// Tool identities measured at most once per invocation.
pub(crate) struct Tools {
    /// What a checked native build of the planned root may need of the host runtime and
    /// of the installed libraries.
    host_needs: makoto_cgen::HostNeeds,
    native: Option<Result<NativeTools, Diagnostics>>,
    host: Option<Result<HostInputs, Diagnostics>>,
    kernel: Option<Result<KernelIdentity, Diagnostics>>,
}

impl Tools {
    pub fn new(inputs: &PlanInputs) -> Self {
        Self { host_needs: inputs.host_needs(), native: None, host: None, kernel: None }
    }

    /// The identity of the native recipe. `native::recipe` keeps its measurement for the
    /// process, so the command later builds with exactly these tools.
    pub fn native(&mut self, base: &PlanRecord) -> Result<NativeTools, Diagnostics> {
        let needs = base.bound_needs(self.host_needs);
        self.native
            .get_or_insert_with(|| crate::native::planned_recipe(base.services_recipe(), needs).map(|r| NativeTools::measured(&r)))
            .clone()
    }

    /// The installed libraries a checked native build links and the headers its host
    /// runtime reads, by content. A library that cannot be found, or a runtime that
    /// cannot be inventoried, is an error and never an empty identity.
    /// `native::planned_libraries` keeps its measurement for the process, so the command
    /// later compiles against these headers and links these bytes.
    pub fn host(&mut self, base: &PlanRecord) -> Result<HostInputs, Diagnostics> {
        let needs = base.bound_needs(self.host_needs);
        self.host
            .get_or_insert_with(|| crate::native::planned_libraries(base.release(), needs).and_then(|measured| HostInputs::measured(&measured)))
            .clone()
    }

    /// Whether the native identity of `record`'s operation includes the host runtime's
    /// headers and the installed libraries: a checked build of sources that name an
    /// operation of the external host runtime.
    pub fn binds_host_libraries(&self, record: &PlanRecord) -> bool {
        record.links_host_libraries() && !self.host_needs.is_empty()
    }

    /// The identity of the pinned Lean kernel, as an Ofuda would record it.
    pub fn kernel(&mut self) -> Result<KernelIdentity, Diagnostics> {
        self.kernel
            .get_or_insert_with(|| crate::identity::locate().map(|id| KernelIdentity::measured(&id.record)))
            .clone()
    }

    /// Whether each identity was measured, and with what result.
    pub fn native_measured(&self) -> Option<&Result<NativeTools, Diagnostics>> {
        self.native.as_ref()
    }

    pub fn host_measured(&self) -> Option<&Result<HostInputs, Diagnostics>> {
        self.host.as_ref()
    }

    pub fn kernel_measured(&self) -> Option<&Result<KernelIdentity, Diagnostics>> {
        self.kernel.as_ref()
    }

    /// `base` with the identities of a class, or the reasons the plan is incomplete.
    pub fn complete(&mut self, base: &PlanRecord, native: bool, kernel: bool) -> Result<PlanRecord, Unmeasured> {
        let mut record = base.clone();
        let mut missing = Unmeasured::default();
        if native {
            match self.native(base) {
                Ok(tools) => record.native = Some(tools),
                Err(d) => {
                    missing.identities.push("native compiler, linker, SDK and import inspector");
                    missing.diagnostics.extend(d);
                }
            }
            if self.binds_host_libraries(base) {
                match (self.host(base), &mut record.native) {
                    (Ok(host), Some(tools)) => tools.bind_host(host),
                    (Ok(_), None) => {}
                    (Err(d), _) => {
                        missing.identities.push(HOST_LIBRARIES);
                        missing.diagnostics.extend(d);
                    }
                }
            }
        }
        if kernel {
            match self.kernel() {
                Ok(identity) => record.kernel = Some(identity),
                Err(d) => {
                    missing.identities.push("Lean kernel");
                    missing.diagnostics.extend(d);
                }
            }
        }
        if missing.identities.is_empty() {
            Ok(record)
        } else {
            Err(missing)
        }
    }
}

/// Required identities that could not be measured.
#[derive(Default)]
pub(crate) struct Unmeasured {
    pub identities: Vec<&'static str>,
    pub diagnostics: Diagnostics,
}

impl Unmeasured {
    pub fn describe(&self) -> String {
        self.identities.join(" and ")
    }
}

const SHOWN_CHANGES: usize = 20;

fn refuse(ctx: &Ctx, message: String, notes: Vec<String>) {
    let mut diagnostic = Diagnostic::error(codes::PLAN_NOT_APPROVED, Span::DUMMY, message);
    for note in notes {
        diagnostic = diagnostic.with_note(note);
    }
    ctx.reporter.diagnostic(&diagnostic, &SourceMap::new());
}

/// Read a plan record and require that it is the approved plan.
fn approved_file(ctx: &Ctx, path: &Path, expected: Digest) -> Result<PlanRecord, ()> {
    let record = crate::verify::read_input(path)
        .map_err(|e| e.to_string())
        .and_then(|bytes| PlanRecord::parse(&bytes))
        .map_err(|e| {
            refuse(ctx, format!("cannot use plan record {}: {e}", path.display()), vec![]);
        })?;
    let actual = record.approval_digest();
    if actual != expected {
        refuse(
            ctx,
            format!(
                "{} is not the approved plan: its recomputed approval digest is {actual}, not {expected}",
                path.display()
            ),
            vec![
                "the record's own values determine its digest; an edited or outdated record cannot claim the approved digest".into(),
            ],
        );
        return Err(());
    }
    Ok(record)
}

/// The approved record to name changes against: the supplied file, else this root's
/// build history.
fn approved_record(ctx: &Ctx, expected: Digest, file: Option<PlanRecord>) -> (Option<PlanRecord>, Option<&'static str>) {
    match file {
        Some(file) => (Some(file), Some("plan-file")),
        None => match crate::history::approved_plan(ctx, expected) {
            Some(record) => (Some(record), Some("build-history")),
            None => (None, None),
        },
    }
}

/// Notes naming each changed input, first affected step first.
fn change_notes(changes: &[PlanChange], compared: Option<&str>, emit_hint: String) -> Vec<String> {
    let mut notes = Vec::new();
    for change in changes.iter().take(SHOWN_CHANGES) {
        let value = |v: &Option<String>| v.clone().unwrap_or_else(|| "absent".into());
        notes.push(format!(
            "{}: {} → {} (first affects {})",
            change.input,
            value(&change.old),
            value(&change.new),
            change.first_affected_step.name()
        ));
    }
    if changes.len() > SHOWN_CHANGES {
        notes.push(format!("{} more changed inputs are listed in the plan-approval record", changes.len() - SHOWN_CHANGES));
    }
    match compared {
        Some("plan-file") => notes.push("changes are relative to the supplied plan record".into()),
        Some(_) => notes.push("changes are relative to the approved plan recorded in this root's build history".into()),
        None => notes.push(format!(
            "no record of the approved plan is available here to name the changed inputs; write one with `{emit_hint}` and supply it with --plan-file"
        )),
    }
    notes
}

/// Name the class the approved digest belongs to when it is another class of this root.
/// Identities this command does not require are measured only now, after refusal is
/// certain, and only if they are available.
fn class_hints(ctx: &Ctx, op: Operation, inputs: &PlanInputs, record: &PlanRecord, expected: Digest, tools: &mut Tools) -> Vec<String> {
    if expected == record.digest() {
        return vec![format!(
            "{expected} is the source plan digest of this operation; --expect-plan takes the approval digest printed by `{}`",
            plan_command(op.release, op.locked, op.profile, &ctx.request.replace, true)
        )];
    }
    let mut candidates = vec![(op.release, op.profile, op.locked)];
    if op.release {
        candidates.push((false, None, false));
    } else {
        candidates.extend([(true, None, false), (true, None, true)]);
    }
    for (release, profile, locked) in candidates {
        let base = inputs.record(release, profile, locked);
        let lean = profile.unwrap_or(inputs.profile) == Profile::Lean;
        for class in classes(release, inputs.library(), lean) {
            let Ok(candidate) = tools.complete(&base, class.native, class.kernel) else { continue };
            if candidate.approval_digest() == expected {
                let required = classes(op.release, inputs.library(), op.kernel(inputs))
                    .into_iter()
                    .find(|c| c.commands.contains(&op.command))
                    .map(|c| c.commands())
                    .unwrap_or_else(|| op.command.to_owned());
                return vec![format!(
                    "{expected} is the approval digest of `{}` for this root; `{}` is approved only by the digest printed for `{required}` by `{}`",
                    class.commands(),
                    op.command,
                    plan_command(op.release, op.locked, op.profile, &ctx.request.replace, true)
                )];
            }
        }
    }
    Vec::new()
}

/// Compare this operation's plan with the approved digest and return the approved record
/// with its tool identities. Refusal happens before the compiler consumes the graph, so
/// no generator, prover or native compile has run.
pub(crate) fn gate(ctx: &Ctx, op: Operation, inputs: &PlanInputs) -> Result<PlanRecord, ()> {
    let expect = ctx.request.expect.as_ref().expect("the gate runs only with --expect-plan");
    let file = match &expect.plan_file {
        Some(path) => Some(approved_file(ctx, path, expect.digest)?),
        None => None,
    };
    let base = inputs.record(op.release, op.profile, op.locked);
    let (native, kernel) = (op.native(inputs.library()), op.kernel(inputs));
    let report = |actual: Option<Digest>, compared: Option<&str>, changes: &[PlanChange], unmeasured: &[&str]| {
        ctx.reporter.record(
            "plan-approval",
            json!({
                "root": base.root, "command": op.command,
                "expected": expect.digest, "actual": actual, "source_plan_digest": base.digest(),
                "native_required": native, "kernel_required": kernel,
                "matched": actual == Some(expect.digest), "complete": actual.is_some(),
                "unmeasured": unmeasured,
                "plan_file": expect.plan_file.as_ref().map(|p| p.display().to_string()),
                "compared_with": compared, "changes": changes,
            }),
        );
    };
    let mut tools = Tools::new(inputs);
    let record = match tools.complete(&base, native, kernel) {
        Ok(record) => record,
        Err(missing) => {
            ctx.diags(&missing.diagnostics, &SourceMap::new());
            refuse(
                ctx,
                format!(
                    "the plan of `{}` is incomplete: the identity of the {} cannot be measured on this host, so it cannot satisfy --expect-plan; nothing was built",
                    op.command,
                    missing.describe()
                ),
                vec!["a required tool identity is never replaced by null".into()],
            );
            report(None, None, &[], &missing.identities);
            return Err(());
        }
    };
    let actual = record.approval_digest();
    if actual == expect.digest {
        // The build that follows reads only the host inputs this record binds, which
        // are none for a record without the native identity or without host operations.
        let bound = if native && tools.binds_host_libraries(&base) { base.bound_needs(tools.host_needs) } else { makoto_cgen::HostNeeds::default() };
        crate::native::seal_host_libraries(base.release(), bound);
        *approved_kernel() = record.kernel.clone();
        ctx.reporter.status("Kamotsu", format!("approval digest {actual} matches --expect-plan"));
        report(Some(actual), None, &[], &[]);
        return Ok(record);
    }
    let (approved, compared) = approved_record(ctx, expect.digest, file);
    let changes = approved.as_ref().map(|a| record.changes_since(a)).unwrap_or_default();
    let mut notes = class_hints(ctx, op, inputs, &record, expect.digest, &mut tools);
    let class = classes(op.release, inputs.library(), kernel)
        .into_iter()
        .find(|c| c.commands.contains(&op.command))
        .and_then(|c| c.names.first().copied())
        .unwrap_or("build");
    let emit = format!(
        "{} --emit FILE --for {class}",
        plan_command(op.release, op.locked, op.profile, &ctx.request.replace, false)
    );
    notes.extend(change_notes(&changes, compared, emit));
    refuse(
        ctx,
        format!(
            "`{}` refused before building: its approval digest is {actual}, but --expect-plan approved {}",
            op.command, expect.digest
        ),
        notes,
    );
    report(Some(actual), compared, &changes, &[]);
    Err(())
}

/// The Lean kernel the passed gate of this command approved, when its class runs one.
fn approved_kernel() -> std::sync::MutexGuard<'static, Option<KernelIdentity>> {
    static APPROVED: std::sync::Mutex<Option<KernelIdentity>> = std::sync::Mutex::new(None);
    APPROVED.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
}

/// Whether this command passed a gate that approved a Lean kernel. Such a command
/// elaborates its replay base afresh and keeps no copy of it, as a release does. A base
/// cached by an earlier run was compiled under that run's one inventory, and a copy
/// published before the second inventory of this run would be trusted by a later run
/// even if this one is killed before it can refuse.
pub(crate) fn approves_lean_kernel() -> bool {
    approved_kernel().is_some()
}

/// Why the installation a proof run executed is not the approved kernel, if it is not.
/// `run` is the identity the run recorded, as its lock or Ofuda would hold it, and `now`
/// is a fresh inventory of the installation taken after the run's last use of it.
fn kernel_drift(approved: &KernelIdentity, run: &KernelIdentity, now: &Result<Digest, String>) -> Option<String> {
    if run != approved {
        return Some(format!(
            "the proof run recorded the kernel {} {} {}, and the plan approved {} {} {}",
            run.name, run.version, run.build, approved.name, approved.version, approved.build
        ));
    }
    match now {
        Ok(digest) if *digest == approved.build => None,
        Ok(digest) => Some(format!(
            "after the proof run the Lean installation measures {digest}, and the plan approved {}",
            approved.build
        )),
        Err(reason) => Some(format!(
            "after the proof run the Lean installation could not be measured again ({reason}), so it is not known to be the approved kernel {}",
            approved.build
        )),
    }
}

/// The second kernel check of a command that passed `--expect-plan`, made after the
/// last use of Lean in its proof run and before anything is admitted, locked, compiled
/// or published.
///
/// The gate and the run share one measurement: Saniwa inventories the installation once
/// per process, so comparing the run's record with the approved one cannot show a file
/// that changed after that inventory. This check therefore inventories the installation
/// again, at the same canonical directory the run executed, and refuses unless that
/// inventory and the run's record both equal the approved kernel. A change that is
/// undone before this inventory is not detected.
///
/// The run issued no receipt for `base`, the replay base it built, and kept no copy of
/// it ([`approves_lean_kernel`], [`crate::prove::build_base`]). A receipt is named by the
/// contents of a base, so another base with the same contents, such as a copy that a run
/// without approval cached, can hold one; a refusal withdraws it.
pub(crate) fn kernel_after_proofs(ctx: &Ctx, run: &ofuda::ofuda::Toolchain, base: &crate::proof_profile::ReplayBase) -> Result<(), Diagnostics> {
    let Some(approved) = approved_kernel().clone() else { return Ok(()) };
    let now = crate::identity::locate()
        .and_then(|identity| identity.saniwa.remeasure_kernel())
        .map_err(|d| d.iter().map(|x| x.message.clone()).collect::<Vec<_>>().join("; "));
    let drift = kernel_drift(&approved, &KernelIdentity::measured(run), &now);
    ctx.reporter.record(
        "kernel-recheck",
        json!({
            "approved": approved.build, "run": run.kernel.build,
            "measured": now.as_ref().ok(), "matched": drift.is_none(),
        }),
    );
    let Some(reason) = drift else {
        ctx.reporter.status("Kamotsu", format!("the Lean installation still measures the approved kernel {} after the proof run", approved.build));
        return Ok(());
    };
    let refusal = Diagnostic::error(
        codes::PLAN_NOT_APPROVED,
        Span::DUMMY,
        format!("refused after the proof run: the Lean kernel is not the one --expect-plan approved; {reason}"),
    )
    .with_note("the plan matched before the run; this second check found that the installation the proofs ran on changed since")
    .with_note("the verdicts of this run are discarded: nothing was admitted, locked, compiled or published")
    .with_note("the evidence cache may keep proof bytes this run produced; every later use replays them against that run's own base");
    let mut out = Diagnostics::new();
    match base.revoke() {
        Ok(false) => out.push(refusal.with_note("this run issued no receipt for its replay base and kept no copy of it, and no receipt was held for a base with the same contents")),
        Ok(true) => out.push(refusal.with_note(
            "this run issued no receipt for its replay base and kept no copy of it; a receipt held for a base with the same contents, such as a copy cached by a run without approval, is withdrawn (a later run that caches the same base issues it again)",
        )),
        Err(failure) => {
            out.push(refusal.with_note(
                "this run issued no receipt for its replay base and kept no copy of it; the receipt for a base with the same contents, if one is held, could not be withdrawn, so a copy with those contents may stay usable",
            ));
            out.extend(failure);
        }
    }
    Err(out)
}

/// `kamotsu plan --expect-plan`: whether the approved digest is the approval digest of a
/// command class of this plan, and if not, which inputs changed. `records` holds each
/// class with its completed record or the identities that could not be measured.
pub(crate) fn inspect(
    ctx: &Ctx,
    expect: &Expectation,
    op: (bool, bool, Option<Profile>),
    records: &[(Class, Result<PlanRecord, String>)],
    source: &PlanRecord,
) -> Result<(), ()> {
    let (release, locked, profile) = op;
    let file = match &expect.plan_file {
        Some(path) => Some(approved_file(ctx, path, expect.digest)?),
        None => None,
    };
    let matched = records
        .iter()
        .find(|(_, r)| r.as_ref().is_ok_and(|r| r.approval_digest() == expect.digest));
    let report = |matched: Option<&Class>, compared: Option<&str>, changes: &[PlanChange]| {
        ctx.reporter.record(
            "plan-approval",
            json!({
                "root": source.root, "command": "plan",
                "expected": expect.digest, "source_plan_digest": source.digest(),
                "matched": matched.is_some(),
                "approves": matched.map(|c| c.commands.clone()),
                "complete": records.iter().all(|(_, r)| r.is_ok()),
                "unmeasured": records.iter().filter_map(|(c, r)| r.as_ref().err().map(|e| json!({ "commands": c.commands, "identities": e }))).collect::<Vec<_>>(),
                "plan_file": expect.plan_file.as_ref().map(|p| p.display().to_string()),
                "compared_with": compared, "changes": changes,
            }),
        );
    };
    if let Some((class, _)) = matched {
        ctx.reporter.status(
            "Kamotsu",
            format!("{} is the approval digest of `{}` for this plan", expect.digest, class.commands()),
        );
        report(Some(class), None, &[]);
        return Ok(());
    }
    let (approved, compared) = approved_record(ctx, expect.digest, file);
    // Compare with the class whose tool identities the approved record names.
    let current = approved
        .as_ref()
        .and_then(|a| {
            records.iter().find_map(|(c, r)| {
                let r = r.as_ref().ok()?;
                (c.native == a.native.is_some() && c.kernel == a.kernel.is_some()).then_some(r)
            })
        })
        .or_else(|| records.iter().find_map(|(_, r)| r.as_ref().ok()))
        .unwrap_or(source);
    let changes = approved.as_ref().map(|a| current.changes_since(a)).unwrap_or_default();
    let mut notes = Vec::new();
    if expect.digest == source.digest() {
        notes.push(format!(
            "{} is the source plan digest; --expect-plan takes an approval digest",
            expect.digest
        ));
    }
    for (class, result) in records {
        if let Err(missing) = result {
            notes.push(format!(
                "the approval digest of `{}` is unavailable: the identity of the {missing} cannot be measured",
                class.commands()
            ));
        }
    }
    let emit = format!("{} --emit FILE --for CLASS", plan_command(release, locked, profile, &ctx.request.replace, false));
    notes.extend(change_notes(&changes, compared, emit));
    refuse(
        ctx,
        format!(
            "{} is not an approval digest of this plan of `{}`",
            expect.digest, source.root
        ),
        notes,
    );
    report(None, compared, &changes);
    Err(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::package::plan::tests::{fake_host_inputs, fake_tools, of_bls, of_files, sample};
    use makoto_cgen::HostNeeds;

    fn tools(host_needs: HostNeeds, host: Option<Result<HostInputs, Diagnostics>>) -> Tools {
        Tools { host_needs, native: Some(Ok(fake_tools())), host, kernel: None }
    }

    fn build() -> PlanRecord {
        PlanRecord { operation: "build".into(), ..sample() }
    }

    /// The checked classes of a root whose sources name an operation of the external
    /// host runtime carry what was measured for it: the headers that runtime reads, and
    /// the libraries of a cryptographic operation. No other class and no other root does.
    #[test]
    fn checked_native_classes_bind_the_measured_host_inputs() {
        let a = fake_host_inputs("approval-a", b"archive one", b"headers one").unwrap();
        let b = fake_host_inputs("approval-b", b"archive two", b"headers one").unwrap();
        let c = fake_host_inputs("approval-c", b"archive one", b"headers two").unwrap();
        let approval = |host: &HostInputs, needs: HostNeeds, base: &PlanRecord, native: bool| {
            let mut tools = tools(needs, Some(Ok(host.clone())));
            tools.complete(base, native, false).unwrap_or_else(|m| panic!("{}", m.describe()))
        };
        let (first, second, third) = (approval(&a, of_bls(), &build(), true), approval(&b, of_bls(), &build(), true), approval(&c, of_bls(), &build(), true));
        assert_eq!(first.native.as_ref().unwrap().host_libraries, a.libraries);
        assert_eq!(first.native.as_ref().unwrap().host_runtime, Some(a.runtime));
        // Another archive, and other bytes in a header of the runtime: each is another
        // approval, and the record names what changed.
        assert_ne!(first.approval_digest(), second.approval_digest());
        assert_eq!(second.changes_since(&first).into_iter().map(|c| c.input).collect::<Vec<_>>(), ["host library blst lib/libblst.a"]);
        assert_ne!(first.approval_digest(), third.approval_digest());
        assert_eq!(third.changes_since(&first).into_iter().map(|c| c.input).collect::<Vec<_>>(), ["host runtime headers"]);
        // `check`, `run` and `test` run no native tool, and a release compiles no host
        // runtime and links no installed library: their approvals are the same for all.
        for other in [&b, &c] {
            assert_eq!(approval(&a, of_bls(), &build(), false), approval(other, of_bls(), &build(), false));
            assert_eq!(approval(&a, of_bls(), &sample(), true), approval(other, of_bls(), &sample(), true));
        }
        assert_eq!(approval(&a, of_bls(), &build(), false).native, None);
        assert_eq!(approval(&a, of_bls(), &sample(), true).native, Some(fake_tools()));
        // A root that only opens files links no library. Its checked classes bind the
        // runtime's headers, which the approval before this field did not hold.
        let files = |headers: &[u8]| HostInputs { libraries: Vec::new(), runtime: makoto_base::digest(makoto_base::DigestKind::Tool, headers) };
        let (plain, changed) = (approval(&files(b"one"), of_files(), &build(), true), approval(&files(b"two"), of_files(), &build(), true));
        assert_eq!(plain.native.as_ref().unwrap().host_runtime, Some(files(b"one").runtime));
        assert!(plain.native.as_ref().unwrap().host_libraries.is_empty());
        assert_ne!(plain.approval_digest(), changed.approval_digest());
        assert_ne!(plain.approval_digest(), PlanRecord { native: Some(fake_tools()), ..build() }.approval_digest());
        assert_eq!(approval(&files(b"one"), of_files(), &sample(), true), approval(&files(b"two"), of_files(), &sample(), true));
        // The 0.2 embedded runtime release binds its headers under the /2
        // recipe. A changed measurement must invalidate the approval.
        let mut services = sample();
        services.recipe.as_mut().unwrap().0 = makoto_cgen::recipe::SERVICES_RECIPE_ID.into();
        let first = approval(&files(b"one"), of_files(), &services, true);
        let changed = approval(&files(b"two"), of_files(), &services, true);
        assert_ne!(first.approval_digest(), changed.approval_digest());
        assert_eq!(first.native.unwrap().host_runtime, Some(files(b"one").runtime));
        // A root whose sources name no such operation measures and binds nothing more.
        let mut none = tools(HostNeeds::default(), None);
        assert_eq!(none.complete(&build(), true, false).ok().unwrap().native, Some(fake_tools()));
        assert!(none.host_measured().is_none());
    }

    /// R11: the kernel identity the run recorded and a fresh inventory of the installation
    /// must both be the approved kernel.
    #[test]
    fn a_kernel_that_differs_after_the_proof_run_is_reported() {
        let kernel = |build: &[u8]| KernelIdentity {
            name: "lean4".into(),
            version: "4.30.0".into(),
            build: makoto_base::digest(makoto_base::DigestKind::Tool, build),
        };
        let approved = kernel(b"pinned");
        assert_eq!(kernel_drift(&approved, &approved, &Ok(approved.build)), None);
        // The run's record equals the approved one whenever both come from the one
        // measurement Saniwa keeps. Only the fresh inventory can show a later change.
        let changed = kernel(b"a file was added").build;
        let reason = kernel_drift(&approved, &approved, &Ok(changed)).expect("a changed installation");
        assert!(reason.contains(&changed.to_string()) && reason.contains(&approved.build.to_string()), "{reason}");
        let reason = kernel_drift(&approved, &approved, &Err("a file is unreadable".into())).expect("an unmeasurable installation");
        assert!(reason.contains("could not be measured again") && reason.contains("a file is unreadable"), "{reason}");
        // A run that recorded another kernel is refused whatever the installation holds now.
        let other = kernel(b"other");
        assert!(kernel_drift(&approved, &other, &Ok(approved.build)).expect("another recorded kernel").contains("recorded the kernel"));
        let version = KernelIdentity { version: "4.31.0".into(), ..approved.clone() };
        assert!(kernel_drift(&approved, &version, &Ok(approved.build)).is_some());
    }

    /// A required library that cannot be found leaves the plan incomplete.
    #[test]
    fn a_missing_host_library_is_never_replaced_by_null() {
        let missing = fake_host_inputs("approval-missing", b"", b"headers").unwrap_err();
        assert!(missing.iter().any(|d| d.message.contains("blst")), "{missing:?}");
        let mut tools = tools(of_bls(), Some(Err(missing)));
        let incomplete = tools.complete(&build(), true, false).err().expect("no record without the library");
        assert_eq!(incomplete.identities, [HOST_LIBRARIES]);
        assert!(!incomplete.diagnostics.is_empty());
        // The classes that link no installed library stay complete.
        assert!(tools.complete(&build(), false, false).is_ok());
        assert!(tools.complete(&sample(), true, false).is_ok());
        // The same holds for a runtime whose headers cannot be inventoried.
        let mut tools = self::tools(of_files(), Some(Err(crate::prove::one(crate::codes::NATIVE_UNAVAILABLE, "no compiler"))));
        assert_eq!(tools.complete(&build(), true, false).err().expect("no record without the headers").identities, [HOST_LIBRARIES]);
        assert!(tools.complete(&build(), false, false).is_ok());
    }
}
