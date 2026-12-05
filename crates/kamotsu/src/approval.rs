//! Plan approval (`--expect-plan`). An executing command computes the plan of the exact
//! operation it is about to run and compares its approval digest with a reviewed one
//! before any generator replay, proof search, replay or native compile.
//!
//! The approval digest binds the portable source plan digest to the identity of every
//! external tool the command may run: the measured native recipe when the command can
//! compile or link native code, and the measured Lean kernel when the proof profile in
//! effect is `saniwa/0.1`. A tool the command never runs is an explicit null. A required
//! identity that cannot be measured leaves the plan incomplete, and an incomplete plan
//! satisfies no digest.

use crate::codes;
use crate::commands::Ctx;
use crate::package::plan::{KernelIdentity, NativeTools, PlanChange, PlanInputs, PlanRecord};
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

/// Tool identities measured at most once per invocation.
#[derive(Default)]
pub(crate) struct Tools {
    native: Option<Result<NativeTools, Diagnostics>>,
    kernel: Option<Result<KernelIdentity, Diagnostics>>,
}

impl Tools {
    /// The identity of the native recipe. `native::recipe` keeps its measurement for the
    /// process, so the command later builds with exactly these tools.
    pub fn native(&mut self) -> Result<NativeTools, Diagnostics> {
        self.native
            .get_or_insert_with(|| crate::native::recipe().map(|r| NativeTools::measured(&r)))
            .clone()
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

    pub fn kernel_measured(&self) -> Option<&Result<KernelIdentity, Diagnostics>> {
        self.kernel.as_ref()
    }

    /// `base` with the identities of a class, or the reasons the plan is incomplete.
    pub fn complete(&mut self, base: &PlanRecord, native: bool, kernel: bool) -> Result<PlanRecord, Unmeasured> {
        let mut record = base.clone();
        let mut missing = Unmeasured::default();
        if native {
            match self.native() {
                Ok(tools) => record.native = Some(tools),
                Err(d) => {
                    missing.identities.push("native compiler, linker, SDK and import inspector");
                    missing.diagnostics.extend(d);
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

    /// `base` with the identities of a class if every one is already measured.
    fn measured(&self, base: &PlanRecord, native: bool, kernel: bool) -> Option<PlanRecord> {
        let mut record = base.clone();
        if native {
            record.native = Some(self.native.as_ref()?.as_ref().ok()?.clone());
        }
        if kernel {
            record.kernel = Some(self.kernel.as_ref()?.as_ref().ok()?.clone());
        }
        Some(record)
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
    let record = std::fs::read(path)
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
            if class.native {
                let _ = tools.native();
            }
            if class.kernel {
                let _ = tools.kernel();
            }
            let Some(candidate) = tools.measured(&base, class.native, class.kernel) else { continue };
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
    let mut tools = Tools::default();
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
