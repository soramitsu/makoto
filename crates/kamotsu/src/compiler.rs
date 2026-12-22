//! Proof admission for the compiler and its package driver.
//!
//! Front-end checks produce Core for obligation generation and diagnostics. Only a package
//! whose regenerated obligations have all passed replay can enter the compiler back end.

use crate::codes;
use crate::commands::{exit_for, Ctx, FAILURE, INFRASTRUCTURE};
use crate::history::{Execution, Step};
use crate::package::Package;
use crate::proof_profile::Profile;
use crate::prove::{self, Generated, Outcome, ProveOptions};
use makoto_base::{Diagnostic, Diagnostics, Span};
use ofuda::ofuda::Status;
use ofuda::policy::ADMITTED_AXIOMS;

/// The exact checked package that passed proof replay. There is no public constructor.
pub struct VerifiedPackage<'a>(&'a Package);

impl<'a> VerifiedPackage<'a> {
    pub fn package(&self) -> &'a Package {
        self.0
    }

    pub fn program(&self) -> &'a makoto_core::Program {
        self.0.program()
    }
}

pub(crate) fn check_ledger(g: &Generated) -> Result<(), Diagnostics> {
    if g.obligations.ledger.is_empty() {
        return Ok(());
    }
    let mut errors = Diagnostics::new();
    for entry in &g.obligations.ledger {
        errors.error(
            codes::LEDGER_ENTRY,
            entry.span,
            format!(
                "assumption ledger: {} `{}`: {}",
                entry.kind.as_str(),
                entry.id,
                entry.statement
            ),
        );
    }
    Err(errors)
}

pub(crate) struct OpenGoals {
    pub diagnostics: Diagnostics,
    pub count: usize,
    pub inconclusive: usize,
}

impl OpenGoals {
    pub fn exit_status(&self) -> i32 {
        if self.count != 0 && self.inconclusive == self.count {
            INFRASTRUCTURE
        } else {
            FAILURE
        }
    }
}

/// Shared acceptance rule for fresh compiler proofs and independently replayed releases.
/// Callers inside the toolchain supply replay outcomes in the regenerated goal order.
pub(crate) fn admit<'a>(
    pkg: &'a Package,
    g: &Generated,
    outcomes: &[Option<Outcome>],
    mut hints: crate::report::GoalHints,
) -> Result<VerifiedPackage<'a>, OpenGoals> {
    if let Err(diagnostics) = check_ledger(g) {
        return Err(OpenGoals {
            diagnostics,
            count: 0,
            inconclusive: 0,
        });
    }
    let mut diagnostics = Diagnostics::new();
    let mut count = 0;
    let mut inconclusive = 0;
    if outcomes.len() != g.obligations.len() {
        diagnostics.error(codes::INTERNAL_MISMATCH, Span::DUMMY, "proof replay returned a different number of verdicts than the compiler generated goals");
        return Err(OpenGoals {
            diagnostics,
            count,
            inconclusive,
        });
    }
    for (obligation, outcome) in g.obligations.list.iter().zip(outcomes) {
        if prove::status(obligation, outcome.as_ref()) != Status::Proved {
            count += 1;
            inconclusive += usize::from(prove::inconclusive(outcome.as_ref()));
            diagnostics.push(hints.diagnostic(pkg, obligation, outcome.as_ref()));
        } else if let Some(Outcome::Accepted { axioms, .. }) = outcome {
            let extra: Vec<_> = axioms
                .iter()
                .map(String::as_str)
                .filter(|a| !ADMITTED_AXIOMS.contains(a))
                .collect();
            if !extra.is_empty() {
                count += 1;
                diagnostics.error(
                    codes::OPEN_OBLIGATION,
                    obligation.span,
                    format!(
                        "proof of `{}` uses unadmitted axioms: {}",
                        obligation.id,
                        extra.join(", "),
                    ),
                );
            }
        }
    }
    if diagnostics.has_errors() {
        Err(OpenGoals {
            diagnostics,
            count,
            inconclusive,
        })
    } else {
        Ok(VerifiedPackage(pkg))
    }
}

/// Prove the package during ordinary compilation. Native proof search needs no sidecars,
/// lockfile, C toolchain, or Lean installation. A package using the Lean profile can supply proofs
/// when the embedded checker cannot establish a goal.
pub fn check<'a>(ctx: &Ctx, pkg: &'a Package) -> Result<VerifiedPackage<'a>, i32> {
    check_recorded(ctx, pkg, None)
}

pub(crate) fn check_recorded<'a>(ctx: &Ctx, pkg: &'a Package, mut history: Option<&mut Execution>) -> Result<VerifiedPackage<'a>, i32> {
    if let Some(h) = history.as_deref_mut() {
        h.enter(Step::Goals);
    }
    let mut g = prove::generate_goals(pkg).map_err(|diagnostics| {
        ctx.diags(&diagnostics, &pkg.map);
        exit_for(&diagnostics)
    })?;
    if let Err(diagnostics) = check_ledger(&g) {
        ctx.diags(&diagnostics, &pkg.map);
        ctx.reporter.diagnostic(
            &Diagnostic::error(
                codes::COMPILATION_REFUSED,
                Span::DUMMY,
                "compilation refused: the package contains unproven assumptions",
            ),
            &pkg.map,
        );
        return Err(FAILURE);
    }

    let options = ProveOptions::for_profile(&ctx.root, Profile::Linear);
    let mut outcomes = Vec::new();
    let native = match attempt(ctx, pkg, &g, Profile::Linear, &options, &|_| true, history.as_deref_mut()) {
        Ok(attempted) => {
            outcomes = attempted;
            match admit(pkg, &g, &outcomes, ctx.reporter.goal_hints(Profile::Linear.name_for(&g))) {
                Ok(verified) => {
                    report_accepted(ctx, &g, Profile::Linear.name_for(&g));
                    return check_specification(ctx, verified, &g, history);
                }
                Err(open) => CompileFailure::Goals(open),
            }
        }
        Err(failure) => failure,
    };
    let (refusal, fallback) = if Profile::for_package(pkg, None) == Profile::Lean {
        // Each kernel replays evidence against the same regenerated program. Reuse a
        // successful per-goal native verdict only after native definition admission.
        let proved: std::collections::BTreeSet<String> = g
            .obligations
            .list
            .iter()
            .zip(&outcomes)
            .filter(|(o, result)| prove::status(o, result.as_ref()) == Status::Proved)
            .map(|(o, _)| o.id.clone())
            .collect();
        ctx.reporter.status(
            "Makotoc",
            format!(
                "using the Lean profile for {} remaining obligations",
                g.obligations.len() - proved.len()
            ),
        );
        let fallback = prove::load_scripts(pkg, &mut g, true)
            .map_err(CompileFailure::Base)
            .and_then(|()| {
                attempt(ctx, pkg, &g, Profile::Lean, &ProveOptions::for_package(&ctx.root), &|p| {
                    !proved.contains(&p.id)
                }, history.as_deref_mut())
            })
            .and_then(|mut lean| {
                for (result, native) in lean.iter_mut().zip(outcomes) {
                    if result.is_none() {
                        *result = native;
                    }
                }
                admit(pkg, &g, &lean, ctx.reporter.goal_hints(Profile::Lean.name_for(&g))).map_err(CompileFailure::Goals)
            });
        match fallback {
            Ok(verified) => {
                if proved.is_empty() {
                    report_accepted(ctx, &g, saniwa::evidence::PROFILE);
                } else {
                    report_accepted(
                        ctx,
                        &g,
                        &format!(
                            "{} native, {} Lean",
                            proved.len(),
                            g.obligations.len() - proved.len()
                        ),
                    );
                }
                return check_specification(ctx, verified, &g, history);
            }
            // If Lean could not start, the native verdicts still explain the refusal.
            // Once it ran, its merged verdicts identify every remaining open goal.
            Err(failure @ CompileFailure::Base(_)) if failure.exit_status() == INFRASTRUCTURE => {
                (native, Some(failure))
            }
            Err(failure) => (failure, None),
        }
    } else {
        (native, None)
    };
    ctx.diags(refusal.diagnostics(), &pkg.map);
    if refusal.diagnostics().iter().any(|d| d.code == codes::PLAN_NOT_APPROVED) {
        // The kernel changed during an approved run. That says nothing about the proofs.
        return Err(FAILURE);
    }
    let mut summary = Diagnostic::error(
        codes::COMPILATION_REFUSED,
        Span::DUMMY,
        "compilation refused: the required proofs could not all be established",
    );
    if let Some(failure) = fallback {
        if let Some(reason) = failure.diagnostics().iter().next() {
            summary = summary.with_note(format!(
                "Lean fallback: {} [{}]",
                reason.message, reason.code
            ));
        }
    }
    ctx.reporter.diagnostic(&summary, &pkg.map);
    Err(refusal.exit_status())
}

fn check_specification<'a>(
    ctx: &Ctx,
    verified: VerifiedPackage<'a>,
    g: &Generated,
    history: Option<&mut Execution>,
) -> Result<VerifiedPackage<'a>, i32> {
    if let Some(h) = history {
        h.enter(Step::Policy);
    }
    let pkg = verified.package();
    let reasons = crate::certify::source_specification_reasons(pkg, g);
    if reasons.is_empty() {
        return Ok(verified);
    }
    for reason in reasons {
        ctx.reporter.diagnostic(&reason.to_diagnostic(), &pkg.map);
    }
    ctx.reporter.diagnostic(
        &Diagnostic::error(
            codes::COMPILATION_REFUSED,
            Span::DUMMY,
            "compilation refused: the source specification policy did not pass",
        ),
        &pkg.map,
    );
    Err(FAILURE)
}

enum CompileFailure {
    Base(Diagnostics),
    Goals(OpenGoals),
}

impl CompileFailure {
    fn diagnostics(&self) -> &Diagnostics {
        match self {
            Self::Base(diagnostics) => diagnostics,
            Self::Goals(goals) => &goals.diagnostics,
        }
    }

    fn exit_status(&self) -> i32 {
        match self {
            Self::Base(diagnostics) => exit_for(diagnostics),
            Self::Goals(goals) => goals.exit_status(),
        }
    }
}

fn report_accepted(ctx: &Ctx, g: &Generated, profile: &str) {
    ctx.reporter.status(
        "Makotoc",
        format!(
            "proof replay accepted all {} obligations ({profile})",
            g.obligations.len()
        ),
    );
}

fn attempt(
    ctx: &Ctx,
    pkg: &Package,
    g: &Generated,
    profile: Profile,
    options: &ProveOptions,
    selected: &(dyn Fn(&prove::Plan) -> bool + Sync),
    mut history: Option<&mut Execution>,
) -> Result<Vec<Option<Outcome>>, CompileFailure> {
    let identity = profile.identity(g).map_err(CompileFailure::Base)?;
    pkg.check_compiler_profile(identity.kernel.build)
        .map_err(CompileFailure::Base)?;
    // A command whose gate approved a Lean kernel elaborates afresh and keeps no copy.
    // Every other command reuses and keeps the audited elaboration across proof edits.
    let base = profile
        .prepare(
            &ctx.target().join("kamotsu/base"),
            g,
            &identity.kernel.build,
            !crate::approval::approves_lean_kernel(),
            pkg.program(),
        )
        .map_err(CompileFailure::Base)?;
    if let Some(h) = history.as_deref_mut() {
        h.base(base.digest());
        h.enter(Step::Search);
        if profile == Profile::Lean {
            h.lean_attempt();
        }
    }
    let mut plans = profile.plans(pkg, g);
    let (mut outcomes, witness_run) = base.attempt(g, &plans, selected, options, &|_, _| {});
    if let Some(run) = &witness_run {
        run.report(ctx.reporter, pkg.name());
        if let Some(h) = history.as_deref_mut() { h.witnesses(run); }
    }
    let mut retry = std::collections::BTreeSet::new();
    for ((plan, obligation), outcome) in plans.iter_mut().zip(&g.obligations.list).zip(&outcomes) {
        if plan.stale.is_some() && outcome.as_ref().is_some_and(|result| !result.accepted()) {
            let portfolio = ukehi::default_script(pkg.program(), obligation);
            if portfolio != plan.script {
                plan.script = portfolio;
                retry.insert(plan.id.clone());
            }
        }
    }
    if !retry.is_empty() {
        let (second, _) = base.attempt(g, &plans, &|p| retry.contains(&p.id), options, &|_, _| {});
        for (outcome, result) in outcomes.iter_mut().zip(second) {
            if result.is_some() {
                *outcome = result;
            }
        }
    }
    // Lean ran for the last time in this command. A command that passed --expect-plan
    // now requires the installation to still be the approved kernel.
    if profile == Profile::Lean {
        if let Err(drift) = crate::approval::kernel_after_proofs(ctx, &identity, &base) {
            return Err(CompileFailure::Base(drift));
        }
    }
    if let Some(h) = history {
        h.enter(Step::Replay);
    }
    Ok(outcomes)
}

/// [0.2] The manifest's `[runtime]` values, or their defaults (ch. 05 §11.1), as the C back
/// end compiles them into the `main` of a program that runs under the host runtime. They are
/// part of the build. A program that does not start the host runtime ignores them, so a 0.1
/// program's C is unchanged.
pub(crate) fn runtime_of(pkg: &Package) -> makoto_cgen::Runtime {
    let config = pkg.manifest.runtime_config().unwrap_or(ofuda::RuntimeConfig::DEFAULT);
    makoto_cgen::Runtime { workers: config.workers, task_stack_kib: config.task_stack_kib, max_handles: config.max_handles }
}

/// [0.2] The `std` library the toolchain carries (ch. 05 §11.4, D-166): the `.mkt` files
/// directly under the workspace's `std/`, embedded by the build script from the same bytes
/// as the `std` identity digest. Empty while the tree has no `std/`.
pub(crate) const STD_FILES: &[(&str, &[u8])] = include!(concat!(env!("OUT_DIR"), "/std_files.rs"));

/// [0.2] The name of the carried library. A 0.2.0 package cannot depend on another package of
/// this name.
pub(crate) const STD_NAME: &str = "std";

/// [0.2] The carried `std` as the snapshot of a library package, linked into every 0.2.0
/// package like a path dependency named `std` and checked with the program at each use
/// (ch. 05 §11.4). `None` when the toolchain carries no `std`.
///
/// Its modules are the `.mkt` files that are not `.spec.mkt` or `.proof.mkt`. The contract
/// file `intrinsics.spec.mkt` is not linked as a module: it is the trusted contract source of
/// the intrinsic records, identified by `toolchain.intrinsic_contracts`. Its manifest is
/// [`std_manifest`]; the toolchain writes it, so it is the same in every build.
pub(crate) fn std_snapshot(files: &[(&str, &[u8])]) -> Option<Result<ofuda::Snapshot, crate::package::LoadError>> {
    let files: Vec<&(&str, &[u8])> = files.iter().filter(|(name, _)| *name != "intrinsics.spec.mkt").collect();
    if files.is_empty() {
        return None;
    }
    let modules: Vec<&str> = files
        .iter()
        .filter_map(|(name, _)| name.strip_suffix(".mkt"))
        .filter(|stem| !stem.ends_with(".spec") && !stem.ends_with(".proof"))
        .collect();
    let mut sources: Vec<(String, Vec<u8>)> = files.iter().map(|(name, bytes)| (format!("src/{name}"), bytes.to_vec())).collect();
    sources.push(("Kamotsu.toml".into(), std_manifest(&modules).into_bytes()));
    Some(ofuda::Snapshot::from_files(sources, None).map_err(|diagnostics| crate::package::LoadError { diagnostics, map: makoto_base::SourceMap::new() }))
}

/// [0.2] The manifest of the carried `std`: a 0.2.0 library under `makoto-linear/4` with every
/// verification property required and the eight capabilities granted. A program is charged
/// only for the effects it reaches.
pub(crate) fn std_manifest(modules: &[&str]) -> String {
    let modules: Vec<String> = modules.iter().map(|m| format!("{m:?}")).collect();
    format!(
        "[package]\nname = \"{STD_NAME}\"\nversion = \"0.2.0\"\nedition = \"2027\"\n\n\
         [toolchain]\nmakoto = \"0.2.0\"\nproof_profile = \"makoto-linear/4\"\n\n\
         [dependencies]\n\n[library]\nmodules = [{}]\n\n\
         [verification]\nmemory_safety = \"required\"\narithmetic_safety = \"required\"\n\
         functional_correctness = \"required\"\nconcurrency_safety = \"required\"\n\n\
         [capabilities]\n{}",
        modules.join(", "),
        ofuda::Capability::ALL.iter().map(|c| format!("{} = true\n", c.as_str())).collect::<String>()
    )
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod std_tests {
    use super::*;

    #[test]
    fn the_runtime_table_and_its_defaults_agree_with_the_back_end() {
        let d = ofuda::RuntimeConfig::DEFAULT;
        assert_eq!(makoto_cgen::Runtime::default(), makoto_cgen::Runtime { workers: d.workers, task_stack_kib: d.task_stack_kib, max_handles: d.max_handles });
    }

    #[test]
    fn the_carried_std_is_a_02_library_of_its_implementation_modules() {
        assert!(std_snapshot(&[]).is_none());
        assert!(std_snapshot(&[("intrinsics.spec.mkt", b"")]).is_none());
        let files: &[(&str, &[u8])] = &[
            ("cmp.mkt", b"pub fn max(a: u64, b: u64) -> u64 {\n    if a < b { b } else { a }\n}\n"),
            ("cmp.spec.mkt", b""),
            ("intrinsics.spec.mkt", b"spec"),
            ("vec.mkt", b""),
            ("vec.proof.mkt", b""),
        ];
        let snapshot = std_snapshot(files).unwrap().unwrap();
        let paths: Vec<&str> = snapshot.paths().collect();
        assert_eq!(paths, ["Kamotsu.toml", "src/cmp.mkt", "src/cmp.spec.mkt", "src/vec.mkt", "src/vec.proof.mkt"]);
        let text = String::from_utf8(snapshot.get("Kamotsu.toml").unwrap().to_vec()).unwrap();
        let manifest = ofuda::parse_manifest(&text, makoto_base::FileId(0)).unwrap();
        assert_eq!(manifest.name, STD_NAME);
        assert_eq!(manifest.language, ofuda::Language::V0_2);
        assert_eq!(manifest.library, Some(["cmp".to_string(), "vec".to_string()].into()));
        assert_eq!(manifest.capabilities.len(), 8);
        assert_eq!(manifest.runtime_config(), None);
        // The embedded list is the one the identity digest covers.
        let inventory = makoto_base::from_canonical(include_str!(concat!(env!("OUT_DIR"), "/std_sources.json"))).unwrap();
        assert_eq!(inventory.as_array().unwrap().len(), STD_FILES.len());
    }
}
