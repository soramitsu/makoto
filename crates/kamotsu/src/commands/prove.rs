//! `kamotsu prove [--item <path>] [--export <dir>] [--report <file>]`: enumerate obligations,
//! produce evidence from committed scripts and the baseline portfolio, replay it with Saniwa,
//! update the lock, and report open obligations (`kotowari/05-toolchain.md` §2, §4,
//! `kotowari/04-verification.md` §5).

use super::{exit_for, write_atomic, Ctx, FAILURE, INFRASTRUCTURE, SUCCESS};
use crate::codes;
use crate::proof_profile::Profile;
use ofuda::ofuda::Toolchain;
use crate::package::Package;
use crate::prove::{self, Generated, Outcome, Plan, ProveOptions};
use makoto_base::{Diagnostic, Diagnostics, Span};
use ofuda::{Lock, LockEntry, ObligationId};
use serde_json::json;
use std::collections::BTreeSet;
use std::path::PathBuf;

#[derive(Clone, Debug, Default)]
pub struct Args {
    pub profile: Option<Profile>,
    pub item: Option<String>,
    pub export: Option<PathBuf>,
    pub report: Option<PathBuf>,
}

/// Everything proving established.
pub struct Proved {
    pub g: Generated,
    pub identity: Toolchain,
    pub base_digest: makoto_base::Digest,
    pub plans: Vec<Plan>,
    /// One per obligation, in goal order; `None` where not attempted (`--item`).
    pub outcomes: Vec<Option<Outcome>>,
}

/// Generate obligations, build the replay base, and attempt every obligation selected by
/// `item` (all when `None`). Reports progress as components act.
pub fn prove_package(ctx: &Ctx, pkg: &Package, item: Option<&str>, options: &ProveOptions) -> Result<Proved, Diagnostics> {
    prove_with_profile(ctx, pkg, item, options, Profile::for_package(pkg, None))
}

fn prove_with_profile(ctx: &Ctx, pkg: &Package, item: Option<&str>, options: &ProveOptions, profile: Profile) -> Result<Proved, Diagnostics> {
    let r = ctx.reporter;
    let g = profile.generate(pkg)?;
    let scripted = g.obligations.list.iter().filter(|o| g.store.lookup(&o.id).is_some()).count();
    r.status(
        "Ukehi",
        format!(
            "generated {} obligations and their goals (definitions {}); {} have committed scripts",
            g.obligations.len(),
            g.bundle.definitions_digest,
            scripted
        ),
    );
    if let Some(item) = item {
        if !g.obligations.list.iter().any(|o| o.item == item) {
            return Err(prove::one(codes::UNKNOWN_ITEM, format!("`{item}` is not an item with obligations (expected `<module>::<item>`, e.g. `main::main`)")));
        }
    }
    let identity = profile.identity(&g)?;
    r.status("Saniwa", format!("using kernel {} {} (build {})", identity.kernel.name, identity.kernel.version, identity.kernel.build));
    let base = profile.prepare(&ctx.target().join("kamotsu/base"), &g, &identity.kernel.build, true, pkg.program())?;
    r.status("Saniwa", format!("prepared replay base {}", base.digest()));
    let plans = profile.plans(pkg, &g);
    for p in plans.iter().filter(|p| p.stale.is_some()) {
        if let Some((recorded, current)) = p.stale {
            r.diagnostic(
                &Diagnostic::warning(codes::STALE_SCRIPT, Span::DUMMY, format!("the script for `{}` was written for goal {recorded}; the goal is now {current}; retrying it", p.id)),
                &pkg.map,
            );
        }
    }
    let selected = |p: &Plan| item.is_none_or(|i| ofuda_item(&p.id) == i);
    let total = plans.iter().filter(|p| selected(p)).count();
    r.status("Producer", format!("producing evidence for {total} goals ({} at a time)", options.jobs));
    let progress = |p: &Plan, o: &Outcome| {
        let via = match &p.proof {
            ofuda::ProofRef::Script(_) => "script",
            ofuda::ProofRef::Portfolio(_) => "portfolio",
        };
        match o {
            Outcome::Accepted { axioms, cached, .. } => {
                let ax: Vec<&str> = axioms.iter().map(String::as_str).collect();
                r.status("Saniwa", format!("accepted {} ({via}{}; axioms: {})", p.id, if *cached { ", cached evidence" } else { "" }, if ax.is_empty() { "none".to_string() } else { ax.join(", ") }));
            }
            Outcome::Open { reason, diagnostic } => {
                r.status("Saniwa", format!("no accepted evidence for {} ({via}): {} [{}]", p.id, reason.as_str(), diagnostic.code));
            }
        }
    };
    let (outcomes, witness_run) = base.attempt(&g, &plans, &selected, options, &progress);
    if let Some(run) = &witness_run { run.report(r, pkg.name()); }
    Ok(Proved { g, identity, base_digest: base.digest(), plans, outcomes })
}

/// `<module>::<item>` of an obligation id.
pub fn ofuda_item(id: &str) -> &str {
    id.split('#').next().unwrap_or(id)
}

/// The lock entries regenerated from a proving run: every obligation (of `only`, when given),
/// with the proof that was accepted for it — `None` (not proved) when none was, or when it
/// was not attempted.
///
/// An *inconclusive* attempt (the host ran out: a producer stopped by the watchdog, no
/// sandbox, a replay that could not finish) says nothing about the goal, so it is never
/// recorded as a failed proof: the obligation keeps the entry of `previous` (the lock on
/// disk) when that lock was written by this toolchain for the same goal digest, and is
/// otherwise recorded as not yet proved.
pub fn lock_entries(p: &Proved, only: Option<&str>, previous: Option<&Lock>) -> Vec<LockEntry> {
    let previous = previous.filter(|l| l.toolchain == p.identity);
    p.g.obligations
        .list
        .iter()
        .zip(&p.g.bundle.goal_names)
        .zip(p.plans.iter().zip(&p.outcomes))
        .filter(|((o, _), _)| only.is_none_or(|i| o.item == i))
        .filter_map(|((o, goal), (plan, outcome))| {
            let id = ObligationId::parse(&o.id).ok()?;
            let proof = match outcome {
                Some(Outcome::Accepted { .. }) => Some(plan.proof.clone()),
                x if prove::inconclusive(x.as_ref()) => previous.and_then(|l| l.get(id.as_str())).filter(|e| e.goal == goal.digest).and_then(|e| e.proof.clone()),
                _ => None,
            };
            Some(LockEntry { id, goal: goal.digest, proof })
        })
        .collect()
}

/// The lock on disk, if there is one and it can be read.
pub fn previous_lock(pkg: &Package) -> Option<Result<Lock, Diagnostics>> {
    snapshot_lock(&pkg.snapshot)
}

pub(crate) fn snapshot_lock(snapshot: &ofuda::Snapshot) -> Option<Result<Lock, Diagnostics>> {
    snapshot.lock().map(|b| Lock::parse(&String::from_utf8_lossy(b), makoto_base::FileId(u32::MAX)))
}

/// A partial proof retains the existing lock header, so it must use the exact
/// same interpretation of the goals, including the closed-test opt-in.
fn item_profile(pkg: &Package, profile: Profile) -> &'static str {
    match profile {
        Profile::Lean => profile.as_str(),
        Profile::Linear if Profile::closed_tests(&pkg.snapshot, &pkg.manifest) => crate::native_proof::PROFILE_5,
        Profile::Linear => crate::native_proof::Version::of_rules(pkg.rules()).profile(),
    }
}

/// The lock a build that attempts every obligation as planned would record if every attempt
/// were accepted: what `--locked` compares before proving.
pub fn intended_lock(identity: &Toolchain, g: &Generated, plans: &[Plan]) -> Result<Lock, Diagnostic> {
    let entries = g
        .obligations
        .list
        .iter()
        .zip(&g.bundle.goal_names)
        .zip(plans)
        .filter_map(|((o, goal), plan)| Some(LockEntry { id: ObligationId::parse(&o.id).ok()?, goal: goal.digest, proof: Some(plan.proof.clone()) }))
        .collect();
    Lock::new(identity.clone(), entries)
}

pub fn run(ctx: &Ctx, args: &Args) -> i32 {
    let r = ctx.reporter;
    let Some(pkg) = ctx.load() else { return FAILURE };
    // `prove` takes the verdict of the replay the producer ran before it returned the bytes
    // it keeps; a release replays them again, and `verify` replays what was bundled.
    let profile = Profile::for_package(&pkg, args.profile);
    let options = ProveOptions { replay_produced: false, ..ProveOptions::for_profile(&ctx.root, profile) };
    let previous = match previous_lock(&pkg) {
        Some(Ok(lock)) if args.item.is_some() && lock.toolchain.saniwa_profile != item_profile(&pkg, profile) => {
            r.diagnostic(&Diagnostic::error(codes::LOCK_STALE, Span::DUMMY,
                "changing the proof profile requires proving the full package"), &pkg.map);
            return FAILURE;
        }
        Some(Ok(lock)) => Some(lock),
        Some(Err(d)) if args.item.is_some() => {
            ctx.diags(&d, &pkg.map);
            return FAILURE;
        }
        // A full proof may replace an unreadable lock.
        Some(Err(_)) | None => None,
    };
    let proved = match prove_with_profile(ctx, &pkg, args.item.as_deref(), &options, profile) {
        Ok(p) => p,
        Err(d) => {
            ctx.diags(&d, &pkg.map);
            return exit_for(&d);
        }
    };

    // The lock (ch. 05 §4): every obligation of the package has an entry. `--item` rewrites
    // only the selected item's entries of the lock on disk; with no lock on disk there are no
    // other entries to keep, so it writes the complete lock — what a full `prove` that proved
    // only this item would write: the other obligations are recorded as not yet proved.
    let lock_path = ctx.root.join("Kamotsu.lock");
    let mut note = None;
    let new_lock = match (&args.item, &previous) {
        (None, _) => Lock::new(proved.identity.clone(), lock_entries(&proved, None, previous.as_ref())),
        (Some(item), Some(old)) => old.with_item_replaced(item, lock_entries(&proved, Some(item), Some(old))),
        (Some(item), None) => {
            let entries = lock_entries(&proved, None, None);
            let others = proved.g.obligations.list.iter().filter(|o| o.item != *item).count();
            note = Some(format!("there was no Kamotsu.lock: wrote the complete lock; only `{item}` was attempted, and the other {others} obligations are recorded as not yet proved"));
            Lock::new(proved.identity.clone(), entries)
        }
    };
    match new_lock {
        Ok(mut lock) => {
            // A partial proof keeps the previous package-wide pins, just as it keeps
            // the toolchain identity and the unselected entries.
            if args.item.is_none() || previous.is_none() {
                pkg.pin_dependencies(&mut lock);
            }
            if let Err(e) = write_atomic(&lock_path, lock.to_text().as_bytes()) {
                r.diagnostic(&Diagnostic::error(codes::IO, Span::DUMMY, format!("cannot write Kamotsu.lock: {e}")), &pkg.map);
                return FAILURE;
            }
            r.status("Kamotsu", format!("wrote Kamotsu.lock ({} entries)", lock.entries().len()));
            if let Some(n) = note {
                r.status("Kamotsu", n);
            }
        }
        Err(d) => {
            r.diagnostic(&d, &pkg.map);
            return FAILURE;
        }
    }

    // Stale scripts that were accepted again get their recorded digest rewritten.
    let mut rewrites: Vec<(String, String, makoto_base::Digest)> = Vec::new();
    for (plan, outcome) in proved.plans.iter().zip(&proved.outcomes) {
        if let (Some((_, current)), Some(Outcome::Accepted { .. }), Some(file)) = (plan.stale, outcome, &plan.file) {
            rewrites.push((file.clone(), plan.id.clone(), current));
        }
    }
    let files: BTreeSet<String> = rewrites.iter().map(|(f, _, _)| f.clone()).collect();
    for f in files {
        if pkg.borrowed_scripts.contains(&f) {
            r.status("Kamotsu", format!("accepted stale script {f}; run prove in its owning library to refresh the header"));
            continue;
        }
        let Some(mut text) = pkg.text(&f) else { continue };
        for (_, id, d) in rewrites.iter().filter(|(ff, _, _)| *ff == f) {
            if let Some(t) = ukehi::rewrite_digest(&text, id, d) {
                text = t;
            }
        }
        match super::atomic::write_source(&ctx.root, &f, text.as_bytes()) {
            Ok(()) => r.status("Kamotsu", format!("updated the recorded goal digests in {f}")),
            Err(e) => r.diagnostic(&Diagnostic::error(codes::IO, Span::DUMMY, format!("cannot rewrite {f}: {e}")), &pkg.map),
        }
    }

    // Open obligations.
    let mut hints = r.goal_hints(profile.name_for(&proved.g));
    let mut open = 0;
    let mut inconclusive = 0;
    for ((o, outcome), plan) in proved.g.obligations.list.iter().zip(&proved.outcomes).zip(&proved.plans) {
        if args.item.as_deref().is_some_and(|i| o.item != i) {
            continue;
        }
        if crate::prove::status(o, outcome.as_ref()) != ofuda::ofuda::Status::Proved {
            open += 1;
            if prove::inconclusive(outcome.as_ref()) {
                inconclusive += 1;
            }
            r.diagnostic(&hints.diagnostic(&pkg, o, outcome.as_ref()), &pkg.map);
        }
        r.record(
            "obligation",
            json!({
                "id": o.id, "class": o.class.as_str(), "span": pkg.location(o.span),
                "status": crate::prove::status(o, outcome.as_ref()).as_str(),
                "reason": match outcome { Some(Outcome::Open { reason, .. }) => Some(reason.as_str()), None => Some("no_evidence"), _ => None },
                "proof": plan.proof.to_string(),
            }),
        );
    }
    for e in &proved.g.obligations.ledger {
        r.diagnostic(
            &Diagnostic::warning(codes::LEDGER_ENTRY, e.span, format!("assumption ledger: {} `{}`: {}", e.kind.as_str(), e.id, e.statement))
                .with_note("`prove` reports conditional proof results; compilation requires an empty ledger"),
            &pkg.map,
        );
    }

    // Reports.
    if let Some(path) = &args.report {
        let verdicts = crate::prove::verdicts(&proved.g, &proved.outcomes);
        let report = ukehi::proof_report(pkg.program(), &proved.g.obligations, &proved.g.bundle, &verdicts, Some(&pkg.map));
        let text = serde_json::to_string_pretty(&report).unwrap_or_default();
        if let Err(e) = std::fs::write(path, text + "\n") {
            r.diagnostic(&Diagnostic::error(codes::IO, Span::DUMMY, format!("cannot write the proof report: {e}")), &pkg.map);
            return FAILURE;
        }
        r.status("Ukehi", format!("wrote the proof report {}", path.display()));
    }
    if let Some(dir) = &args.export {
        if let Err(e) = export(&pkg, &proved, dir, args.item.as_deref()) {
            r.diagnostic(&e, &pkg.map);
            return FAILURE;
        }
        r.status("Ukehi", format!("wrote {open} AI-protocol requests to {}", dir.display()));
    }
    let n = proved.outcomes.iter().filter(|o| o.is_some()).count();
    let detail = if inconclusive > 0 { format!(" ({inconclusive} of them inconclusive: the host ran out, no verdict on the goal)") } else { String::new() };
    r.status("Kamotsu", format!("{} of {n} attempted obligations proved; {open} open{detail}", n - open));
    if open == 0 {
        SUCCESS
    } else if open == inconclusive {
        // Nothing was decided about the open obligations: infrastructure, not a verdict.
        INFRASTRUCTURE
    } else {
        FAILURE
    }
}

/// `--export <dir>`: one `makoto.ai_request.v0` file per open obligation.
fn export(pkg: &Package, p: &Proved, dir: &std::path::Path, item: Option<&str>) -> Result<(), Diagnostic> {
    std::fs::create_dir_all(dir).map_err(|e| Diagnostic::error(codes::IO, Span::DUMMY, format!("cannot create {}: {e}", dir.display())))?;
    for (o, outcome) in p.g.obligations.list.iter().zip(&p.outcomes) {
        if item.is_some_and(|i| o.item != i) || crate::prove::status(o, outcome.as_ref()) == ofuda::ofuda::Status::Proved {
            continue;
        }
        let residue = match outcome {
            Some(Outcome::Open { diagnostic, .. }) => diagnostic.notes.first().cloned(),
            _ => None,
        };
        let history: Vec<serde_json::Value> = match outcome {
            Some(Outcome::Open { reason, diagnostic }) => vec![json!({ "reason": reason.as_str(), "code": diagnostic.code, "message": diagnostic.message })],
            _ => Vec::new(),
        };
        let Some(req) = ukehi::ai_request(pkg.program(), &p.g.obligations, &p.g.bundle, &o.id, Some(&pkg.map), residue.as_deref(), &history) else { continue };
        let name: String = o.id.chars().map(|c| if c.is_ascii_alphanumeric() || c == '.' || c == '_' || c == '-' { c } else { '_' }).collect();
        let text = serde_json::to_string_pretty(&req).unwrap_or_default();
        std::fs::write(dir.join(format!("{name}.json")), text + "\n").map_err(|e| Diagnostic::error(codes::IO, Span::DUMMY, format!("cannot write a request: {e}")))?;
    }
    Ok(())
}
