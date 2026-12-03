//! `kamotsu explain <obligation-id>`: the obligation's claim in source terms and in the logic,
//! the facts in scope, and its provenance and status as the lock records them. `explain`
//! replays nothing: the recorded status is what `kamotsu prove` last established.

use super::{Ctx, FAILURE, SUCCESS};
use crate::codes;
use makoto_base::{Diagnostic, FileId, Span};
use serde_json::json;

pub fn run(ctx: &Ctx, id: &str) -> i32 {
    let r = ctx.reporter;
    let Some(pkg) = ctx.load() else { return FAILURE };
    let g = match crate::prove::generate(&pkg) {
        Ok(g) => g,
        Err(d) => {
            ctx.diags(&d, &pkg.map);
            return FAILURE;
        }
    };
    let Some(text) = ukehi::explain(pkg.program(), &g.obligations, &g.bundle, id, Some(&pkg.map)) else {
        r.diagnostic(&Diagnostic::error(codes::UNKNOWN_OBLIGATION, Span::DUMMY, format!("`{id}` is not an obligation of this package")).with_note("`kamotsu prove` lists every obligation"), &pkg.map);
        return FAILURE;
    };
    let goal = g.bundle.goal(id).map(|x| x.digest);
    let plans = crate::prove::plan(&pkg, &g);
    let plan = plans.iter().find(|p| p.id == id);
    let lock = pkg.snapshot.lock().and_then(|b| ofuda::Lock::parse(&String::from_utf8_lossy(b), FileId(u32::MAX)).ok());
    let recorded = lock.as_ref().and_then(|l| l.get(id).cloned());
    let status = match (&recorded, goal) {
        (Some(e), Some(gd)) if e.goal == gd => match &e.proof {
            Some(p) => format!("the lock records a proof by {p} for this goal (explain replays nothing; `kamotsu prove` re-checks)"),
            None => "the lock records no accepted proof for this goal: open".to_string(),
        },
        (Some(_), _) => "the lock entry was written for a different goal: stale; run `kamotsu prove`".to_string(),
        (None, _) => "not in the lock; run `kamotsu prove`".to_string(),
    };
    let provenance = match plan {
        Some(p) => match &p.file {
            Some(f) => format!("script in {f}{}", if p.stale.is_some() { " (stale)" } else { "" }),
            None => format!("no committed script; attempted with `{}` (portfolio {})", p.script, crate::identity::PORTFOLIO),
        },
        None => String::new(),
    };
    r.text(format!("{text}  status: {status}\n  provenance: {provenance}\n"));
    r.record("explain", json!({ "id": id, "goal": goal.map(|d| d.to_string()), "status": status, "provenance": provenance }));
    SUCCESS
}
