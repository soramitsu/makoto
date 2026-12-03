//! `kamotsu check`: parse, resolve, type-, mode-, ownership- and effect-check, lower to Core
//! and validate it, and take the source inventory. No proofs.

use super::{Ctx, FAILURE, SUCCESS};
use serde_json::json;

pub fn run(ctx: &Ctx) -> i32 {
    let Some(pkg) = ctx.load() else { return FAILURE };
    let p = pkg.program();
    let fns = p.fns.iter().filter(|f| f.intrinsic.is_none()).count();
    ctx.reporter.record(
        "check",
        json!({
            "package": pkg.manifest.name,
            "core": p.digest().map(|d| d.to_string()).unwrap_or_default(),
            "sources": pkg.inventory.tree.to_string(),
            "functions": fns,
            "spec_functions": p.spec_fns.len(),
            "lemmas": p.lemmas.len(),
            "examples": p.examples.len(),
        }),
    );
    ctx.reporter.status(
        "Kamotsu",
        format!(
            "check passed: {fns} functions, {} spec functions, {} lemmas, {} examples; no proofs were attempted",
            p.spec_fns.len(),
            p.lemmas.len(),
            p.examples.len()
        ),
    );
    SUCCESS
}
