//! `kamotsu audit`: Komainu's report — the capability grant, the effects each function
//! declares and charges, the effects reachable from the entry point, and the assumption
//! ledger (`kotowari/00-charter.md` §4.1, `kotowari/01-language.md` §5.2).
//!
//! Exit status 1 when the audit finds something every release refuses: a capability used but
//! not granted (already a check error), or a non-empty assumption ledger.

use super::{Ctx, FAILURE, SUCCESS};
use crate::codes;
use crate::package::capability_of;
use makoto_base::Diagnostic;
use serde_json::json;

pub fn run(ctx: &Ctx) -> i32 {
    let r = ctx.reporter;
    let Some(pkg) = ctx.load() else { return FAILURE };
    let names = |es: &[makoto_core::Effect]| es.iter().map(|e| capability_of(*e).as_str()).collect::<Vec<_>>();
    let granted: Vec<&str> = pkg.granted().iter().map(|c| c.as_str()).collect();
    let fx = &pkg.front.effects;
    let mut text = format!(
        "capabilities\n  granted:   [{}]\n  used:      [{}]\n  reachable: [{}]  (from main::main)\nfunctions\n",
        granted.join(", "),
        names(&fx.used).join(", "),
        names(&fx.reachable).join(", ")
    );
    for f in &fx.per_fn {
        text.push_str(&format!("  {}: uses [{}], charged [{}]\n", f.name, names(&f.declared).join(", "), names(&f.charged).join(", ")));
    }
    let ledger = match crate::prove::generate(&pkg) {
        Ok(g) => g.obligations.ledger,
        Err(d) => {
            ctx.diags(&d, &pkg.map);
            return FAILURE;
        }
    };
    text.push_str(&format!("assumption ledger: {} entries\n", ledger.len()));
    for e in &ledger {
        text.push_str(&format!("  {} {} at {}: {}\n", e.kind.as_str(), e.id, pkg.location(e.span).unwrap_or_else(|| "<generated>".into()), e.statement));
        r.diagnostic(
            &Diagnostic::error(codes::LEDGER_ENTRY, e.span, format!("assumption ledger: {} `{}`: {}", e.kind.as_str(), e.id, e.statement))
                .with_note("every release requires an empty ledger, whether or not the entry is used"),
            &pkg.map,
        );
    }
    r.text(text);
    r.record(
        "audit",
        json!({
            "granted": granted, "used": names(&fx.used), "reachable": names(&fx.reachable),
            "functions": fx.per_fn.iter().map(|f| json!({ "function": f.name.to_string(), "declared": names(&f.declared), "charged": names(&f.charged) })).collect::<Vec<_>>(),
            "ledger": ledger.iter().map(|e| json!({ "kind": e.kind.as_str(), "id": e.id, "span": pkg.location(e.span), "statement": e.statement })).collect::<Vec<_>>(),
        }),
    );
    r.status("Komainu", format!("capabilities confined to the grant; ledger has {} entries", ledger.len()));
    if ledger.is_empty() {
        SUCCESS
    } else {
        FAILURE
    }
}
