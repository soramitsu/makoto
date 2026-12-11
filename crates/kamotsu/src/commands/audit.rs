//! `kamotsu audit`: Komainu's report — the capability grant, the effects each function
//! declares and charges, the effects reachable from the entry point, and the assumption
//! ledger (`kotowari/00-charter.md` §4.1, `kotowari/01-language.md` §5.2). [0.2] Every set
//! names any of the eight capabilities, in ascending name order (ch. 05 §11.4).
//!
//! With an index, check the root's locked source identities for registry notices first.

use super::{Ctx, FAILURE, SUCCESS};
use crate::codes;
use crate::package::capability_of;
use crate::report::Format;
use crate::sources::commands::{audit_index, RegistryAudit};
use crate::sources::SourceLock;
use makoto_base::{Diagnostic, Digest, SourceMap, Span};
use serde_json::{json, Value};
use std::path::Path;

pub fn run(ctx: &Ctx) -> i32 {
    audit(ctx, None)
}

pub fn run_with_index(ctx: &Ctx, path: &Path, expected: Option<Digest>) -> i32 {
    match audit_index(&ctx.root, path, expected) {
        Ok(registry) => audit(ctx, Some(registry)),
        Err(message) => {
            ctx.reporter.diagnostic(&Diagnostic::error(codes::SOURCE, Span::DUMMY, message), &SourceMap::new());
            run(ctx);
            FAILURE
        }
    }
}

fn audit(ctx: &Ctx, indexed: Option<(RegistryAudit, SourceLock)>) -> i32 {
    let r = ctx.reporter;
    let package = if let Some((registry, lock)) = &indexed {
        if r.format() == Format::Human {
            r.text(format!("registry {} ({}): {} findings\n", registry.name, registry.index_digest, registry.findings.len()));
            for finding in &registry.findings {
                r.text(format!("  {finding}\n"));
            }
        }
        ctx.report_load(crate::package::load_from_sources(lock, &ctx.root, Some(&ctx.root)))
    } else {
        ctx.load()
    };
    let Some((mut report, ledger_size)) = package.and_then(|pkg| capabilities(ctx, &pkg)) else {
        if let Some((registry, _)) = indexed {
            r.record("audit", json!({"registry":registry}));
        }
        return FAILURE;
    };
    let mut clean = ledger_size == 0;
    if let Some((registry, _)) = indexed {
        clean &= registry.findings.is_empty();
        report["registry"] = json!(registry);
    }
    r.record("audit", report);
    r.status("Komainu", format!("capabilities confined to the grant; ledger has {ledger_size} entries"));
    if clean { SUCCESS } else { FAILURE }
}

fn capabilities(ctx: &Ctx, pkg: &crate::Package) -> Option<(Value, usize)> {
    let r = ctx.reporter;
    // The eight capabilities of 0.2 in their canonical (ascending name) order, the order of
    // `granted` and of the certificate's sets (ch. 05 §11.4); a 0.1 package has only `io`.
    let names = |es: &[makoto_core::Effect]| {
        es.iter().map(|e| capability_of(*e)).collect::<std::collections::BTreeSet<_>>().into_iter().map(|c| c.as_str()).collect::<Vec<_>>()
    };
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
    let ledger = match crate::prove::generate_goals(pkg) {
        Ok(g) => g.obligations.ledger,
        Err(d) => {
            ctx.diags(&d, &pkg.map);
            return None;
        }
    };
    text.push_str(&format!("assumption ledger: {} entries\n", ledger.len()));
    for e in &ledger {
        text.push_str(&format!("  {} {} at {}: {}\n", e.kind.as_str(), e.id, pkg.location(e.span).unwrap_or_else(|| "<generated>".into()), e.statement));
        r.diagnostic(
            &Diagnostic::error(codes::LEDGER_ENTRY, e.span, format!("assumption ledger: {} `{}`: {}", e.kind.as_str(), e.id, e.statement))
                .with_note("the compiler requires an empty ledger, whether or not the entry is used"),
            &pkg.map,
        );
    }
    r.text(text);
    Some((
        json!({
            "granted": granted, "used": names(&fx.used), "reachable": names(&fx.reachable),
            "functions": fx.per_fn.iter().map(|f| json!({ "function": f.name.to_string(), "declared": names(&f.declared), "charged": names(&f.charged) })).collect::<Vec<_>>(),
            "ledger": ledger.iter().map(|e| json!({ "kind": e.kind.as_str(), "id": e.id, "span": pkg.location(e.span), "statement": e.statement })).collect::<Vec<_>>(),
        }),
        ledger.len(),
    ))
}
