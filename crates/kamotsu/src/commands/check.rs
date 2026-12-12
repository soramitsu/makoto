//! `kamotsu check`: check the source, lower to Core and establish every proof obligation.
//!
//! `kamotsu check --strict-dependencies` first measures R14 (`kotowari/05-toolchain.md` §3.2)
//! over every package of the root's graph as if each had opted in, then checks the root as
//! usual, unless a package that opted in has findings, which `check` refuses. Findings never
//! stop the measurement; the status is a failure when there is a finding, when a package
//! could not be measured, or when the ordinary check fails.

use super::{Ctx, FAILURE, SUCCESS};
use crate::approval::Operation;
use crate::package::strict::{Measurement, Rule};
use crate::package::{Package, Stopped};
use crate::report::Format;
use serde_json::json;

pub fn run(ctx: &Ctx) -> i32 {
    let Some(pkg) = ctx.load_for(Operation::source("check")) else { return FAILURE };
    prove(ctx, &pkg)
}

fn prove(ctx: &Ctx, pkg: &Package) -> i32 {
    let verified = match crate::compiler::check(ctx, pkg) {
        Ok(verified) => verified,
        Err(status) => return status,
    };
    let p = verified.program();
    let fns = p.fns.iter().filter(|f| f.intrinsic.is_none()).count();
    ctx.reporter.record(
        "check",
        json!({
            "package": pkg.manifest.name,
            "core": p.digest().map(|d| d.to_string()).unwrap_or_default(),
            "sources": pkg.inventory.tree.to_string(),
            "review_digest": crate::review::candidate(pkg),
            "functions": fns,
            "spec_functions": p.spec_fns.len(),
            "lemmas": p.lemmas.len(),
            "examples": p.examples.len(),
        }),
    );
    ctx.reporter.status(
        "Kamotsu",
        format!(
            "check passed: {fns} functions, {} spec functions, {} lemmas, {} examples",
            p.spec_fns.len(),
            p.lemmas.len(),
            p.examples.len()
        ),
    );
    SUCCESS
}

/// `kamotsu check --strict-dependencies`.
pub fn run_strict_dependencies(ctx: &Ctx) -> i32 {
    let mut reached = false;
    let measured = crate::package::measure_planned(&ctx.root, &ctx.request.replace, |graph| {
        reached = true;
        match &ctx.request.expect {
            Some(_) => crate::approval::gate(ctx, Operation::source("check"), &crate::package::plan::PlanInputs::from_graph(graph)).map(drop),
            None => Ok(()),
        }
    });
    let (measurement, root) = match measured {
        Ok(m) => m,
        Err(Stopped::Refused) => return FAILURE,
        Err(stopped) => {
            ctx.report_planned(Err(stopped), reached);
            let name = ctx.root.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default();
            let measurement = Measurement {
                blocked: vec![(name, "its package graph could not be discovered (reported above)".into())],
                ..Measurement::default()
            };
            report(ctx, &measurement);
            return FAILURE;
        }
    };
    for failure in &measurement.failures {
        ctx.reporter.diagnostics(&failure.diagnostics, &failure.map);
    }
    report(ctx, &measurement);
    // Enforcement refuses a graph whose opted-in packages have findings before any proof.
    if !measurement.refused.is_empty() {
        let names: Vec<String> = measurement.refused.iter().map(|p| format!("`{p}`")).collect();
        ctx.reporter.status("Kamotsu", format!("check refused: {} opted in to R14 and the findings above apply", names.join(", ")));
        return FAILURE;
    }
    let checked = match root.and_then(|pkg| ctx.report_load(Ok(pkg))) {
        Some(pkg) => prove(ctx, &pkg),
        None => FAILURE,
    };
    if measurement.clean() {
        checked
    } else {
        FAILURE
    }
}

/// The findings in their order, then the summary: human lines, or one record per finding and
/// a closing `strict-dependencies` record.
fn report(ctx: &Ctx, m: &Measurement) {
    let json = ctx.reporter.format() == Format::Json;
    for f in &m.findings {
        if json {
            let mut record = json!({
                "package": f.package,
                "module": f.module,
                "target": f.target,
                "item": f.item,
                "route": f.route,
                "location": { "file": f.path, "line": f.line, "column": f.column },
                "occurrences": f.occurrences,
                "manifest": f.manifest.display().to_string(),
            });
            if let Some(d) = &f.declaration {
                record["declaration"] = json!(d);
            }
            ctx.reporter.record(f.rule.name(), record);
            continue;
        }
        let (what, remedy) = match f.rule {
            Rule::Undeclared => (
                format!("names `{}`", f.item),
                format!("declare `{}` in [dependencies] (linked today through {})", f.target, f.route.join(" → ")),
            ),
            Rule::Exposure => (
                format!("exposes `{}` in `{}`", f.item, f.declaration.as_deref().unwrap_or("")),
                format!(
                    "declare `{}` with `visibility = \"public\"`, or take it out of the public surface (route {})",
                    f.target,
                    f.route.join(" → ")
                ),
            ),
        };
        let plural = if f.occurrences == 1 { "" } else { "s" };
        ctx.reporter.text(format!(
            "{}: package `{}`, module `{}`, {what} of package `{}` at {}:{}:{} ({} occurrence{plural}); {remedy}\n",
            f.rule.name(),
            f.package,
            f.module,
            f.target,
            f.path,
            f.line,
            f.column,
            f.occurrences,
        ));
    }
    let undeclared = m.count(Rule::Undeclared);
    let exposure = m.count(Rule::Exposure);
    if json {
        ctx.reporter.record(
            "strict-dependencies",
            json!({
                "packages_enumerated": m.enumerated,
                "packages_measured": m.measured.len(),
                "packages_blocked": m.blocked.iter().map(|(p, r)| json!({ "package": p, "reason": r })).collect::<Vec<_>>(),
                "findings": { Rule::Undeclared.name(): undeclared, Rule::Exposure.name(): exposure },
                "unexamined_proof_scripts": m.unexamined_scripts,
            }),
        );
        return;
    }
    let mut summary = format!(
        "strict dependencies: {} packages enumerated, {} measured, {} not measured; {undeclared} {} and {exposure} {} findings\n",
        m.enumerated,
        m.measured.len(),
        m.blocked.len(),
        Rule::Undeclared.name(),
        Rule::Exposure.name(),
    );
    for (package, reason) in &m.blocked {
        summary.push_str(&format!("  not measured: `{package}`: {reason}\n"));
    }
    if !m.unexamined_scripts.is_empty() {
        let counts: Vec<String> = m.unexamined_scripts.iter().map(|(p, n)| format!("{p} {n}")).collect();
        summary.push_str(&format!("  stored proof scripts not examined, per package: {}\n", counts.join(", ")));
    }
    ctx.reporter.text(summary);
}
