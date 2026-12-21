//! Both comparison and synthesis must identify a standalone package and
//! require a full-state proof before benchmarking mutable transitions.
use super::{
    domain, fit, frozen, graph, options, refinement, refuse, Claim, Ctx, Format, Mode, Request,
    RequestMode, FAILURE,
};
use crate::{prove::generate_goals, review};
use makoto_core::FnId;
use serde_json::{json, Value};
use std::path::Path;

pub(in crate::commands::learn) fn compare(
    ctx: &Ctx,
    args: &[String],
    action: &str,
) -> Result<(), i32> {
    let fail = |e: String| refuse(ctx, e);
    let synthesize = action != "--compare";
    let superopt = action == "--superoptimize";
    let (mut budget, mut confidence, mut target_arch) = (None, None, None);
    let mut tune_compiler = None;
    let mut opaque = false;
    let mut args = args.iter().map(String::as_str);
    let (mut item, mut target, mut out, mut scope) = (None, None, None, None);
    let mut request = Request::default();
    let mut ceilings = super::super::refine_search::Ceilings::default();
    let mut order = refinement::Request::default();
    let mut tie_inputs = None;
    let mut schedule_families = None;
    let (mut inputs, mut latency, mut native) = (None, false, false);
    while let Some(key) = args.next() {
        if superopt && key == "--opaque-callees" && !opaque {
            opaque = true;
            continue;
        }
        if key == "--use-contracts" {
            order.option(key, "").map_err(fail)?;
            continue;
        }
        if key == "--semantic" {
            request
                .option("--equivalence", "full-state")
                .map_err(fail)?;
            continue;
        }
        let value = args
            .next()
            .ok_or_else(|| fail(format!("missing value for {key}")))?;
        match key {
            "--compiler-profile" if superopt && tune_compiler.is_none() => {
                tune_compiler = Some(match value {
                    "release" => false,
                    "auto" => true,
                    _ => return Err(refuse(ctx, "--compiler-profile takes release or auto")),
                });
            }
            "--search-budget" if superopt && budget.is_none() => {
                budget = Some(
                    value
                        .parse::<usize>()
                        .ok()
                        .filter(|n| (1..=128).contains(n))
                        .ok_or_else(|| refuse(ctx, "--search-budget takes 1..=128"))?,
                );
            }
            "--confidence" if superopt && confidence.is_none() => {
                confidence = Some(match value {
                    "95" => 95,
                    "99" => 99,
                    _ => return Err(refuse(ctx, "--confidence takes 95 or 99")),
                });
            }
            "--target" if superopt && target_arch.is_none() => {
                let arch = if value == "arm64" { "aarch64" } else { value };
                if arch != "native" && arch != std::env::consts::ARCH {
                    return Err(refuse(
                        ctx,
                        "native superoptimization requires the host --target",
                    ));
                }
                target_arch = Some(arch);
            }
            "--equivalence" | "--observe" => request.option(key, value).map_err(fail)?,
            "--max-ns" | "--max-call-ns" | "--max-allocations" | "--max-memory-bytes"
            | "--max-io-bytes" => {
                let slot = match key {
                    "--max-ns" => &mut ceilings.batch_ns,
                    "--max-call-ns" => &mut ceilings.call_ns,
                    "--max-allocations" => &mut ceilings.allocations,
                    "--max-memory-bytes" => &mut ceilings.memory_bytes,
                    _ => &mut ceilings.io_bytes,
                };
                let n = value
                    .parse::<u64>()
                    .map_err(|_| fail(format!("invalid limit for {key}")))?;
                if slot.is_some() || (n == 0 && key.ends_with("-ns")) {
                    return Err(fail(format!("invalid or repeated limit for {key}")));
                }
                *slot = Some(n);
            }
            "--prove-refinement" | "--predicate" | "--metric" | "--deadline"
            | "--expect-policy" | "--state-predicate" | "--via" | "--laws"
            | "--deadline-policy" | "--resources" => order.option(key, value).map_err(fail)?,
            "--item" if item.is_none() => item = Some(options::qualified(value).map_err(fail)?),
            "--as" if target.is_none() => target = Some(options::qualified(value).map_err(fail)?),
            "--out" if out.is_none() => out = Some(Path::new(value)),
            "--tie-inputs" if tie_inputs.is_none() => tie_inputs = Some(Path::new(value)),
            "--schedule-families" if schedule_families.is_none() && action == "--synthesize" => {
                schedule_families = Some(value)
            }
            "--inputs" if inputs.is_none() => inputs = Some(Path::new(value)),
            "--optimize" if !latency && value == "latency" => latency = true,
            "--selection" if !native && value == "native" => native = true,
            "--prove-equivalent" if scope.is_none() => {
                scope = Some(domain(Path::new(value)).map_err(fail)?)
            }
            _ => {
                return Err(fail(format!(
                    "unexpected or repeated comparison option {key}"
                )))
            }
        }
    }
    let (Some(item), Some(target), Some(out)) = (item, target, out) else {
        return Err(refuse(ctx, "expected --item, --as and --out"));
    };
    let mode = request.mode().map_err(fail)?;
    let automatic = mode == RequestMode::Core(Mode::Auto);
    let lean_full = mode == RequestMode::LeanFullState;
    let full = lean_full || mode == RequestMode::Core(Mode::FullState);
    if schedule_families.is_some() && (!full || order.requested()) {
        return Err(refuse(
            ctx,
            "--schedule-families requires mutable full-state synthesis",
        ));
    }
    if tie_inputs.is_some()
        && (!full || order.requested() || !native || !latency || inputs.is_none())
    {
        return Err(fail(
            "--tie-inputs requires mutable full-state synthesis or tuning with native latency selection".into(),
        ));
    }
    if superopt && (order.requested() || !full) {
        return Err(refuse(ctx, "--superoptimize requires --semantic or --equivalence lean-full-state, with opaque callees"));
    }
    let (claim, scope) = if order.requested() {
        if !automatic || scope.is_some() {
            return Err(refuse(ctx, "refinement is a separate all-input comparison"));
        }
        if (inputs.is_some() || latency || native || ceilings != Default::default())
            && !(inputs.is_some() && latency && native)
        {
            return Err(refuse(ctx,"native refinement measurement needs --inputs FILE --optimize latency --selection native"));
        }
        order.validate().map_err(fail)?;
        (Claim::Refinement(Box::new(order)), json!("all"))
    } else {
        (
            Claim::Equivalence(request),
            scope
                .ok_or_else(|| refuse(ctx, "expected --prove-equivalent or --prove-refinement"))?,
        )
    };
    if !automatic && scope != "all" {
        return Err(refuse(
            ctx,
            "explicit equivalence modes require --prove-equivalent all",
        ));
    }
    if matches!(&claim, Claim::Equivalence(_))
        && (ceilings != Default::default()
            || ((synthesize || inputs.is_some() || latency || native)
                && !(full && inputs.is_some() && latency && native)))
    {
        return Err(refuse(
            ctx,
            "mutable tuning and synthesis require --equivalence full-state (or --semantic) or --equivalence lean-full-state, with --prove-equivalent all --optimize latency --selection native --inputs FILE",
        ));
    }
    super::super::check_output(&ctx.root, out)
        .map_err(|e| fail(format!("invalid output {}: {e}", out.display())))?;
    let graph = graph::discover(&ctx.root).map_err(|e| {
        ctx.diags(&e.diagnostics, &e.map);
        FAILURE
    })?;
    let root = &graph.nodes[&graph.root];
    if graph.nodes.len() != 1
        || graph.source_lock.is_some()
        || root.manifest.generator.is_some()
        || !root.owned_modules().contains(&item.module)
        || !root.owned_modules().contains(&target.module)
    {
        return Err(refuse(
            ctx,
            "comparison needs two functions owned by a standalone package without a generator",
        ));
    }
    let pkg = ctx
        .report_load(frozen::compile(&ctx.root, graph.clone()))
        .ok_or(FAILURE)?;
    if matches!(&claim, Claim::Refinement(_)) && (synthesize || inputs.is_some()) {
        return super::super::refine_search::run(
            ctx,
            &graph,
            &pkg,
            &item,
            &target,
            synthesize,
            inputs,
            ceilings,
            out,
            |p, a, b| claim.check(p, a, b, &scope),
        );
    }
    if synthesize {
        // A missing verifier is a configuration error for the whole search.
        // Report it once, before any candidate workers start.
        if lean_full {
            super::lean::toolchain().map_err(fail)?;
        }
        return super::super::synthesis::run(
            ctx,
            &graph,
            &pkg,
            &item,
            &target,
            inputs.expect("required above"),
            tie_inputs,
            schedule_families,
            superopt.then_some(super::super::synthesis::SearchOptions {
                budget: budget.unwrap_or(16),
                confidence: confidence.unwrap_or(95),
                tune_compiler: tune_compiler.unwrap_or(false),
            }),
            out,
            |p, a, b| claim.check(p, a, b, &scope),
        );
    }
    crate::commands::test::loaded(ctx, &pkg, false).map_err(|s| s.status)?;
    let p = pkg.program();
    let teacher = fit::teacher(p, &item).map_err(fail)?;
    let candidate = fit::teacher(p, &target).map_err(fail)?;
    let proof = claim.check(p, teacher, candidate, &scope).map_err(fail)?;
    let report = named_report(ctx, &pkg, teacher, candidate, claim.field(), &proof)?;
    let text = serde_json::to_string_pretty(&report).map_err(|e| fail(e.to_string()))? + "\n";
    // Native experiments require this exact proof. Keep all measurements
    // separate from the deterministic, independently replayed claim.
    let timing = if let Some(path) = inputs {
        let mut timing = super::super::benchmark::tune_state(
            p,
            teacher,
            candidate,
            &root.owned_modules(),
            path,
            tie_inputs,
        )
        .map_err(fail)?;
        timing["output_sources"] = report["output_sources"].clone();
        Some(timing)
    } else {
        None
    };
    let data = timing
        .as_ref()
        .map(|value| serde_json::to_string_pretty(value).map(|s| s + "\n"))
        .transpose()
        .map_err(|e| fail(e.to_string()))?;
    super::super::publish(
        out,
        &root.snapshot,
        &text,
        data.as_deref().map(|s| ("latency.json", s)),
    )
    .map_err(|e| fail(format!("could not publish {}: {e}", out.display())))?;
    if ctx.reporter.format() == Format::Human {
        ctx.reporter.text(format!(
            "{item} → {target}. {}\nChecked package and learn.json written to {}\n",
            claim.description(&proof),
            out.display()
        ));
        if let Some(info) = timing {
            let selected = info["selected_attempt"].as_u64().unwrap() as usize;
            let trial = &info["attempts"][selected];
            let ratio = trial["confirmation"]["pooled_speedup"].as_f64().unwrap();
            ctx.reporter.text(format!(
                "Selected native settings {} (attempt {selected}). Paired ratio {ratio:.4}×. See latency.json.\n",
                trial["settings"]
            ));
        }
    } else {
        ctx.reporter.record(claim.field(), report);
        if let Some(info) = timing {
            ctx.reporter.record("latency", info);
        }
    }
    Ok(())
}

pub(in crate::commands::learn) fn report(
    ctx: &Ctx,
    pkg: &crate::package::Package,
    teacher: FnId,
    candidate: FnId,
    proof: &Value,
) -> Result<Value, i32> {
    named_report(ctx, pkg, teacher, candidate, "equivalence", proof)
}

pub(in crate::commands::learn) fn named_report(
    ctx: &Ctx,
    pkg: &crate::package::Package,
    teacher: FnId,
    candidate: FnId,
    field: &str,
    proof: &Value,
) -> Result<Value, i32> {
    let item = &pkg.program().func(teacher).name;
    let target = &pkg.program().func(candidate).name;
    let goals = generate_goals(pkg).map_err(|d| {
        ctx.diags(&d, &pkg.map);
        crate::commands::exit_for(&d)
    })?;
    Ok(json!({
        "schema":"makoto.learn.v1","selection":"comparison","item":item.to_string(),"as":target.to_string(),
        "input_sources":pkg.inventory.tree,"output_sources":pkg.inventory.tree,"review_digest":review::candidate(pkg),
        "teacher_model":format!("sha256:{}",proof["teacher_digest"].as_str().ok_or_else(||refuse(ctx,"missing teacher model"))?),
        "proof":{"obligations":goals.obligations.len(),"assumptions":goals.obligations.ledger.len()},
        (field):proof
    }))
}
