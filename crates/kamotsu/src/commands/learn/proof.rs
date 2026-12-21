//! The learner proposes code but cannot certify it. Reconstruct each
//! equivalence or refinement claim from checked Core and its stated policy.
mod compare;
mod lean;
mod refinement;
pub(super) use compare::{compare, named_report, report as comparison_report};
#[cfg(test)]
mod schedules;
#[cfg(test)]
mod tests;

use super::{equivalence, fit, options, refuse, Ctx, Format, FAILURE};
use crate::{
    compiler,
    package::{frozen, graph},
};
use makoto_core::{
    equivalence::{self as core_proof, Mode, FULL_STATE_METHOD},
    FnId, Program,
};
use serde_json::{json, Value as Json};
use std::{io::Read, path::Path};

pub(super) fn read(path: &Path, limit: u64) -> Result<Vec<u8>, String> {
    let mut bytes = vec![];
    std::fs::File::open(path)
        .and_then(|f| f.take(limit + 1).read_to_end(&mut bytes))
        .map_err(|e| format!("cannot read {}: {e}", path.display()))?;
    if bytes.len() as u64 > limit {
        return Err(format!("{} exceeds {limit} bytes", path.display()));
    }
    Ok(bytes)
}

pub(super) fn domain(path: &Path) -> Result<Json, String> {
    if let Some(scope @ ("all" | "all-success")) = path.to_str() {
        return Ok(json!(scope));
    }
    equivalence::parse(&read(path, 65536)?)
}

pub(super) fn prove(
    p: &Program,
    teacher: FnId,
    target: FnId,
    scope: &Json,
) -> Result<Json, String> {
    let result = match scope.as_str() {
        Some("all") => core_proof::prove(p, teacher, target, Mode::Auto)?,
        Some("all-success") => core_proof::prove_on_success(p, teacher, target)?,
        _ => return equivalence::prove(p, teacher, target, scope),
    };
    bind(p, teacher, target, result)
}

// The learner binds each checked Core result to the two rooted model digests.
// The Core library itself has no dependency on the learner or its package format.
fn bind(p: &Program, a: FnId, b: FnId, mut proof: Json) -> Result<Json, String> {
    proof["teacher_digest"] = json!(fit::teacher_digest(p, a).ok_or("missing teacher digest")?);
    proof["candidate_digest"] = json!(fit::teacher_digest(p, b).ok_or("missing candidate digest")?);
    Ok(proof)
}

pub(super) fn semantic_state(p: &Program, teacher: FnId, target: FnId) -> Result<Json, String> {
    bind(
        p,
        teacher,
        target,
        core_proof::prove(p, teacher, target, Mode::FullState)?,
    )
}

#[derive(Default)]
struct Request {
    name: Option<String>,
    paths: Vec<String>,
}

// Only the CLI can discharge generated Lean obligations. Keep the mode
// distinct from every in-process Core check, including --semantic.
#[derive(Clone, Copy, PartialEq, Eq)]
enum RequestMode<'a> {
    Core(Mode<'a>),
    LeanFullState,
}

impl Request {
    fn option(&mut self, key: &str, value: &str) -> Result<(), String> {
        match key {
            "--equivalence" if self.name.is_none() => self.name = Some(value.to_owned()),
            "--observe" => self.paths.push(value.to_owned()),
            _ => return Err(format!("unexpected or repeated equivalence option {key}")),
        }
        Ok(())
    }

    fn mode(&self) -> Result<RequestMode<'_>, String> {
        if !self.paths.is_empty() && self.name.as_deref() != Some("observational") {
            return Err("--observe requires --equivalence observational".into());
        }
        Ok(RequestMode::Core(match self.name.as_deref() {
            None => Mode::Auto,
            Some("syntactic") => Mode::Syntactic,
            Some("structural") => Mode::Structural,
            Some("scalar") => Mode::Scalar,
            Some("control-flow") => Mode::ControlFlow,
            Some("loop") => Mode::Loop,
            Some("return-value") => Mode::ReturnValue,
            Some("full-state") => Mode::FullState,
            Some("lean-full-state") => return Ok(RequestMode::LeanFullState),
            Some("observational") if self.paths.is_empty() => {
                return Err("observational equivalence requires at least one --observe PATH".into())
            }
            Some("observational") => Mode::Observational(&self.paths),
            Some(name) => return Err(format!("unknown equivalence mode `{name}`")),
        }))
    }

    fn check(&self, p: &Program, a: FnId, b: FnId, domain: &Json) -> Result<Json, String> {
        let mode = self.mode()?;
        if mode == RequestMode::Core(Mode::Auto) {
            return prove(p, a, b, domain);
        }
        if domain != "all" {
            return Err("explicit equivalence modes require --prove-equivalent all".into());
        }
        let mut report = match mode {
            // Preserve the exact --semantic certificate used by existing consumers.
            RequestMode::Core(Mode::FullState) => return semantic_state(p, a, b),
            RequestMode::Core(mode) => core_proof::prove(p, a, b, mode)?,
            RequestMode::LeanFullState => lean::prove(p, a, b)?,
        };
        report["mode"] = json!(self.name);
        bind(p, a, b, report)
    }

    fn recorded(proof: &Json) -> Result<Self, String> {
        if let Some(mode) = proof.get("mode") {
            let name = mode.as_str().ok_or("invalid recorded equivalence mode")?;
            let paths = match proof.get("observations") {
                Some(value) => serde_json::from_value(value.clone())
                    .map_err(|_| "invalid recorded observations")?,
                None => vec![],
            };
            return Ok(Self {
                name: Some(name.into()),
                paths,
            });
        }
        let name = (proof["method"] == FULL_STATE_METHOD).then(|| "full-state".into());
        Ok(Self {
            name,
            paths: vec![],
        })
    }
}

pub(super) fn description(result: &Json) -> String {
    if let Some(mode) = result["mode"].as_str() {
        return format!(
            "Proved {} ({mode}).",
            result["scope"].as_str().unwrap_or_default()
        );
    }
    if result["method"] == "exhaustive-allocations-v1" {
        return format!("Proved equal returned values or allocation errors for every allocation outcome on {} inputs ({} reachable paths).",result["inputs"],result["paths"]);
    }
    if result["domain"] == "all-success" {
        let fusion = if result["method"] == "core-fusion-v1"
            || result["method"] == "core-nested-fusion-v1"
            || result["method"] == "core-dependent-fusion-v1"
        {
            " after checking loop fusion"
        } else {
            ""
        };
        format!("Proved equal return values{fusion} on all inputs where every reservation succeeds in both executions. Allocation failures and spare capacity are outside this proof.")
    } else if result["method"] == "core-dependent-fusion-v1" {
        "Proved producer and consumer loop fusion on all well-typed inputs, including matching allocation failures.".to_owned()
    } else if result["method"] == "core-nested-fusion-v1" {
        "Proved nested loop fusion on all well-typed inputs, including matching allocation failures.".to_owned()
    } else if result["method"] == "core-allocation-v1" {
        "Proved equivalence on all well-typed inputs and allocation outcomes, including failures."
            .to_owned()
    } else if result["method"] == "core-fusion-v1" {
        "Proved equivalence on all well-typed inputs by checking fusion of independent loop reductions.".to_owned()
    } else if result["method"] == "core-inductive-loop-v1" {
        "Proved equal results and all mutable post-states for every trip count by paired loop induction with opaque helpers.".to_owned()
    } else if result["method"] == "core-loop-v1" {
        "Proved equivalence on all well-typed inputs by matching guarded loop steps for every iteration count.".to_owned()
    } else if result["method"] == FULL_STATE_METHOD {
        format!("Proved equal return values and complete final values of all mutable arguments on every well-typed input across {} return paths, treating helpers as opaque.", result["return_paths"])
    } else if result["method"] == "core-state-v1" {
        "Proved equal return values and complete final values of all mutable arguments on every well-typed input.".to_owned()
    } else if result["method"] == "core-control-v1" {
        "Proved equivalence on all well-typed inputs by checking control flow, scalar results and overflow conditions.".to_owned()
    } else if result["method"] == "core-scalar-v1" {
        let n = &result["symbolic_regions"];
        let noun = if n.as_u64() == Some(1) {
            "region"
        } else {
            "regions"
        };
        format!(
            "Proved equivalence on all well-typed inputs by matching executable control flow and checking {n} scalar {noun} symbolically."
        )
    } else if result["domain"] == "all" {
        "Proved equivalence on all well-typed inputs by executable Core identity.".to_owned()
    } else {
        format!(
            "Proved equivalence on all {} inputs in the declared finite {} domain.",
            result["inputs"],
            result["domain"]["kind"].as_str().unwrap_or("input")
        )
    }
}

enum Claim {
    Equivalence(Request),
    Refinement(Box<refinement::Request>),
}

impl Claim {
    fn field(&self) -> &'static str {
        match self {
            Self::Equivalence(_) => "equivalence",
            Self::Refinement(_) => "refinement",
        }
    }

    fn check(&self, p: &Program, a: FnId, b: FnId, domain: &Json) -> Result<Json, String> {
        match self {
            Self::Equivalence(req) => req.check(p, a, b, domain),
            Self::Refinement(req) => req.check(p, a, b),
        }
    }

    fn description(&self, proof: &Json) -> String {
        match self {
            Self::Equivalence(_) => description(proof),
            Self::Refinement(_) => refinement::description(proof),
        }
    }
}

fn recorded(proof: &Json, args: &[String]) -> Result<Request, String> {
    let mut expected = Request::default();
    let mut options = args.iter();
    while let Some(key) = options.next() {
        let value = options
            .next()
            .ok_or_else(|| format!("missing value for {key}"))?;
        expected.option(key, value)?;
    }
    let expected_mode = expected.mode()?;
    let request = Request::recorded(proof)?;
    if expected_mode != RequestMode::Core(Mode::Auto) && request.mode()? != expected_mode {
        return Err("recorded equivalence mode or observations differ from the request".into());
    }
    Ok(request)
}

pub(super) fn replay(ctx: &Ctx, args: &[String], refinement: bool) -> Result<(), i32> {
    let fail = |message: String| refuse(ctx, message);
    let raw = read(&ctx.root.join("learn.json"), 16 * 1024 * 1024).map_err(fail)?;
    let report: Json =
        serde_json::from_slice(&raw).map_err(|e| fail(format!("invalid learn.json: {e}")))?;
    let (field, other) = if refinement {
        ("refinement", "equivalence")
    } else {
        ("equivalence", "refinement")
    };
    let proof = &report[field];
    if report["schema"] != "makoto.learn.v1"
        || proof["status"] != "proved"
        || report.get(other).is_some()
    {
        return Err(fail(format!("learn.json has no unique {field} proof")));
    }
    let claim = if refinement {
        Claim::Refinement(Box::new(
            refinement::Request::recorded(proof, args).map_err(fail)?,
        ))
    } else {
        Claim::Equivalence(recorded(proof, args).map_err(fail)?)
    };
    let comparison = match report["selection"].as_str() {
        Some("comparison") => true,
        Some("static" | "native")
            if matches!(&claim, Claim::Equivalence(req) if req.name.is_none())
                && report["attempts"].is_array()
                && report["selected_attempt"].is_u64()
                && report.get("model").is_some() =>
        {
            false
        }
        _ => return Err(fail(format!("invalid selection for this {field} proof"))),
    };
    let graph = graph::discover(&ctx.root).map_err(|err| {
        ctx.diags(&err.diagnostics, &err.map);
        FAILURE
    })?;
    if graph.nodes.len() != 1
        || graph.nodes[&graph.root].manifest.generator.is_some()
        || (comparison && graph.source_lock.is_some())
    {
        return Err(refuse(
            ctx,
            "proof replay requires a standalone package without a generator",
        ));
    }
    let owned = graph.nodes[&graph.root].owned_modules();
    let library = ctx
        .report_load(frozen::compile(&ctx.root, graph))
        .ok_or(FAILURE)?;
    if report["output_sources"] != json!(library.inventory.tree) {
        return Err(refuse(
            ctx,
            format!("{field} source mismatch: the package has changed"),
        ));
    }
    compiler::check(ctx, &library)?;
    let p = library.program();
    let id = |field: &str| -> Result<FnId, String> {
        let name = options::qualified(
            report[field]
                .as_str()
                .ok_or("missing learned function name")?,
        )?;
        if comparison && !owned.contains(&name.module) {
            return Err("the package must own both compared functions".into());
        }
        fit::teacher(p, &name)
    };
    let (teacher, target) = (id("item").map_err(fail)?, id("as").map_err(fail)?);
    let result = claim
        .check(p, teacher, target, &proof["domain"])
        .map_err(fail)?;
    if result != *proof
        || (comparison
            && report != compare::named_report(ctx, &library, teacher, target, field, &result)?)
        || report["teacher_model"]
            != format!(
                "sha256:{}",
                result["teacher_digest"].as_str().unwrap_or_default()
            )
    {
        return Err(fail(format!("{field} proof differs from recomputation")));
    }
    if ctx.reporter.format() == Format::Human {
        if matches!(&claim,Claim::Refinement(r) if !r.pinned()) {
            ctx.reporter
                .text("Replayed the recorded policy without an external policy pin.\n");
        }
        ctx.reporter.text(format!(
            "{} → {}. {}\n",
            p.func(teacher).name,
            p.func(target).name,
            claim.description(&result)
        ));
    } else {
        ctx.reporter.record(
            field,
            json!({"item":report["item"],"as":report["as"],(field):result}),
        );
    }
    Ok(())
}
