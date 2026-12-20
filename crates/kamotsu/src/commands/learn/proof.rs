//! Optional equivalence gates. The learner proposes code, but cannot certify it.
//! Only checked Core, the two entry points and a domain are inputs to replay.
use super::{equivalence, fit, options, refuse, shape::Shape, Ctx, Format, FAILURE};
use crate::{
    compiler,
    package::{frozen, graph},
};
use makoto_core::{FnId, Program};
use serde_json::{json, Value as Json};
use std::{io::Read, path::Path};

fn read(path: &Path, limit: u64) -> Result<Vec<u8>, String> {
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
    if path == Path::new("all") {
        return Ok(json!("all"));
    }
    equivalence::parse(&read(path, 65536)?)
}

pub(super) fn prove(
    p: &Program,
    teacher: FnId,
    target: FnId,
    scope: &Json,
) -> Result<Json, String> {
    if scope != "all" {
        return equivalence::prove(p, teacher, target, scope);
    }
    if teacher == target {
        return Err("equivalence needs two distinct functions".into());
    }
    Shape::check_signature(p, teacher, target)?;
    // Compare bytes, not just identities from learn.json. The rooted encoding
    // renumbers references, including recursive back edges, consistently.
    let encode = if super::rows::Rows::read(p, &p.func(teacher).ret).is_some() {
        makoto_core::vector_model_bytes
    } else {
        makoto_core::contract_model_bytes
    };
    let left = encode(p, teacher).ok_or("cannot encode teacher for equivalence")?;
    let right = encode(p, target).ok_or("cannot encode candidate for equivalence")?;
    if left != right {
        return Err("all-input equivalence unproved: executable Core differs".into());
    }
    Ok(json!({
        "method":"core-identity-v1","status":"proved","domain":"all",
        "scope":"identical executable Core on all well-typed inputs with the same allocation outcomes",
        "teacher_digest":fit::teacher_digest(p,teacher),"candidate_digest":fit::teacher_digest(p,target),
        "canonical_bytes":left.len()
    }))
}

pub(super) fn description(result: &Json) -> String {
    if result["domain"] == "all" {
        "Proved equivalence on all well-typed inputs by executable Core identity.".to_owned()
    } else {
        format!(
            "Proved equivalence on all {} inputs in the declared finite {} domain.",
            result["inputs"],
            result["domain"]["kind"].as_str().unwrap_or("input")
        )
    }
}

pub(super) fn replay(ctx: &Ctx) -> Result<(), i32> {
    let fail = |message: String| refuse(ctx, message);
    let raw = read(&ctx.root.join("learn.json"), 16 * 1024 * 1024).map_err(fail)?;
    let report: Json =
        serde_json::from_slice(&raw).map_err(|e| fail(format!("invalid learn.json: {e}")))?;
    if report["schema"] != "makoto.learn.v1" || report["equivalence"]["status"] != "proved" {
        return Err(refuse(ctx, "learn.json has no equivalence proof"));
    }
    let graph = graph::discover(&ctx.root).map_err(|err| {
        ctx.diags(&err.diagnostics, &err.map);
        FAILURE
    })?;
    if graph.nodes.len() != 1 || graph.nodes[&graph.root].manifest.generator.is_some() {
        return Err(refuse(
            ctx,
            "equivalence replay requires a standalone package without a generator",
        ));
    }
    let library = ctx
        .report_load(frozen::compile(&ctx.root, graph))
        .ok_or(FAILURE)?;
    if report["output_sources"] != json!(library.inventory.tree) {
        return Err(refuse(
            ctx,
            "equivalence source mismatch: the package has changed",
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
        fit::teacher(p, &name)
    };
    let (teacher, target) = (id("item").map_err(fail)?, id("as").map_err(fail)?);
    let proof = &report["equivalence"];
    let result = prove(p, teacher, target, &proof["domain"]).map_err(fail)?;
    if result != *proof
        || report["teacher_model"]
            != format!(
                "sha256:{}",
                result["teacher_digest"].as_str().unwrap_or_default()
            )
    {
        return Err(refuse(ctx, "equivalence proof differs from recomputation"));
    }
    if ctx.reporter.format() == Format::Human {
        ctx.reporter.text(format!(
            "{} → {}. {}\n",
            p.func(teacher).name,
            p.func(target).name,
            description(&result)
        ));
    } else {
        ctx.reporter.record(
            "equivalence",
            json!({"item":report["item"],"as":report["as"],"equivalence":result}),
        );
    }
    Ok(())
}
