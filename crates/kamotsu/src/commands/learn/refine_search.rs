//! A proposed body earns admission only by replaying the original claim
//! against the new checked package. Native samples never discharge a goal.
mod native;
mod propose;

use super::{
    benchmark, compiler, fit, frozen, graph, proof, publish, refuse, review, shape::Shape,
    synthesis, Ctx, Format, MAX_ATTEMPTS,
};
use crate::package::Package;
use makoto_base::{digest, DigestKind, Span};
use makoto_core::{FnId, Program, QName};
use ofuda::Snapshot;
use serde_json::{json, Value as Json};
use std::path::Path;

#[derive(Default, PartialEq, serde::Serialize)]
pub(super) struct Ceilings {
    pub(super) batch_ns: Option<u64>,
    pub(super) call_ns: Option<u64>,
    pub(super) allocations: Option<u64>,
    pub(super) memory_bytes: Option<u64>,
    pub(super) io_bytes: Option<u64>,
}

fn replace(snapshot: &Snapshot, path: &str, span: Span, body: &str) -> Result<Snapshot, String> {
    let mut source = std::str::from_utf8(snapshot.get(path).ok_or("missing source")?)
        .map_err(|e| e.to_string())?
        .to_owned();
    source.replace_range(span.lo as usize..span.hi as usize, body);
    let files = snapshot.paths().map(|name| {
        let bytes = if name == path {
            source.as_bytes()
        } else {
            snapshot.get(name).expect("snapshot member")
        };
        (name.to_owned(), bytes.to_vec())
    });
    Snapshot::from_files(files, None).map_err(|_| "invalid candidate snapshot".into())
}

#[allow(clippy::too_many_arguments)]
pub(super) fn run(
    ctx: &Ctx,
    graph: &graph::Graph,
    original: &Package,
    item: &QName,
    target: &QName,
    synthesize: bool,
    inputs: Option<&Path>,
    ceilings: Ceilings,
    out: &Path,
    check: impl Fn(&Program, FnId, FnId) -> Result<Json, String>,
) -> Result<(), i32> {
    let fail = |e: String| refuse(ctx, e);
    let p = original.program();
    let a = fit::teacher(p, item).map_err(fail)?;
    let b = fit::teacher(p, target).map_err(fail)?;
    Shape::matching_signature(p, a, b).map_err(fail)?;
    let identity =
        fit::teacher_digest(p, a).ok_or_else(|| refuse(ctx, "cannot identify teacher"))?;
    let root = &graph.nodes[&graph.root];
    let path = format!("src/{}.mkt", item.module);
    let (span, proposals) = if synthesize {
        if item == target || item.module != target.module {
            return Err(refuse(
                ctx,
                "synthesis needs distinct functions in the same module",
            ));
        }
        compiler::check(ctx, original)?;
        let source = std::str::from_utf8(
            root.snapshot
                .get(&path)
                .ok_or_else(|| refuse(ctx, format!("missing {path}")))?,
        )
        .map_err(|e| fail(e.to_string()))?;
        propose::generate(source, p, a, b).map_err(fail)?
    } else {
        (
            Span::DUMMY,
            vec![propose::Proposal {
                family: "existing",
                body: String::new(),
                tokens: 0,
            }],
        )
    };
    // Freeze the input file once across all proposals, compilations and runs.
    let rows = inputs
        .map(|path| proof::read(path, 16 << 20))
        .transpose()
        .map_err(fail)?;
    let reporter = crate::Reporter::silent();
    let quiet = Ctx {
        root: ctx.root.clone(),
        request: ctx.request.clone(),
        reporter: &reporter,
    };
    let evaluate = |proposal: &propose::Proposal| -> Result<_, String> {
        let replacement;
        let (snapshot, pkg) = if synthesize {
            let snapshot = replace(&root.snapshot, &path, span, &proposal.body)?;
            let mut trial = graph.clone();
            trial.nodes.get_mut(&trial.root).unwrap().snapshot = snapshot.clone();
            replacement =
                frozen::compile(&ctx.root, trial).map_err(|_| "candidate did not compile")?;
            (snapshot, &replacement)
        } else {
            (root.snapshot.clone(), original)
        };
        let q = pkg.program();
        let left = fit::teacher(q, item)?;
        let right = fit::teacher(q, target)?;
        if review::subject(original) != review::subject(pkg)
            || fit::teacher_digest(q, left).as_ref() != Some(&identity)
        {
            return Err("sealed interface or teacher changed".into());
        }
        let log = if synthesize { &quiet } else { ctx };
        crate::commands::test::loaded(log, pkg, false).map_err(|stop| stop.reason)?;
        let certificate = check(q, left, right)?;
        let report = proof::named_report(log, pkg, left, right, "refinement", &certificate)
            .map_err(|_| "could not regenerate refinement obligations")?;
        if report["proof"]["assumptions"] != 0 {
            return Err("refinement search needs a proof with zero assumptions".into());
        }
        let timing = rows
            .as_ref()
            .map(|inputs| native::measure(q, left, right, &root.owned_modules(), inputs, &ceilings))
            .transpose()?;
        let score = match &timing {
            Some(t) => t["candidate_ns"]
                .as_f64()
                .filter(|v| v.is_finite() && *v > 0.)
                .ok_or("invalid native timing")?,
            None => proposal.tokens as f64,
        };
        Ok((snapshot, report, timing, score))
    };

    let mut best = f64::INFINITY;
    let mut selected = None;
    let mut attempts = Vec::new();
    let mut last_error = String::from("no replacement body found");
    for proposal in proposals {
        let index = attempts.len();
        let family = proposal.family;
        match evaluate(&proposal) {
            Ok((snapshot, report, timing, score)) => {
                attempts.push(json!({
                    "family":family, "accepted":true, "score":score, "native":timing,
                    "output_sources":report["output_sources"], "review_digest":report["review_digest"],
                    "refinement":report["refinement"]
                }));
                if score < best {
                    selected = Some((index, snapshot, report));
                    best = score;
                }
            }
            Err(e) => {
                if !synthesize {
                    return Err(fail(e));
                }
                ctx.reporter
                    .status("Kamotsu", format!("Rejected {family}: {e}"));
                attempts.push(json!({"family":family,"accepted":false,"reason":e}));
                last_error = e;
            }
        }
    }
    let (index, snapshot, report) = selected.ok_or_else(|| {
        refuse(
            ctx,
            format!("no proposal passed refinement and validation ({last_error})"),
        )
    })?;
    let (field, sidecar) = if synthesize {
        ("synthesis", "synthesis.json")
    } else {
        ("latency", "latency.json")
    };
    let (selection, objective) = if rows.is_some() {
        (
            "native",
            "minimum candidate median of observed batch averages in ns/call",
        )
    } else {
        ("source", "fewest body tokens among proved proposals")
    };
    let search = json!({
        "schema":"makoto.learn.refinement-search.v1", "selection":selection,
        "item":item.to_string(),"as":target.to_string(),"input_sources":original.inventory.tree,
        "inputs_digest":rows.as_ref().map(|data| digest(DigestKind::Source, data).to_string()),
        "output_sources":report["output_sources"], "objective":objective, "ceilings":ceilings,
        "attempts":attempts,"selected_attempt":index
    });
    let text = serde_json::to_string_pretty(&report).map_err(|e| fail(e.to_string()))? + "\n";
    let data = serde_json::to_string_pretty(&search).map_err(|e| fail(e.to_string()))? + "\n";
    publish(out, &snapshot, &text, Some((sidecar, &data)))
        .map_err(|e| fail(format!("could not publish {}: {e}", out.display())))?;
    if ctx.reporter.format() == Format::Human {
        let mode = report["refinement"]["mode"].as_str().unwrap_or_default();
        ctx.reporter
            .text(format!("{item} → {target}. Proved {mode} refinement.\n"));
        if synthesize {
            ctx.reporter.text(format!(
                "Selected {} from {} proposals.\n",
                attempts[index]["family"],
                attempts.len()
            ));
        }
        if rows.is_some() {
            let timing = &attempts[index]["native"];
            ctx.reporter.text(format!(
                "Observed batch averages over {} rows, median {best:.3} ns/call and maximum {:.3} ns/call. These measurements give no per-call guarantee.\n",
                timing["rows"], timing["max_candidate_ns"].as_f64().unwrap()));
            if let Some(ns) = timing["individual_calls"]["candidate_max_ns"].as_u64() {
                ctx.reporter.text(format!(
                    "Longest individually timed candidate call was {ns} ns on the supplied rows.\n"
                ));
            }
        }
        ctx.reporter.text(format!(
            "Checked package, learn.json and {sidecar} written to {}\n",
            out.display()
        ));
    } else {
        ctx.reporter.record("refinement", report);
        ctx.reporter.record(field, search);
    }
    Ok(())
}
