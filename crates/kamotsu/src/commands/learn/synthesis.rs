//! Propose replacements for a mutable entry, then independently admit each
//! complete program. Examples guide synthesis and timing, never the proof.
mod fit;
mod neighbors;
mod schedules;
mod superopt;
pub(super) use schedules::rename;
pub(super) use superopt::SearchOptions;

use super::benchmark::paired;
use super::{
    benchmark, compiler, fit as model, frozen, graph, proof, publish, refuse, review, shape::Shape,
    Ctx, Format,
};
use crate::package::Package;
use makoto_base::FileId;
use makoto_core::{FnId, Program, QName};
use makoto_syntax::ast::ItemKind;
use ofuda::Snapshot;
use serde_json::{json, Value as Json};
use std::path::Path;

// Separate budget for composing mutable schedules. The scalar, structured
// and refinement searches keep their own limits.
const MAX_ATTEMPTS: usize = 3488;
type Candidate = paired::Candidate<Snapshot>;

// Filter the bounded proposal list in place. The command-line order must
// not change which proposal represents a group of identical libraries.
fn retain_families<'a>(
    proposals: &mut Vec<(&str, String)>,
    filter: &'a str,
) -> Result<Vec<&'a str>, String> {
    let mut names = Vec::new();
    let mut keep = vec![false; proposals.len()];
    for selector in filter.split(',') {
        let (name, ordinal) = match selector.split_once('@') {
            None => (selector, None),
            Some((name, n)) => {
                let ordinal = n
                    .parse::<usize>()
                    .ok()
                    .filter(|_| n.bytes().all(|b| b.is_ascii_digit()))
                    .ok_or_else(|| format!("invalid schedule ordinal in {selector:?}"))?;
                (name, Some(ordinal))
            }
        };
        let mut found = false;
        for (n, (i, _)) in proposals
            .iter()
            .enumerate()
            .filter(|(_, (family, _))| *family == name)
            .enumerate()
        {
            if ordinal.is_some_and(|target| target != n) {
                continue;
            }
            if keep[i] {
                return Err(format!("overlapping schedule selector {selector:?}"));
            }
            keep[i] = true;
            found = true;
        }
        if !found {
            return Err(format!("no proposals for schedule family {selector:?}"));
        }
        names.push(selector);
    }
    let mut keep = keep.into_iter();
    proposals.retain(|_| keep.next().unwrap());
    Ok(names)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn run(
    ctx: &Ctx,
    graph: &graph::Graph,
    original: &Package,
    item: &QName,
    target: &QName,
    inputs: &Path,
    tie_inputs: Option<&Path>,
    schedule_families: Option<&str>,
    options: Option<SearchOptions>,
    out: &Path,
    prove: impl Fn(&Program, FnId, FnId) -> Result<Json, String> + Sync,
) -> Result<(), i32> {
    let fail = |e: String| refuse(ctx, e);
    if item == target || item.module != target.module {
        return Err(refuse(
            ctx,
            "synthesis needs distinct functions in the same module",
        ));
    }
    let p = original.program();
    let a = model::teacher(p, item).map_err(fail)?;
    let b = model::teacher(p, target).map_err(fail)?;
    Shape::matching_signature(p, a, b).map_err(fail)?;
    let identity =
        model::teacher_digest(p, a).ok_or_else(|| refuse(ctx, "cannot identify teacher"))?;
    compiler::check(ctx, original)?;
    let cases = benchmark::observe(p, a, inputs).map_err(fail)?;
    let tie_cases = tie_inputs
        .map(|path| benchmark::observe(p, a, path))
        .transpose()
        .map_err(fail)?;
    let mut workloads = vec![cases.as_slice()];
    if let Some(extra) = &tie_cases {
        workloads.push(extra.as_slice());
    }
    let root = &graph.nodes[&graph.root];
    let path = format!("src/{}.mkt", item.module);
    let bytes = root
        .snapshot
        .get(&path)
        .ok_or_else(|| refuse(ctx, format!("missing {path}")))?;
    let source = std::str::from_utf8(bytes).map_err(|e| fail(e.to_string()))?;
    let (module, errors) =
        makoto_syntax::parse_file(FileId(0), makoto_syntax::FileRole::Impl, source);
    if errors.has_errors() {
        return Err(refuse(ctx, "cannot parse implementation for synthesis"));
    }
    let find = |name: &QName| {
        module
            .items
            .iter()
            .find_map(|node| match &node.kind {
                ItemKind::Fn(f)
                    if f.name.name == name.name && f.generics.is_none() && f.body.is_some() =>
                {
                    Some(f)
                }
                _ => None,
            })
            .ok_or_else(|| refuse(ctx, format!("expected non-generic definition of {name}")))
    };
    let (teacher, student) = (find(item)?, find(target)?);
    let span = student.body.as_ref().unwrap().span;
    let mut proposals = vec![];
    if let Some(body) = fit::propose(p, b, &cases, &student.params) {
        proposals.push(("observed-updates", body));
    }
    proposals.extend(schedules::propose(source, teacher, student));
    let reporter = crate::Reporter::silent();
    let quiet = Ctx {
        root: ctx.root.clone(),
        request: ctx.request.clone(),
        reporter: &reporter,
    };
    let modules = root.owned_modules();
    let check = |body: &str, tuned: bool, calibrate: bool| {
        let mut text = source.to_owned();
        text.replace_range(span.lo as usize..span.hi as usize, body);
        let files = root.snapshot.paths().map(|name| {
            let bytes = if name == path {
                text.as_bytes()
            } else {
                root.snapshot.get(name).expect("snapshot member")
            };
            (name.to_owned(), bytes.to_vec())
        });
        let snapshot =
            Snapshot::from_files(files, None).map_err(|_| "invalid candidate snapshot")?;
        let mut trial = graph.clone();
        trial.nodes.get_mut(&trial.root).unwrap().snapshot = snapshot.clone();
        let pkg = frozen::compile(&ctx.root, trial).map_err(|_| "candidate did not compile")?;
        let q = pkg.program();
        let left = model::teacher(q, item)?;
        let right = model::teacher(q, target)?;
        if review::subject(original) != review::subject(&pkg)
            || model::teacher_digest(q, left).as_ref() != Some(&identity)
        {
            return Err(String::from("sealed interface or teacher changed"));
        }
        // Superoptimization uses an all-input opaque Core proof to prune each
        // edge. The requested publication proof runs on the exact winner.
        let proof = if options.is_some() {
            proof::semantic_state(q, left, right)?
        } else {
            prove(q, left, right)?
        };
        crate::commands::test::loaded(&quiet, &pkg, false).map_err(|stop| stop.reason)?;
        // Only admitted, all-input proofs with an empty assumption ledger
        // may reach the native compiler. A failed measurement is fatal.
        let prepare = || {
            let report = proof::comparison_report(&quiet, &pkg, left, right, &proof)
                .map_err(|_| "could not construct comparison proof")?;
            if report["proof"]["assumptions"] != 0 {
                return Err(String::from(
                    "mutable synthesis requires a proof with zero assumptions",
                ));
            }
            let compile =
                |tuned| benchmark::StateBench::prepare(q, left, right, &modules, &workloads, tuned);
            Ok((
                snapshot,
                report,
                compile(tuned)?,
                calibrate.then(|| compile(true)).transpose()?,
            ))
        };
        Ok::<_, String>(prepare())
    };

    let mut attempts: Vec<Json> = vec![];
    let mut pool: Vec<Candidate> = Vec::new();
    let native_error = |e: String| fail(format!("native selection failed: {e}"));
    // Check bounded groups of independent snapshots. Join every worker before
    // timing any candidate. Preserve proposal order and first-wins tie breaks.
    proposals.truncate(MAX_ATTEMPTS);
    let families = schedule_families
        .map(|names| retain_families(&mut proposals, names))
        .transpose()
        .map_err(fail)?;
    let jobs = crate::prove::default_jobs().clamp(1, 4);
    let mut tuning = Json::Null;
    let mut tuned = false;
    let mut search = None;
    let mut batch = if let Some(config) = options {
        let source_body = teacher.body.as_ref().unwrap().span;
        let baseline = rename(
            source[source_body.lo as usize..source_body.hi as usize].to_owned(),
            teacher,
            student,
        );
        search = Some(superopt::Search::new(config, proposals, &baseline));
        vec![(0, ("baseline", baseline))]
    } else {
        proposals.into_iter().map(|p| (0, p)).collect()
    };
    while !batch.is_empty() {
        for group in batch.chunks(jobs) {
            let calibrate = attempts.is_empty() && options.is_some_and(|o| o.tune_compiler);
            let results = crate::prove::parallel(group.len(), jobs, &|_| true, &|i| {
                let (_, (_, body)) = &group[i];
                check(body, tuned, calibrate)
            });
            for ((parent, (name, body)), result) in group.iter().zip(results) {
                let index = attempts.len();
                let (snapshot, report, mut bench, alternative) = match result
                    .expect("all indices selected")
                {
                    Ok(checked) => {
                        checked.map_err(|e| fail(format!("native selection failed: {e}")))?
                    }
                    Err(e) => {
                        if search.is_some() && index == 0 {
                            return Err(fail(format!("cannot establish original baseline: {e}")));
                        }
                        let mut rejection = json!({"family":name,"accepted":false,"reason":e});
                        if search.is_some() {
                            rejection["parent"] = json!(parent);
                        }
                        attempts.push(rejection);
                        ctx.reporter
                            .status("Kamotsu", format!("Rejected {name}: {e}"));
                        continue;
                    }
                };
                let reference = pool.first().map(|c| &c.bench);
                bench.setup(reference).map_err(native_error)?;
                if let Some(mut other) = alternative {
                    // Freeze one setting for all candidates, including the teacher.
                    other.setup(None).map_err(native_error)?;
                    let stock = bench.measure(&bench).map_err(native_error)?;
                    let aggressive = other.measure(&other).map_err(native_error)?;
                    tuned = aggressive["teacher_ns"].as_f64().unwrap()
                        < stock["teacher_ns"].as_f64().unwrap();
                    tuning = json!({"profiles":[stock,aggressive],"selected":usize::from(tuned)});
                    if tuned {
                        bench = other;
                    }
                }
                let (representative, timing) =
                    paired::screen(&mut pool, &attempts, bench, snapshot).map_err(native_error)?;
                let score = timing["speedup"].as_f64().unwrap();
                if index == 0 && options.is_some() && !calibrate {
                    tuning = json!({"profiles":[&timing],"selected":0});
                }
                ctx.reporter.status(
                    "Kamotsu",
                    format!("Proved {name}, paired teacher/candidate ratio {score:.4}"),
                );
                attempts.push(json!({
                    "family": name,
                    "accepted": true,
                    // Allow a different workload to replay any proved schedule
                    // without relying on the timing winner or rerunning synthesis.
                    "body": body,
                    "report": report,
                    "native": timing,
                    "representative": representative,
                    "output_sources": report["output_sources"],
                    "candidate_digest": report["equivalence"]["candidate_digest"]
                }));
                if let Some(search) = &mut search {
                    if index != 0 {
                        attempts[index]["parent"] = json!(parent);
                    }
                    search.admit(index, body, timing["pooled_speedup"].as_f64().unwrap());
                }
            }
        }
        batch = search
            .as_mut()
            .map_or_else(Vec::new, superopt::Search::next);
    }
    if pool.is_empty() {
        return Err(refuse(
            ctx,
            "no synthesized body proved equivalent on all inputs",
        ));
    }
    let mut finalists = paired::finalists(&pool, &attempts);
    if options.is_some() && !finalists.contains(&0) {
        finalists.insert(0, 0);
    }
    ctx.reporter.status(
        "Kamotsu",
        format!(
            "Confirming {} of {} distinct libraries",
            finalists.len(),
            pool.len()
        ),
    );
    let tie_rows = tie_cases.as_ref().map_or(0, Vec::len);
    let mut validation = Json::Null;
    let (index, rule) = if let Some(config) = options {
        let confirmed =
            paired::confirm(&pool, &finalists, &mut attempts, false).map_err(native_error)?;
        let (winner, decision) = superopt::decide(
            &pool,
            &confirmed,
            &mut attempts,
            config.confidence,
            tie_rows != 0,
        )
        .map_err(native_error)?;
        validation = decision;
        (winner, Json::Null)
    } else {
        paired::select(&pool, &finalists, &mut attempts, tie_rows, |n| {
            ctx.reporter
                .status("Kamotsu", format!("Comparing {n} contenders on tie inputs"));
        })
        .map_err(native_error)?
    };
    let snapshot = pool.into_iter().find(|c| c.index == index).unwrap().payload;
    if options.is_some() {
        let mut trial = graph.clone();
        trial.nodes.get_mut(&trial.root).unwrap().snapshot = snapshot.clone();
        let pkg = frozen::compile(&ctx.root, trial)
            .map_err(|_| refuse(ctx, "cannot reconstruct winner"))?;
        let q = pkg.program();
        let left = model::teacher(q, item).map_err(fail)?;
        let right = model::teacher(q, target).map_err(fail)?;
        let verified = prove(q, left, right).map_err(fail)?;
        let final_report = proof::comparison_report(&quiet, &pkg, left, right, &verified)?;
        if final_report["proof"]["assumptions"] != 0
            || final_report["output_sources"] != attempts[index]["output_sources"]
            || verified["candidate_digest"] != attempts[index]["candidate_digest"]
        {
            return Err(refuse(
                ctx,
                "published candidate differs from the timed proof",
            ));
        }
        attempts[index]["report"] = final_report;
    }
    let report = attempts[index]["report"].clone();
    let best = if options.is_some() && index == 0 {
        1.0
    } else {
        validation["pooled_speedup"].as_f64().unwrap_or_else(|| {
            attempts[index]["confirmation"]["pooled_speedup"]
                .as_f64()
                .unwrap()
        })
    };
    let mut search = json!({
        "schema":"makoto.learn.synthesis.v1", "selection":"native", "optimize":"latency",
        "item":item.to_string(),"as":target.to_string(),"input_sources":original.inventory.tree,
        "output_sources":report["output_sources"],"rows":cases.len(),
        "objective":paired::OBJECTIVE, "selection_rule":rule,
        "attempts":attempts,"selected_attempt":index
    });
    if let Some(names) = families {
        search["schedule_families"] = json!(names);
    }
    if let Some(config) = options {
        search["schema"] = json!("makoto.learn.superoptimization.v1");
        search["selection_rule"] = json!({
            "method":"proof-guided-latency-v1", "target":std::env::consts::ARCH, "opaque_callees":true,
            "compiler_profile":if config.tune_compiler { "auto" } else { "release" },
            "budget":config.budget, "confidence_percent":config.confidence, "baseline":0,
            "screen_band":paired::SCREEN_BAND, "finalists":finalists, "confirmation_runs":paired::CONFIRMATIONS,
            "tie_rows":tie_rows,
            "tuning":tuning, "validation":validation
        });
    }
    let text = serde_json::to_string_pretty(&report).map_err(|e| fail(e.to_string()))? + "\n";
    let data = serde_json::to_string_pretty(&search).map_err(|e| fail(e.to_string()))? + "\n";
    publish(out, &snapshot, &text, Some(("synthesis.json", &data)))
        .map_err(|e| fail(format!("could not publish {}: {e}", out.display())))?;
    if ctx.reporter.format() == Format::Human {
        ctx.reporter.text(format!("{item} → {target}. {}\nSelected attempt {index} ({}) from {} proposals on {} rows. Paired ratio {best:.4}×.\nChecked package, learn.json and synthesis.json written to {}\n",
            proof::description(&report["equivalence"]), attempts[index]["family"],attempts.len(),cases.len(),out.display()));
    } else {
        ctx.reporter.record("equivalence", report);
        ctx.reporter.record("synthesis", search);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn family_filter_preserves_proposal_order_and_requires_every_name() {
        let mut proposals = vec![
            ("a", "1".into()),
            ("b", "2".into()),
            ("c", "3".into()),
            ("a", "4".into()),
        ];
        let original = proposals.clone();
        for invalid in [
            "",
            "a,",
            "a,a",
            "a,missing",
            "a, b",
            "a@",
            "a@-1",
            "a@+1",
            "a@2",
            "a@1@0",
            "@0",
            "a@0,a",
            "a,a@1",
            "a@1,a@1",
        ] {
            assert!(retain_families(&mut proposals, invalid).is_err());
        }
        assert_eq!(proposals, original);
        let mut focused = original.clone();
        assert_eq!(
            retain_families(&mut focused, "a@1,b").unwrap(),
            ["a@1", "b"]
        );
        assert_eq!(focused, [original[1].clone(), original[3].clone()]);
        let mut both = original.clone();
        retain_families(&mut both, "a@1,a@0").unwrap();
        assert_eq!(both, [original[0].clone(), original[3].clone()]);
        assert_eq!(retain_families(&mut proposals, "c,a").unwrap(), ["c", "a"]);
        let bodies: Vec<_> = proposals.iter().map(|(_, body)| body.as_str()).collect();
        assert_eq!(bodies, ["1", "3", "4"]);
    }
}
