//! Search the inputs of one checked function. No replacement body, native
//! timing batch, or validation pass can spend extra objective evaluations.
use super::options::{Minimize, Sampling};
use super::shape::{SearchShape, Shape};
use super::{dynamic, fit, refuse, Ctx, Format, FAILURE, SUCCESS};
use crate::{compiler, review};
use makoto_core::{FnId, IntTy, Program, Ty};
use makoto_interp::{Interpreter, Outcome, Value};
use makoto_learn::minimize::{big, minimize, minimize_pool, Stop};
use num_bigint::BigInt;
use serde_json::{json, Value as Json};
use session::Session;
use std::path::Path;
use trace::{Identity, Row, Trace};

mod exact;
mod guide;
mod session;
mod trace;

/// A cheap approximation of the objective. A failed call says nothing.
type Advice<'a> = Box<dyn FnMut(&[Value]) -> Option<BigInt> + 'a>;

pub(super) fn run(ctx: &Ctx, options: &Minimize) -> Result<(), i32> {
    let package = ctx.load().ok_or(FAILURE)?;
    let p = compiler::check(ctx, &package)?.program();
    let fail = |message: String| refuse(ctx, message);
    let id = fit::measurable(p, &options.item).map_err(fail)?;
    let output = &p.func(id).ret;
    if !matches!(output, Ty::Int(_) | Ty::BigInt | Ty::BigUint) {
        return Err(refuse(ctx, "--minimize needs a single integer result"));
    }
    let digest = fit::teacher_digest(p, id)
        .ok_or_else(|| refuse(ctx, "cannot identify the objective's executable closure"))?;
    if let Some(n) = &options.at_most {
        if !exact::contains(output, n) {
            return Err(fail(format!(
                "--at-most {n} is outside {}",
                output.display(p)
            )));
        }
    }

    let interp = Interpreter::new(p)
        .map_err(|e| fail(e.to_string()))?
        .with_contract_checking(false);
    // The exact output, if the call completed cleanly, and its steps.
    let call = |id: FnId, args: &[Value]| {
        let run = interp
            .run_function(id, args, &[], &mut std::io::sink())
            .map_err(|e| e.to_string())?;
        let value = match &run.outcome {
            Outcome::Returned(value) if fit::clean_run(&run) => integer(value, &p.func(id).ret),
            _ => None,
        };
        Ok::<_, String>((value, run.steps))
    };
    let mut steps = 0;
    let measure = |args: &[Value]| {
        let (value, n) = call(id, args)?;
        steps += n;
        value.ok_or_else(|| format!("{} failed during minimization", options.item))
    };
    let mut guide_steps = 0;
    let advise = match &options.guide {
        None => None,
        Some(name) => {
            let guide = guide::load(p, id, name).map_err(fail)?;
            let (call, steps) = (&call, &mut guide_steps);
            Some(Box::new(move |args: &[Value]| {
                let (value, n) = call(guide, args).ok()?;
                *steps += n;
                value
            }) as Advice)
        }
    };

    let f = p.func(id);
    let types = f.params.iter().map(|v| &f.locals[v.local.index()].ty);
    let identity = Identity {
        item: options.item.to_string(),
        teacher_model: format!("sha256:{digest}"),
        input_types: types.map(|ty| ty.display(p).to_string()).collect(),
        output_type: output.display(p).to_string(),
    };
    let domain = Domain::load(p, id, options).map_err(fail)?;
    let mut session = Session::open(options, domain, &identity, output).map_err(fail)?;
    let report = ctx.reporter.format() != Format::Human;
    let result = session
        .search(options, output, measure, advise, report)
        .map_err(fail)?;
    let stop = match result.stop {
        Stop::Target => "target",
        Stop::Budget => "budget",
        Stop::Exhausted => "exhausted",
        Stop::LowerBound => "type-minimum",
    };
    let met = options.at_most.as_ref().map(|t| result.value <= *t);
    let resumed = options.resume.is_some().then_some(result.reused);
    if !report {
        let mut location = result
            .index
            .map(|i| format!("input row {i}"))
            .unwrap_or_default();
        if let Some(coords) = result.input {
            location.push_str(&format!(" [{}]", coords.join(", ")));
        }
        let new = if resumed.is_some() { "new " } else { "" };
        let unit = if result.evaluations == 1 {
            "evaluation"
        } else {
            "evaluations"
        };
        let saved = resumed.map_or(String::new(), |n| format!(" and {n} saved"));
        ctx.reporter.text(format!(
            "Best measured {} output {} at {} after {} {new}{unit}{saved} ({stop}).\n",
            options.item,
            result.value,
            location.trim(),
            result.evaluations
        ));
        if session.rechecks > 0 {
            ctx.reporter
                .text("The best saved input was measured again and gave the same output.\n");
        }
        if let (Some(name), Some(g)) = (&options.guide, &result.guidance) {
            ctx.reporter.text(format!(
                "Evaluated the guide {name} {} times. Inputs it proposed: {}, of which improved the result: {}.\n",
                g.evaluations, g.proposals, g.improvements
            ));
        }
        if result.descent.is_some() {
            ctx.reporter.text(
                "The output was still falling at the farthest inputs measured, so it may have no minimum.\n",
            );
        }
        if let Some(limit) = &options.at_most {
            let status = if met == Some(true) { "met" } else { "missed" };
            ctx.reporter
                .text(format!("Target of at most {limit} {status}.\n"));
        }
    } else {
        let guide = options.guide.as_ref().zip(result.guidance.as_ref());
        ctx.reporter.record("learn", json!({"report": {
            "schema": "makoto.learn.minimize.v1",
            "item": identity.item, "teacher_model": identity.teacher_model,
            "input_sources": package.inventory.tree, "review_digest": review::candidate(&package),
            "domain": session.domain.describe(), "output_type": identity.output_type,
            "budget": options.probes, "evaluations": result.evaluations, "teacher_steps": steps,
            "at_most": options.at_most.as_ref().map(ToString::to_string), "target_met": met,
            "stop": stop, "best": {"input": result.input, "index": result.index, "value": result.value.to_string()},
            "resumed": resumed.map(|n| json!({
                "observations": n, "outside_domain": session.outside, "rechecks": session.rechecks})),
            "guide": guide.map(|(name, g)| json!({
                "item": name.to_string(), "evaluations": g.evaluations, "steps": guide_steps,
                "minimizer": g.start.as_ref().map(|x| exact::strings(x)),
                "proposals": g.proposals, "improvements": g.improvements})),
            "unbounded_evidence": result.descent.as_ref().map(|d| json!({
                "coordinates": d.axes, "improvements": d.steps})),
            "model": result.model
        }}));
    }
    // Report the result even when the file cannot be written.
    session.save().map_err(fail)?;
    if met == Some(false) {
        Err(FAILURE)
    } else {
        Ok(())
    }
}

/// Print a saved search. This needs no package and evaluates nothing.
pub(super) fn inspect(ctx: &Ctx, path: &Path) -> i32 {
    let trace = match Trace::read(path) {
        Ok(trace) => trace,
        Err(e) => return refuse(ctx, e),
    };
    if ctx.reporter.format() == Format::Human {
        ctx.reporter.text(trace.text());
    } else {
        ctx.reporter
            .record("learn", json!({"report": trace.report()}));
    }
    SUCCESS
}

// The exact integer in a value that really has the declared type.
fn integer(value: &Value, ty: &Ty) -> Option<BigInt> {
    let n = match value {
        Value::BigInt(n, unsigned) if *ty == Ty::big(*unsigned) => (**n).clone(),
        _ => {
            let (n, t) = value.as_big()?;
            (*ty == Ty::Int(t)).then_some(n)?
        }
    };
    exact::contains(ty, &n).then_some(n)
}

struct Found {
    value: BigInt,
    input: Option<Vec<String>>,
    index: Option<usize>,
    // New measurements, and those from a saved search.
    evaluations: usize,
    reused: usize,
    stop: Stop,
    descent: Option<big::Descent>,
    guidance: Option<big::Guidance>,
    model: Json,
}

enum Domain {
    Box {
        shape: SearchShape,
        lower: Vec<u128>,
        spans: Vec<u128>,
    },
    Numeric(SearchShape, Vec<Vec<u128>>, String),
    Encoded(&'static str, dynamic::Encoding),
    ExactBox(SearchShape, Vec<exact::Bound>),
    ExactPool(SearchShape, Vec<Vec<BigInt>>, String),
}

fn translate(lower: &[u128], row: &[u128]) -> Vec<u128> {
    lower.iter().zip(row).map(|(a, b)| a + b).collect()
}

fn pool<T: Ord>(
    raw: &[Json],
    encode: impl Fn(&[Json]) -> Result<T, String>,
) -> Result<Vec<T>, String> {
    let rows: Vec<_> = raw
        .iter()
        .enumerate()
        .map(|(i, row)| {
            encode(
                row.as_array()
                    .ok_or_else(|| format!("expected an array at input row {i}"))?,
            )
            .map_err(|e| format!("input row {i}: {e}"))
        })
        .collect::<Result<_, _>>()?;
    let mut seen = std::collections::BTreeSet::new();
    for (i, row) in rows.iter().enumerate() {
        if !seen.insert(row) {
            return Err(format!("duplicate --inputs row {i}"));
        }
    }
    Ok(rows)
}

fn features(data: &dynamic::Encoding) -> Vec<Vec<u128>> {
    data.rows
        .iter()
        .map(|row| {
            row.iter()
                .zip(&data.bounds)
                .map(|(x, b)| u128::from(x.abs_diff(b.min)))
                .collect()
        })
        .collect()
}

impl Domain {
    fn load(p: &Program, id: FnId, options: &Minimize) -> Result<Self, String> {
        if let Some(path) = &options.inputs {
            Shape::check_signature(p, id, id)?;
            if let Some((kind, encoding)) = dynamic::load(p, id, &Sampling::Provided(path.clone()))?
            {
                return Ok(Self::Encoded(kind, encoding));
            }
        }
        let shape = SearchShape::new(p, id)?;
        // Saved and guided searches always use exact coordinates.
        let exact =
            options.traced() || p.func(id).ret.is_big() || shape.axes.iter().any(Ty::is_big);
        if let Some(path) = &options.inputs {
            let Json::Array(raw) = dynamic::read_json(path)? else {
                unreachable!()
            };
            let digest = dynamic::input_digest(&raw);
            return if exact {
                let rows = pool(&raw, |row| exact::row(&shape, row))?;
                Ok(Self::ExactPool(shape, rows, digest))
            } else {
                let rows = pool(&raw, |row| shape.encode(row))?;
                Ok(Self::Numeric(shape, rows, digest))
            };
        }
        if exact {
            let bounds = exact::bounds(&shape, options)?;
            return Ok(Self::ExactBox(shape, bounds));
        }
        let (lower, spans) = if let Some(bounds) = &options.bounds {
            let (lo, hi): (Vec<_>, Vec<_>) = bounds.iter().cloned().map(|[a, b]| (a, b)).unzip();
            let lower = shape.encode(&lo)?;
            let mut spans = shape.encode(&hi)?;
            for (x, l) in spans.iter_mut().zip(&lower) {
                *x = x
                    .checked_sub(*l)
                    .ok_or("--bounds minimum exceeds maximum")?;
            }
            (lower, spans)
        } else {
            let spans = shape.maxes();
            (vec![0; spans.len()], spans)
        };
        Ok(Self::Box {
            shape,
            lower,
            spans,
        })
    }

    // `measure` also receives what identifies the input in a saved row.
    fn search(
        &self,
        options: &Minimize,
        output: &Ty,
        prior: Vec<Row>,
        mut measure: impl FnMut(&[Value], Option<&[BigInt]>, Option<usize>) -> Result<BigInt, String>,
        mut advise: Option<Advice>,
        report: bool,
    ) -> Result<Found, String> {
        let probes = options.probes;
        let target = options.at_most.as_ref();
        let floor = exact::range(output).0;
        let floor = floor.as_ref();
        let mut encoded_rows = Vec::new();
        let indexed = |prior: Vec<Row>| -> Vec<_> {
            let rows = prior.into_iter();
            rows.map(|r| (r.index.expect("a checked index"), r.value))
                .collect()
        };
        let result = match self {
            Self::ExactBox(shape, bounds) => {
                let search = big::Search {
                    bounds,
                    budget: probes,
                    target,
                    floor,
                    prior: prior
                        .into_iter()
                        .map(|r| (r.input.expect("checked coordinates"), r.value))
                        .collect(),
                    guide: advise.as_mut().map(|advise| {
                        Box::new(|x: &[BigInt]| advise(&shape.exact_arguments(x))) as big::Guide
                    }),
                };
                search.run(|x| measure(&shape.exact_arguments(x), Some(x), None))?
            }
            Self::ExactPool(shape, rows, _) => {
                let search = big::Candidates {
                    rows,
                    budget: probes,
                    target,
                    floor,
                    prior: indexed(prior),
                    guide: advise.as_mut().map(|advise| {
                        Box::new(|i: usize| advise(&shape.exact_arguments(&rows[i])))
                            as big::IndexGuide
                    }),
                };
                search
                    .run(|i| measure(&shape.exact_arguments(&rows[i]), Some(&rows[i]), Some(i)))?
            }
            Self::Encoded(_, data) if options.traced() || output.is_big() => {
                encoded_rows = features(data)
                    .into_iter()
                    .map(|row| row.into_iter().map(BigInt::from).collect())
                    .collect();
                let search = big::Candidates {
                    rows: &encoded_rows,
                    budget: probes,
                    target,
                    floor,
                    prior: indexed(prior),
                    guide: advise.as_mut().map(|advise| {
                        Box::new(|i: usize| advise(&data.arguments[i])) as big::IndexGuide
                    }),
                };
                search.run(|i| measure(&data.arguments[i], None, Some(i)))?
            }
            _ => {
                let Ty::Int(t) = output else { unreachable!() };
                return self.machine(options, *t, |args| measure(args, None, None), report);
            }
        };
        let best = &result.observations[result.best];
        let encoded = matches!(self, Self::Encoded(..));
        let model = if report {
            let spans = match self {
                Self::ExactBox(_, bounds) => exact::spans(bounds),
                Self::ExactPool(_, rows, _) => exact::pool_spans(rows),
                _ => exact::pool_spans(&encoded_rows),
            };
            let trace: Vec<_> = result
                .observations
                .iter()
                .map(|o| {
                    let mut row = json!({"index": o.index, "value": o.value.to_string()});
                    row[if encoded { "features" } else { "input" }] =
                        json!(exact::strings(&o.input));
                    row
                })
                .collect();
            json!({"family": if best.index.is_some() { "big-pool-v2" } else { "big-models-v2" },
                "spans": spans, "observations": trace})
        } else {
            Json::Null
        };
        Ok(Found {
            value: best.value.clone(),
            input: (!encoded).then(|| exact::strings(&best.input)),
            index: best.index,
            evaluations: result.observations.len() - result.reused,
            reused: result.reused,
            stop: result.stop,
            descent: result.descent,
            guidance: result.guidance,
            model,
        })
    }

    // Preserve the fixed-width algorithm, its deterministic probe order and its report.
    fn machine(
        &self,
        options: &Minimize,
        output: IntTy,
        mut measure: impl FnMut(&[Value]) -> Result<BigInt, String>,
        report: bool,
    ) -> Result<Found, String> {
        let min = output.min_big();
        let offset = |n: &BigInt| u128::try_from(n - &min).expect("checked machine integer");
        let target = options.at_most.as_ref().map(offset);
        let mut evaluate = |args: &[Value]| measure(args).map(|n| offset(&n));
        let probes = options.probes;
        let result = match self {
            Self::Box {
                shape,
                lower,
                spans,
            } => minimize(spans, probes, target, |x| {
                evaluate(&shape.arguments(&translate(lower, x)))
            }),
            Self::Numeric(shape, rows, _) => minimize_pool(rows, probes, target, |i| {
                evaluate(&shape.arguments(&rows[i]))
            }),
            Self::Encoded(_, data) => minimize_pool(&features(data), probes, target, |i| {
                evaluate(&data.arguments[i])
            }),
            _ => unreachable!(),
        }?;
        let display = |row: &[u128]| match self {
            Self::Box { shape, lower, .. } => Some(shape.display(&translate(lower, row))),
            Self::Numeric(shape, ..) => Some(shape.display(row)),
            Self::Encoded(..) => None,
            _ => unreachable!(),
        };
        let model = if report {
            let trace: Vec<_> = result
                .model
                .observations()
                .iter()
                .map(|o| {
                    let mut row = json!({"index": o.index, "value": (&min + o.value).to_string()});
                    if let Some(coords) = display(&o.input) {
                        row["input"] = json!(coords);
                    } else {
                        row["features"] =
                            json!(o.input.iter().map(u128::to_string).collect::<Vec<_>>());
                    }
                    row
                })
                .collect();
            json!({"family": if result.index.is_some() { "nearest-pool-v1" } else { "nearest-lines-v1" },
                "spans":result.model.spans().iter().map(u128::to_string).collect::<Vec<_>>(), "observations":trace})
        } else {
            Json::Null
        };
        Ok(Found {
            value: min + result.value,
            input: display(&result.input),
            index: result.index,
            evaluations: result.evaluations,
            reused: 0,
            stop: result.stop,
            descent: None,
            guidance: None,
            model,
        })
    }

    fn describe(&self) -> Json {
        match self {
            Self::Box {
                shape,
                lower,
                spans,
            } => json!({"kind": "box",
                "min": shape.display(lower), "max": shape.display(&translate(lower, spans))}),
            Self::ExactBox(_, bounds) => exact::describe(bounds),
            Self::Numeric(_, rows, digest) => {
                json!({"kind":"numeric", "rows":rows.len(), "digest":digest})
            }
            Self::ExactPool(_, rows, digest) => {
                json!({"kind":"numeric", "rows":rows.len(), "digest":digest})
            }
            Self::Encoded(kind, data) => {
                json!({"kind":kind, "rows":data.rows.len(), "digest":data.input_digest,
                "features":data.names, "feature_min":data.bounds.iter().map(|b| b.min).collect::<Vec<_>>()})
            }
        }
    }
}
