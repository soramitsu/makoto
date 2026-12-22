//! Search the inputs of one checked function. No replacement body, native
//! timing batch, or validation pass can spend extra objective evaluations.
use super::options::{Minimize, Sampling};
use super::shape::{SearchShape, Shape};
use super::{dynamic, fit, refuse, Ctx, Format, FAILURE};
use crate::{compiler, review};
use makoto_core::{FnId, IntTy, Program, Ty};
use makoto_interp::{Interpreter, Outcome, Value};
use makoto_learn::minimize::{big, minimize, minimize_pool, Stop};
use num_bigint::BigInt;
use serde_json::{json, Value as Json};

mod exact;

pub(super) fn run(ctx: &Ctx, options: &Minimize) -> Result<(), i32> {
    let package = ctx.load().ok_or(FAILURE)?;
    let p = compiler::check(ctx, &package)?.program();
    let fail = |message: String| refuse(ctx, message);
    let id = fit::measurable(p, &options.item).map_err(fail)?;
    let output = &p.func(id).ret;
    if !matches!(output, Ty::Int(_) | Ty::BigInt | Ty::BigUint) {
        return Err(refuse(ctx, "--minimize needs a single integer result"));
    }
    let identity = fit::teacher_digest(p, id)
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
    let mut steps = 0;
    let measure = |args: &[Value]| {
        let run = interp
            .run_function(id, args, &[], &mut std::io::sink())
            .map_err(|e| e.to_string())?;
        steps += run.steps;
        if fit::clean_run(&run) {
            if let Outcome::Returned(value) = run.outcome {
                match value {
                    Value::BigInt(n, unsigned)
                        if *output == Ty::big(unsigned) && exact::contains(output, &n) =>
                    {
                        return Ok(*n)
                    }
                    v => {
                        if let Some((n, ty)) = v.as_big() {
                            if *output == Ty::Int(ty) && ty.contains_big(&n) {
                                return Ok(n);
                            }
                        }
                    }
                }
            }
        }
        Err(format!("{} failed during minimization", options.item))
    };
    let domain = Domain::load(p, id, options).map_err(fail)?;
    let result = domain
        .search(
            options,
            output,
            measure,
            ctx.reporter.format() != Format::Human,
        )
        .map_err(fail)?;
    let stop = match result.stop {
        Stop::Target => "target",
        Stop::Budget => "budget",
        Stop::Exhausted => "exhausted",
        Stop::LowerBound => "type-minimum",
    };
    let met = options.at_most.as_ref().map(|t| result.value <= *t);
    if ctx.reporter.format() == Format::Human {
        let mut location = result
            .index
            .map(|i| format!("input row {i}"))
            .unwrap_or_default();
        if let Some(coords) = result.input {
            location.push_str(&format!(" [{}]", coords.join(", ")));
        }
        let unit = if result.evaluations == 1 {
            "evaluation"
        } else {
            "evaluations"
        };
        ctx.reporter.text(format!(
            "Best measured {} output {} at {} after {} {unit} ({stop}).\n",
            options.item,
            result.value,
            location.trim(),
            result.evaluations
        ));
        if let Some(limit) = &options.at_most {
            let status = if met == Some(true) { "met" } else { "missed" };
            ctx.reporter
                .text(format!("Target of at most {limit} {status}.\n"));
        }
    } else {
        ctx.reporter.record("learn", json!({"report": {
            "schema": "makoto.learn.minimize.v1",
            "item": options.item.to_string(), "teacher_model": format!("sha256:{identity}"),
            "input_sources": package.inventory.tree, "review_digest": review::candidate(&package),
            "domain": domain.describe(), "output_type": output.display(p).to_string(),
            "budget": options.probes, "evaluations": result.evaluations, "teacher_steps": steps,
            "at_most": options.at_most.as_ref().map(ToString::to_string), "target_met": met,
            "stop": stop, "best": {"input": result.input, "index": result.index, "value": result.value.to_string()},
            "model": result.model
        }}));
    }
    if met == Some(false) {
        Err(FAILURE)
    } else {
        Ok(())
    }
}

struct Search {
    value: BigInt,
    input: Option<Vec<String>>,
    index: Option<usize>,
    evaluations: usize,
    stop: Stop,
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
        let exact = p.func(id).ret.is_big() || shape.axes.iter().any(Ty::is_big);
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

    fn search(
        &self,
        options: &Minimize,
        output: &Ty,
        mut measure: impl FnMut(&[Value]) -> Result<BigInt, String>,
        report: bool,
    ) -> Result<Search, String> {
        let probes = options.probes;
        let target = options.at_most.as_ref();
        let floor = exact::range(output).0;
        let floor = floor.as_ref();
        let mut encoded_rows = Vec::new();
        let result = match self {
            Self::ExactBox(shape, bounds) => big::minimize(bounds, probes, target, floor, |x| {
                measure(&shape.exact_arguments(x))
            })?,
            Self::ExactPool(shape, rows, _) => {
                big::minimize_pool(rows, probes, target, floor, |i| {
                    measure(&shape.exact_arguments(&rows[i]))
                })?
            }
            Self::Encoded(_, data) if output.is_big() => {
                encoded_rows = features(data)
                    .into_iter()
                    .map(|row| row.into_iter().map(BigInt::from).collect())
                    .collect();
                big::minimize_pool(&encoded_rows, probes, target, floor, |i| {
                    measure(&data.arguments[i])
                })?
            }
            _ => {
                let Ty::Int(t) = output else { unreachable!() };
                return self.machine(options, *t, measure, report);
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
            json!({"family": if best.index.is_some() { "big-pool-v1" } else { "big-lines-v1" },
                "spans": spans, "observations": trace})
        } else {
            Json::Null
        };
        Ok(Search {
            value: best.value.clone(),
            input: (!encoded).then(|| exact::strings(&best.input)),
            index: best.index,
            evaluations: result.observations.len(),
            stop: result.stop,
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
    ) -> Result<Search, String> {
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
        Ok(Search {
            value: min + result.value,
            input: display(&result.input),
            index: result.index,
            evaluations: result.evaluations,
            stop: result.stop,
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
