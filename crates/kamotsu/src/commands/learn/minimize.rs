//! Search the inputs of one checked function. No replacement body, native
//! timing batch, or validation pass can spend extra objective evaluations.
use super::options::{Minimize, Sampling};
use super::shape::{SearchShape, Shape};
use super::{dynamic, fit, refuse, Ctx, Format, FAILURE};
use crate::{compiler, review};
use makoto_core::{FnId, Program, Ty};
use makoto_interp::{Interpreter, Outcome, Value};
use makoto_learn::minimize::{minimize, minimize_pool, Minimum, Stop};
use serde_json::{json, Value as Json};

pub(super) fn run(ctx: &Ctx, options: &Minimize) -> Result<(), i32> {
    let package = ctx.load().ok_or(FAILURE)?;
    let p = compiler::check(ctx, &package)?.program();
    let fail = |message: String| refuse(ctx, message);
    let id = fit::teacher(p, &options.item).map_err(fail)?;
    let Ty::Int(output) = p.func(id).ret else {
        return Err(refuse(ctx, "--minimize needs a single integer result"));
    };
    let identity = fit::teacher_digest(p, id)
        .ok_or_else(|| refuse(ctx, "cannot identify the objective's executable closure"))?;
    let target = options
        .at_most
        .as_ref()
        .map(|n| {
            if !output.contains_big(n) {
                return Err(refuse(ctx, format!("--at-most {n} is outside {output}")));
            }
            Ok(u128::try_from(n - output.min_big()).expect("in-range offset"))
        })
        .transpose()?;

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
                if let Some((n, ty)) = value.as_big() {
                    if ty == output && ty.contains_big(&n) {
                        return Ok(u128::try_from(n - ty.min_big()).expect("in-range offset"));
                    }
                }
            }
        }
        Err(format!("{} failed during minimization", options.item))
    };
    let domain = Domain::load(p, id, options).map_err(fail)?;
    let result = domain
        .search(options.probes, target, measure)
        .map_err(fail)?;
    let display = |x| (output.min_big() + num_bigint::BigInt::from(x)).to_string();
    let value = display(result.value);
    let stop = match result.stop {
        Stop::Target => "target",
        Stop::Budget => "budget",
        Stop::Exhausted => "exhausted",
        Stop::LowerBound => "type-minimum",
    };
    let met = target.map(|t| result.value <= t);
    let input = domain.display(&result.input);
    if ctx.reporter.format() == Format::Human {
        let mut location = result
            .index
            .map(|i| format!("input row {i}"))
            .unwrap_or_default();
        if let Some(coords) = input {
            location.push_str(&format!(" [{}]", coords.join(", ")));
        }
        let unit = if result.evaluations == 1 {
            "evaluation"
        } else {
            "evaluations"
        };
        ctx.reporter.text(format!(
            "Best measured {} output {value} at {} after {} {unit} ({stop}).\n",
            options.item,
            location.trim(),
            result.evaluations
        ));
        if let Some(limit) = &options.at_most {
            let status = if met == Some(true) { "met" } else { "missed" };
            ctx.reporter
                .text(format!("Target of at most {limit} {status}.\n"));
        }
    } else {
        let trace: Vec<_> = result
            .model
            .observations()
            .iter()
            .map(|o| {
                let mut row = json!({"index": o.index, "value": display(o.value)});
                if let Some(coords) = domain.display(&o.input) {
                    row["input"] = json!(coords);
                } else {
                    row["features"] =
                        json!(o.input.iter().map(u128::to_string).collect::<Vec<_>>());
                }
                row
            })
            .collect();
        ctx.reporter.record("learn", json!({"report": {
            "schema": "makoto.learn.minimize.v1",
            "item": options.item.to_string(), "teacher_model": format!("sha256:{identity}"),
            "input_sources": package.inventory.tree, "review_digest": review::candidate(&package),
            "domain": domain.describe(), "output_type": output.to_string(),
            "budget": options.probes, "evaluations": result.evaluations, "teacher_steps": steps,
            "at_most": options.at_most.as_ref().map(ToString::to_string), "target_met": met,
            "stop": stop, "best": {"input": input, "index": result.index, "value": value},
            "model": {"family": if result.index.is_some() { "nearest-pool-v1" } else { "nearest-lines-v1" },
                "spans": result.model.spans().iter().map(u128::to_string).collect::<Vec<_>>(),
                "observations": trace}
        }}));
    }
    // A requested threshold is a testable criterion. Preserve the incumbent
    // and its measurements in the report even if the command misses it.
    if met == Some(false) {
        Err(FAILURE)
    } else {
        Ok(())
    }
}

enum Domain {
    Box {
        shape: SearchShape,
        lower: Vec<u128>,
        spans: Vec<u128>,
    },
    Numeric(SearchShape, Vec<Vec<u128>>, String),
    Encoded(&'static str, dynamic::Encoding),
}

// Bounds have already been checked against the parameter type. The sum is
// at most the upper offset even for the interval i128::MIN..=i128::MAX.
fn translate(lower: &[u128], row: &[u128]) -> Vec<u128> {
    lower.iter().zip(row).map(|(a, b)| a + b).collect()
}

impl Domain {
    fn load(p: &Program, id: FnId, options: &Minimize) -> Result<Self, String> {
        let Some(path) = &options.inputs else {
            let shape = SearchShape::new(p, id)?;
            let (lower, spans) = if let Some(bounds) = &options.bounds {
                let (lo, hi): (Vec<_>, Vec<_>) =
                    bounds.iter().cloned().map(|[a, b]| (a, b)).unzip();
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
            return Ok(Self::Box {
                shape,
                lower,
                spans,
            });
        };
        Shape::check_signature(p, id, id)?;
        if let Some((kind, encoding)) = dynamic::load(p, id, &Sampling::Provided(path.clone()))? {
            return Ok(Self::Encoded(kind, encoding));
        }
        let shape = SearchShape::new(p, id)?;
        let Json::Array(raw) = dynamic::read_json(path)? else {
            unreachable!()
        };
        let rows: Vec<_> = raw
            .iter()
            .enumerate()
            .map(|(i, row)| {
                shape
                    .encode(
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
        Ok(Self::Numeric(shape, rows, dynamic::input_digest(&raw)))
    }

    fn search(
        &self,
        probes: usize,
        target: Option<u128>,
        mut measure: impl FnMut(&[Value]) -> Result<u128, String>,
    ) -> Result<Minimum, String> {
        match self {
            Self::Box {
                shape,
                lower,
                spans,
            } => minimize(spans, probes, target, |x| {
                measure(&shape.arguments(&translate(lower, x)))
            }),
            Self::Numeric(shape, rows, _) => minimize_pool(rows, probes, target, |i| {
                measure(&shape.arguments(&rows[i]))
            }),
            Self::Encoded(_, data) => {
                let rows: Vec<_> = data
                    .rows
                    .iter()
                    .map(|row| {
                        row.iter()
                            .zip(&data.bounds)
                            .map(|(x, b)| u128::from(x.abs_diff(b.min)))
                            .collect()
                    })
                    .collect();
                minimize_pool(&rows, probes, target, |i| measure(&data.arguments[i]))
            }
        }
    }

    fn display(&self, row: &[u128]) -> Option<Vec<String>> {
        match self {
            Self::Box { shape, lower, .. } => Some(shape.display(&translate(lower, row))),
            Self::Numeric(shape, ..) => Some(shape.display(row)),
            Self::Encoded(..) => None,
        }
    }

    fn describe(&self) -> Json {
        match self {
            Self::Box {
                shape,
                lower,
                spans,
            } => json!({"kind": "box",
                "min": shape.display(lower), "max": shape.display(&translate(lower, spans))}),
            Self::Numeric(_, rows, digest) => {
                json!({"kind":"numeric", "rows":rows.len(), "digest":digest})
            }
            Self::Encoded(kind, data) => {
                json!({"kind":kind, "rows":data.rows.len(), "digest":data.input_digest,
                "features":data.names, "feature_min":data.bounds.iter().map(|b| b.min).collect::<Vec<_>>()})
            }
        }
    }
}
