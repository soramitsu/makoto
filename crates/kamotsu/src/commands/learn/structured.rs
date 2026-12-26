//! Score complete graph and tree predictions before native selection.
#[cfg(test)]
mod cases;
mod custom;
mod features;
mod fold;
mod graph;
mod hidden;
mod outputs;
use super::{
    data::benchmark_indices,
    fit::clean_run,
    numeric::stats,
    options::{HiddenWidth, OutputLength, Sampling, Structure, Task},
    shape::Shape,
};
use makoto_base::FileId;
use makoto_core::{FnId, IntTy, LocalOrigin, Program, Ty};
use makoto_interp::{Interpreter, Outcome, Value};
use makoto_learn::{Architecture, Bounds, Config, Objective, Score};
use outputs::Layout as OutputLayout;
use serde_json::{json, Value as Json};

struct Training<'a> {
    program: &'a Program,
    teacher: FnId,
    args: Vec<&'a str>,
    prefix: String,
    config: Config,
    sampling: &'a Sampling,
    structure: Structure,
    hidden: HiddenWidth,
    output_length: OutputLength,
    stop_predicate: Option<FnId>,
    all_inputs: bool,
    output: Bounds,
}
struct Proposal {
    trial: usize,
    body: String,
    alternative: Option<(&'static str, String)>,
    helper: Option<String>,
    params: Json,
    expected: Vec<i64>,
    max_error: u64,
    order: [u64; 3],
}
pub(super) struct Structured {
    arguments: Vec<Vec<Value>>,
    labels: Vec<i64>,
    // Per-input coordinate counts. Empty outputs are examples too.
    lengths: Option<Vec<usize>>,
    output_length: OutputLength,
    output: Option<OutputLayout>,
    steps: u64,
    digest: String,
    sampling: &'static str,
    config: Config,
    trials: Vec<Json>,
    models: Vec<Proposal>,
}

// A loose budget can admit many shallow fits that then fail the sealed
// contract. Reserve the lowest-error fit of each width (and one reducer),
// with both implementations. Fill the remaining slots in latency order.
fn native_ranks(models: impl Iterator<Item = (Option<u64>, u64, bool)>) -> Vec<usize> {
    let mut best = std::collections::BTreeMap::new();
    let mut choices = Vec::new();
    for (rank, (width, error, alternative)) in models.enumerate() {
        let winner = best.entry(width).or_insert((error, rank));
        *winner = (*winner).min((error, rank));
        choices.push((rank, width, 1 + usize::from(alternative)));
    }
    choices.sort_by_key(|&(rank, width, _)| rank != best[&width].1);
    let mut remaining = super::MAX_ATTEMPTS;
    let mut ranks = Vec::new();
    for (rank, _, cost) in choices {
        if cost <= remaining {
            ranks.push(rank);
            remaining -= cost;
        }
    }
    // Retain the original order for native timing ties.
    ranks.sort_unstable();
    ranks
}

#[test]
fn native_shortlist_includes_exact_wide_models_even_after_many_reducers() {
    let reducers = std::iter::repeat_n((None, 1, false), 20);
    let graphs = (1..=4).flat_map(|w| [7, 0, 0].map(|e| (Some(w), e, true)));
    let ranks = native_ranks(reducers.chain(graphs));
    assert_eq!(ranks, [0, 1, 2, 3, 4, 5, 6, 7, 21, 24, 27, 30]);
}

#[test]
fn correct_roots_cannot_hide_errors_at_other_subtrees() {
    let mut fit = Structured {
        arguments: vec![vec![]],
        labels: vec![255],
        lengths: None,
        output_length: OutputLength::Aligned,
        output: None,
        steps: 0,
        digest: String::new(),
        sampling: "provided",
        config: Config {
            max_error: 2,
            objective: Objective::Accuracy,
            architecture: Architecture::Auto,
        },
        trials: vec![],
        models: vec![],
    };
    for err in [3, 2] {
        fit.propose(
            json!({"family":"fold", "hidden_width":2, "subtree_max_error":err}),
            2,
            vec![255],
            "255u8".into(),
            None,
            None,
        )
        .unwrap();
    }
    assert_eq!(fit.trials[0]["rejection"], "error budget");
    assert_eq!(fit.trials[0]["subtree_max_error"], 3);
    assert_eq!(fit.models.len(), 1);
    assert_eq!(fit.models[0].max_error, 2);
}

fn observe(p: &Program, id: FnId, args: &[Vec<Value>]) -> Result<(Vec<i64>, u64), String> {
    observe_outputs(p, id, args, None, None)
}

fn observe_outputs(
    p: &Program,
    id: FnId,
    args: &[Vec<Value>],
    output: Option<OutputLayout>,
    mut lengths: Option<(OutputLength, &mut Vec<usize>)>,
) -> Result<(Vec<i64>, u64), String> {
    let interp = Interpreter::new(p)
        .map_err(|e| e.to_string())?
        .with_contract_checking(false);
    let mut values = Vec::with_capacity(args.len());
    let mut steps = 0;
    let limit = output.map_or(64, |o| o.batch_limit());
    let mut row = 0;
    for chunk in args.chunks(limit) {
        let batch: Vec<_> = chunk.iter().cloned().map(|row| (row, vec![])).collect();
        for run in interp
            .run_function_batch(id, &batch)
            .map_err(|e| e.to_string())?
        {
            if clean_run(&run) {
                if let Outcome::Returned(value) = run.outcome {
                    steps += run.steps;
                    if let Some(o) = output {
                        let start = values.len();
                        if let Some((mode, lengths)) = &mut lengths {
                            let rows = o.rows.ok_or("learned lengths require an owned vector")?;
                            match mode {
                                OutputLength::Stream
                                | OutputLength::Stop
                                | OutputLength::Predicate
                                | OutputLength::Function
                                | OutputLength::Generalize
                                | OutputLength::Sequence => {
                                    rows.flatten_sequence(&value, &mut values)
                                }
                                OutputLength::Learned => rows.flatten_learned(
                                    &value,
                                    o.values(&args[row]) / o.width,
                                    &mut values,
                                ),
                                OutputLength::Aligned => unreachable!(),
                            }
                            .map_err(|e| format!("observation {row}: {e}"))?;
                            lengths.push(values.len() - start);
                        } else {
                            o.flatten(&value, &args[row], &mut values)
                                .map_err(|e| format!("observation {row}: {e}"))?;
                        }
                    } else if let Value::Int(value, _) = value {
                        values
                            .push(i64::try_from(value).map_err(|_| "integer output exceeds i64")?);
                    } else {
                        return Err("expected scalar integer output".into());
                    }
                    row += 1;
                    continue;
                }
            }
            return Err(format!("{} failed on observation {}", p.func(id).name, row));
        }
    }
    Ok((values, steps))
}

impl Structured {
    pub(super) fn train(
        p: &Program,
        teacher: FnId,
        target: FnId,
        task: &Task,
    ) -> Result<Option<Self>, String> {
        let Task::Approx {
            structure,
            output_length,
            stop_predicate,
            all_inputs,
            hops,
            hidden,
            max_error,
            architecture,
            objective,
            sampling,
            probes,
            ..
        } = task
        else {
            unreachable!()
        };
        // Active acquisition uses fixed feature encoders. Neither graph
        // training nor recursive subtree queries respect that label budget.
        if probes.is_some() || !matches!(architecture, None | Some(Architecture::Auto)) {
            return Ok(None);
        }
        let steps = super::sequence::has_steps(p.func(teacher))
            && super::rows::Rows::read(p, &p.func(teacher).ret).is_some();
        let channels = features::channels(p, teacher);
        let graph = graph::accepts(p, teacher) || channels.is_some();
        let fold = fold::accepts(p, teacher);
        if steps
            && (fold || graph)
            && !matches!(
                output_length,
                OutputLength::Stream
                    | OutputLength::Stop
                    | OutputLength::Predicate
                    | OutputLength::Function
                    | OutputLength::Generalize
                    | OutputLength::Sequence
            )
        {
            return Err(
                "a trailing usize step count requires --output-length stream, sequence, stop, predicate, function or generalize"
                    .into(),
            );
        }
        if *output_length != OutputLength::Aligned
            && (!(fold || graph) || super::rows::Rows::read(p, &p.func(teacher).ret).is_none())
        {
            return Err(
                "--output-length requires a graph or tree with an owned vector result".into(),
            );
        }
        if (*structure == Structure::Gnn
            || hops.is_some()
            || (*hidden != HiddenWidth::Adaptive && !fold))
            && !graph
        {
            return Err("gnn, --hops and graph widths require 1..=8 node byte slices, two u32 endpoint slices, 0..=8 edge byte slices and either a u32 root with a byte or byte-vector result, or per-node byte arrays or vectors".into());
        }
        if *structure == Structure::Fold && !fold {
            // Scalar sequences use a shared reduction loop and an affine
            // readout. The recursive record fitter has a different layout.
            let f = p.func(teacher);
            if let [arg] = f.params.as_slice() {
                if arg.mode == makoto_core::ParamMode::Ref
                    && matches!(f.locals[arg.local.index()].ty, Ty::Slice(_) | Ty::Vec(_))
                {
                    return Ok(None);
                }
            }
            return Err(
                "fold requires one shared recursive record or scalar slice or vector".into(),
            );
        }
        let use_fold = *structure == Structure::Fold
            || (fold
                && (*hidden != HiddenWidth::Adaptive
                    || !matches!(p.func(teacher).ret, Ty::Int(_))
                    || fold::recursive_teacher(p, teacher)));
        if !graph && !use_fold {
            return Ok(None);
        }
        let f = p.func(target);
        let args = f
            .params
            .iter()
            .map(|a| match &f.locals[a.local.index()].origin {
                LocalOrigin::Source { name, .. } => Ok(name.as_str()),
                _ => Err("expected a named argument"),
            })
            .collect::<Result<Vec<_>, _>>()?;
        let mut prefix = String::from("learn");
        while args.iter().any(|s| s.starts_with(&prefix))
            || p.fns.iter().any(|f| f.name.name.starts_with(&prefix))
        {
            prefix.push('_');
        }
        Shape::check_signature(p, teacher, target)?;
        let output = if graph || !matches!(f.ret, Ty::Int(_)) {
            Bounds { min: 0, max: 255 }
        } else {
            let Ty::Int(ty) = f.ret else { unreachable!() };
            Bounds {
                min: ty.min() as i64,
                max: ty.max() as i64,
            }
        };
        let (stop_predicate, hidden) = if let Some(name) = stop_predicate {
            let rows = super::rows::Rows::read(p, &f.ret)
                .ok_or("a stop predicate requires vector output")?;
            let (id, width) = custom::validate(p, target, name, rows.width, *hidden)?;
            (Some(id), HiddenWidth::Fixed(width))
        } else {
            (None, *hidden)
        };
        let training = Training {
            program: p,
            teacher,
            args,
            prefix,
            config: Config {
                max_error: *max_error,
                objective: *objective,
                architecture: Architecture::Auto,
            },
            sampling,
            structure: *structure,
            hidden,
            stop_predicate,
            output_length: if steps
                && !matches!(
                    output_length,
                    OutputLength::Stop
                        | OutputLength::Predicate
                        | OutputLength::Function
                        | OutputLength::Generalize
                ) {
                OutputLength::Stream
            } else {
                *output_length
            },
            all_inputs: *all_inputs,
            output,
        };
        let mut result = if let Some(channels) = channels {
            features::train(&training, channels, hops.unwrap_or(3))?
        } else if graph {
            graph::train(&training, hops.unwrap_or(3))?
        } else {
            fold::train(&training)?
        };
        if result.models.is_empty() {
            let best = result
                .trials
                .iter()
                .filter_map(|t| {
                    t["score"]["max_error"]
                        .as_u64()
                        .map(|root| root.max(t["subtree_max_error"].as_u64().unwrap_or(0)))
                })
                .min();
            let reason = best
                .map(|v| format!(" (best measured error {v})"))
                .unwrap_or_default();
            return Err(format!(
                "no {} model fits --max-error {max_error}{reason}",
                if graph { "graph" } else { "fold" }
            ));
        }
        result.models.sort_by_key(|c| c.order);
        for (rank, c) in result.models.iter().enumerate() {
            result.trials[c.trial]["rank"] = json!(rank);
        }
        Ok(Some(result))
    }

    fn new(t: &Training<'_>, arguments: Vec<Vec<Value>>, digest: String) -> Result<Self, String> {
        Self::new_with_output(t, arguments, digest, None)
    }
    fn new_with_output(
        t: &Training<'_>,
        arguments: Vec<Vec<Value>>,
        digest: String,
        output: Option<OutputLayout>,
    ) -> Result<Self, String> {
        let mut lengths =
            (t.output_length != OutputLength::Aligned).then(|| Vec::with_capacity(arguments.len()));
        let (labels, steps) = observe_outputs(
            t.program,
            t.teacher,
            &arguments,
            output,
            lengths.as_mut().map(|v| (t.output_length, v)),
        )?;
        if t.stop_predicate.is_none()
            && matches!(
                t.output_length,
                OutputLength::Stop
                    | OutputLength::Predicate
                    | OutputLength::Function
                    | OutputLength::Generalize
            )
        {
            let width = output.expect("sequence result").width;
            let sizes = lengths.as_ref().expect("observed lengths");
            if sizes.iter().zip(&arguments).all(|(size, args)| {
                let limit = match args.last() {
                    Some(Value::Int(n, IntTy::Usize)) => *n,
                    _ => makoto_learn::sequence::stop::DEFAULT_LIMIT as i128,
                };
                (size / width) as i128 == limit
            }) {
                return Err(
                    "learning a stop test needs an example that ends before its safety limit"
                        .into(),
                );
            }
        }
        // Preserve the existing byte-length family for short observations.
        // A single longer label requires a machine-sized count for the fit.
        let mut mode = t.output_length;
        if mode == OutputLength::Sequence
            && lengths.as_ref().is_some_and(|sizes| {
                sizes.iter().any(|&n| {
                    n > makoto_learn::sequence::MAX_ROWS * output.expect("sequence result").width
                })
            })
        {
            mode = OutputLength::Stream;
        }
        Ok(Self {
            arguments,
            labels,
            lengths,
            output_length: mode,
            output,
            steps,
            digest,
            config: t.config,
            models: vec![],
            trials: vec![],
            sampling: if matches!(t.sampling, Sampling::Generated(_)) {
                "generated"
            } else {
                "provided"
            },
        })
    }

    fn horizons(&self) -> Option<Vec<usize>> {
        self.arguments
            .iter()
            .map(|a| match a.last()? {
                Value::Int(n, IntTy::Usize) => usize::try_from(*n).ok(),
                _ => None,
            })
            .collect()
    }

    fn row_labels(&self, width: usize) -> Vec<Vec<Vec<u8>>> {
        let mut rows = self.labels.chunks_exact(width);
        self.lengths
            .as_ref()
            .expect("learned output")
            .iter()
            .map(|n| {
                rows.by_ref()
                    .take(n / width)
                    .map(|r| r.iter().map(|&x| x as u8).collect())
                    .collect()
            })
            .collect()
    }

    fn propose(
        &mut self,
        params: Json,
        capacity: usize,
        predictions: Vec<i64>,
        code: String,
        helper: Option<String>,
        alternative: Option<(&'static str, String)>,
    ) -> Result<(), String> {
        if predictions.len() != self.labels.len() {
            return Err("wrong number of predictions".into());
        }
        let mut score = Score::default();
        for (&a, &b) in self.labels.iter().zip(&predictions) {
            let e = a.abs_diff(b);
            score.exact += usize::from(e == 0);
            score.total_error += e;
            score.max_error = score.max_error.max(e);
        }
        let exact_values = score.exact;
        if let Some(output) = self.output {
            let mut start = 0;
            score.exact = 0;
            for (i, args) in self.arguments.iter().enumerate() {
                let end = start
                    + self
                        .lengths
                        .as_ref()
                        .map_or_else(|| output.values(args), |sizes| sizes[i]);
                score.exact += usize::from(self.labels[start..end] == predictions[start..end]);
                start = end;
            }
        }
        let trial = self.trials.len();
        // A vector fold can hide a wrong internal prediction behind a
        // saturated parent. Apply the scalar fold's budget at every node.
        let worst = score
            .max_error
            .max(params["subtree_max_error"].as_u64().unwrap_or(0));
        let accepted = worst <= self.config.max_error.into();
        let size = code.len() + helper.as_ref().map_or(0, String::len);
        self.trials.push(
            json!({"family":params["family"],"capacity":capacity,"rank":null,
            "score":stats(score),"size":size,"rejection":(!accepted).then_some("error budget")}),
        );
        if params["subtree_max_error"].is_number() {
            self.trials[trial]["subtree_max_error"] = params["subtree_max_error"].clone();
        }
        if self.output.is_some() {
            self.trials[trial]["score"]["exact_coordinates"] = json!(exact_values);
            self.trials[trial]["score"]["coordinates"] = json!(predictions.len());
        }
        if params["hidden_width"].is_number() {
            self.trials[trial]["hidden_width"] = params["hidden_width"].clone();
        }
        if params["family"] == "gnn" {
            self.trials[trial]["hops"] = params["hops"].clone();
        }
        if accepted {
            let format_body = |code: String| -> Result<String, String> {
                let source = makoto_syntax::format_file(
                    FileId(0),
                    &format!("fn candidate() {{\n{code}\n}}"),
                )
                .map_err(|_| "could not format structured model")?;
                Ok(
                    source[source.find('{').ok_or("missing structured function body")?..]
                        .trim_end()
                        .to_owned(),
                )
            };
            let body = format_body(code)?;
            let alternative = alternative
                .map(|(name, code)| format_body(code).map(|s| (name, s)))
                .transpose()?;
            let helper = helper
                .map(|text| {
                    makoto_syntax::format_file(FileId(0), &text)
                        .map(|s| s.trim_end().to_owned())
                        .map_err(|_| "could not format fold helper")
                })
                .transpose()?;
            let order = match self.config.objective {
                Objective::Accuracy => [worst, score.total_error, size as u64],
                Objective::Size => [size as u64, worst, score.total_error],
                Objective::Latency => [capacity as u64, size as u64, score.total_error],
            };
            self.models.push(Proposal {
                trial,
                body,
                alternative,
                helper,
                params,
                expected: predictions,
                max_error: worst,
                order,
            });
        }
        Ok(())
    }
    pub(super) fn choices(&self, native: bool) -> Vec<Vec<usize>> {
        let ranks = if native {
            native_ranks(self.models.iter().map(|m| {
                (
                    m.params["hidden_width"].as_u64(),
                    m.max_error,
                    m.alternative.is_some(),
                )
            }))
        } else {
            (0..self.models.len().min(super::MAX_ATTEMPTS)).collect()
        };
        ranks.into_iter().map(|r| vec![r]).collect()
    }
    pub(super) fn optimization(&self, rank: usize) -> Option<&'static str> {
        self.models[rank]
            .alternative
            .as_ref()
            .map(|(name, _)| *name)
    }
    pub(super) fn body(&self, rank: usize, optimized: bool) -> String {
        let m = &self.models[rank];
        if optimized {
            m.alternative
                .as_ref()
                .map_or(&m.body, |(_, code)| code)
                .clone()
        } else {
            m.body.clone()
        }
    }
    pub(super) fn helper(&self, rank: usize) -> Option<&str> {
        self.models[rank].helper.as_deref()
    }
    pub(super) fn model(&self, rank: usize) -> Json {
        let m = &self.models[rank];
        let mut meta = m.params.clone();
        meta["trials"] = json!(self.trials);
        meta["selected_trial"] = json!(m.trial);
        meta["observations"] = json!(self.arguments.len());
        meta["max_error"] = json!(self.config.max_error);
        meta
    }
    pub(super) fn benchmark_inputs(&self) -> Vec<Vec<Value>> {
        let mut limit = if matches!(
            self.output_length,
            OutputLength::Sequence
                | OutputLength::Stream
                | OutputLength::Stop
                | OutputLength::Predicate
                | OutputLength::Function
                | OutputLength::Generalize
        ) {
            // Lengths are checked below against the actual outputs. Basing
            // the batch on 4096 input vertices can omit most training cases.
            64
        } else {
            self.output.map_or(64, |o| o.batch_limit())
        };
        if let Some(lengths) = &self.lengths {
            // Expansion can exceed the one-row-per-node fixture estimate.
            // Retain at least one case even for a single very wide result.
            let largest = lengths.iter().copied().max().unwrap_or(0).max(1);
            limit = limit.min((65536 / largest).max(1));
        }
        benchmark_indices(self.arguments.len(), limit)
            .map(|i| self.arguments[i].clone())
            .collect()
    }
    pub(super) fn validate(&self, p: &Program, id: FnId, rank: usize) -> Result<Json, String> {
        let m = &self.models[rank];
        let mut lengths = self.lengths.as_ref().map(|_| Vec::new());
        let (actual, steps) = observe_outputs(
            p,
            id,
            &self.arguments,
            self.output,
            lengths.as_mut().map(|v| (self.output_length, v)),
        )?;
        if lengths != self.lengths {
            return Err("generated output lengths disagree with the teacher".into());
        }
        if actual != m.expected {
            return Err("emitted code disagrees with structured predictions".into());
        }
        let mut report = self.trials[m.trial]["score"].clone();
        if let Some(counts) = lengths {
            let width = self.output.expect("learned output").width;
            report["exact_lengths"] = json!(counts.len());
            report["output_rows"] = json!(counts.iter().sum::<usize>() / width);
            report["empty_outputs"] = json!(counts.iter().filter(|&&n| n == 0).count());
        }
        report["inputs"] = json!(self.arguments.len());
        report["teacher_steps"] = json!(self.steps);
        report["candidate_steps"] = json!(steps);
        report["sampling"] = json!(self.sampling);
        report["exhaustive"] = json!(false);
        report["inputs_digest"] = json!(self.digest);
        Ok(report)
    }
}
