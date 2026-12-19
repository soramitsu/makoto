//! Score complete graph and tree predictions before native selection.
mod features;
mod fold;
mod graph;
mod hidden;
use super::{
    data::benchmark_indices,
    fit::clean_run,
    numeric::stats,
    options::{HiddenWidth, Sampling, Structure, Task},
    shape::Shape,
};
use makoto_base::FileId;
use makoto_core::{FnId, IntTy, LocalOrigin, Program, Ty};
use makoto_interp::{Interpreter, Outcome, Value};
use makoto_learn::{Architecture, Bounds, Config, Objective, Score};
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

fn observe(p: &Program, id: FnId, args: &[Vec<Value>]) -> Result<(Vec<i64>, u64), String> {
    let interp = Interpreter::new(p)
        .map_err(|e| e.to_string())?
        .with_contract_checking(false);
    let mut values = Vec::with_capacity(args.len());
    let mut steps = 0;
    for chunk in args.chunks(64) {
        let batch: Vec<_> = chunk.iter().cloned().map(|row| (row, vec![])).collect();
        for run in interp
            .run_function_batch(id, &batch)
            .map_err(|e| e.to_string())?
        {
            if clean_run(&run) {
                if let Outcome::Returned(Value::Int(value, _)) = run.outcome {
                    steps += run.steps;
                    values.push(i64::try_from(value).map_err(|_| "integer output exceeds i64")?);
                    continue;
                }
            }
            return Err(format!(
                "{} failed on observation {}",
                p.func(id).name,
                values.len()
            ));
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
            hops,
            hidden,
            max_error,
            architecture,
            objective,
            sampling,
        } = task
        else {
            unreachable!()
        };
        if !matches!(architecture, None | Some(Architecture::Auto)) {
            return Ok(None);
        }
        let channels = features::channels(p, teacher);
        let graph = graph::accepts(p, teacher) || channels.is_some();
        let fold = fold::accepts(p, teacher);
        if (*structure == Structure::Gnn || hops.is_some() || *hidden != HiddenWidth::Adaptive)
            && !graph
        {
            return Err("gnn, --hops and --hidden-width require 1..=8 node byte slices, two u32 endpoint slices, 0..=8 edge byte slices, a u32 root and a u8 result".into());
        }
        if *structure == Structure::Fold && !fold {
            return Err(
                "fold requires one shared recursive record and an 8/16/32-bit integer result"
                    .into(),
            );
        }
        let use_fold =
            *structure == Structure::Fold || (fold && fold::recursive_teacher(p, teacher));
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
        let shape = Shape::with_inputs(p, teacher, target, Some(vec![]))?;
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
            hidden: *hidden,
            output: shape.outputs()[0],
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
                .filter_map(|t| t["score"]["max_error"].as_u64())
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
        let (labels, steps) = observe(t.program, t.teacher, &arguments)?;
        Ok(Self {
            arguments,
            labels,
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
        let trial = self.trials.len();
        let accepted = score.max_error <= self.config.max_error.into();
        let size = code.len() + helper.as_ref().map_or(0, String::len);
        self.trials.push(
            json!({"family":params["family"],"capacity":capacity,"rank":null,
            "score":stats(score),"size":size,"rejection":(!accepted).then_some("error budget")}),
        );
        if params["family"] == "gnn" {
            self.trials[trial]["hidden_width"] = params["hidden_width"].clone();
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
                Objective::Accuracy => [score.max_error, score.total_error, size as u64],
                Objective::Size => [size as u64, score.max_error, score.total_error],
                Objective::Latency => [capacity as u64, size as u64, score.total_error],
            };
            self.models.push(Proposal {
                trial,
                body,
                alternative,
                helper,
                params,
                expected: predictions,
                max_error: score.max_error,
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
        meta["observations"] = json!(self.labels.len());
        meta["max_error"] = json!(self.config.max_error);
        meta
    }
    pub(super) fn benchmark_inputs(&self) -> Vec<Vec<Value>> {
        benchmark_indices(self.arguments.len(), 64)
            .map(|i| self.arguments[i].clone())
            .collect()
    }
    pub(super) fn validate(&self, p: &Program, id: FnId, rank: usize) -> Result<Json, String> {
        let m = &self.models[rank];
        let (actual, steps) = observe(p, id, &self.arguments)?;
        if actual != m.expected {
            return Err("emitted code disagrees with structured predictions".into());
        }
        let mut report = self.trials[m.trial]["score"].clone();
        report["inputs"] = json!(actual.len());
        report["teacher_steps"] = json!(self.steps);
        report["candidate_steps"] = json!(steps);
        report["sampling"] = json!(self.sampling);
        report["exhaustive"] = json!(false);
        report["inputs_digest"] = json!(self.digest);
        Ok(report)
    }
}
