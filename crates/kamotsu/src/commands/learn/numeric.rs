use super::data::{evaluate, Measurements, Observations};
use super::dynamic::{self, Emitter, Encoding};
use super::options::{Sampling, Task};
use super::shape::Shape;
use makoto_base::{digest, DigestKind, FileId};
use makoto_core::{FnId, IntTy, ParamMode, Program, Ty};
use makoto_learn::{Architecture, Config, Linear, Model, Objective, Sample, Score, Search, Tree};
use serde_json::{json, Value as Json};
use std::collections::BTreeSet;

struct Features {
    kind: &'static str,
    input_digest: String,
    names: Vec<String>,
    emit: Emitter,
}

pub(super) struct Numeric {
    shape: Shape,
    encoding: Option<Features>,
    data: Observations,
    probes: Option<Json>,
    labels: Vec<Vec<i64>>,
    steps: u64,
    searches: Vec<Search>,
    config: Config,
    channel: bool,
    exact_contract: bool,
}

impl Numeric {
    pub fn train(p: &Program, teacher: FnId, target: FnId, task: &Task) -> Result<Self, String> {
        let Task::Approx {
            max_error,
            architecture,
            objective,
            sampling,
            probes,
            band_prior,
            ..
        } = task
        else {
            unreachable!()
        };
        let (shape, mut data, encoding) =
            if let Some((kind, encoding)) = dynamic::load(p, teacher, sampling)? {
                let Encoding {
                    input_digest,
                    arguments,
                    rows,
                    bounds,
                    names,
                    emitter,
                } = encoding;
                let shape = Shape::with_inputs(p, teacher, target, Some(bounds))?;
                let data = Observations {
                    rows,
                    mode: if matches!(sampling, Sampling::Generated(_)) {
                        "generated"
                    } else {
                        "provided"
                    },
                    arguments: Some(arguments),
                    exhaustive: false,
                };
                (
                    shape,
                    data,
                    Some(Features {
                        kind,
                        input_digest,
                        names,
                        emit: emitter,
                    }),
                )
            } else {
                let shape = Shape::with_inputs(p, teacher, target, None)?;
                let data = Observations::new(&shape.inputs(), sampling)?;
                (shape, data, None)
            };
        let f = p.func(teacher);
        let channel = f.params.len() == 1
            && f.params[0].mode == ParamMode::Value
            && f.locals[f.params[0].local.index()].ty == Ty::Int(IntTy::U16)
            && f.ret == Ty::Int(IntTy::U8);
        // Preserve the original exhaustive channel command unless a search
        // or a different objective/distribution was explicitly requested.
        let default = if probes.is_none()
            && channel
            && *objective == Objective::Latency
            && *sampling == Sampling::Exhaustive
        {
            Architecture::Scale
        } else {
            Architecture::Auto
        };
        let config = Config {
            max_error: *max_error,
            architecture: architecture.unwrap_or(default),
            objective: *objective,
        };
        if config.architecture == Architecture::Scale && !channel {
            return Err("scale expects fn(u16) -> u8".into());
        }
        let inputs = shape.inputs();
        if config.architecture == Architecture::Radial {
            if shape.outputs().len() != 1 {
                return Err("radial requires a single output".into());
            }
            makoto_learn::radial::domain(&inputs)?;
        }
        if config.architecture == Architecture::Conic {
            if shape.outputs().len() != 1 {
                return Err("conic requires a single output".into());
            }
            makoto_learn::conic::domain(&inputs)?;
        }
        let Measurements {
            labels,
            steps,
            probes,
        } = data.acquire(
            p,
            teacher,
            &shape,
            *probes,
            config.architecture,
            *band_prior,
        )?;
        let mut searches = Vec::new();
        for (i, output) in shape.outputs().into_iter().enumerate() {
            let rows: Vec<_> = data
                .rows
                .iter()
                .zip(&labels)
                .map(|(x, y)| Sample {
                    x: x.clone(),
                    y: y[i],
                })
                .collect();
            let mut settings = config;
            if output.min == 0 && output.max == 1 {
                settings.max_error = 0;
            }
            let result = makoto_learn::search(&rows, &inputs, output, settings)?;
            if result.ranked.is_empty() {
                let best = result
                    .trials
                    .iter()
                    .filter_map(|t| t.score.map(|s| s.max_error))
                    .min()
                    .map(|e| format!(" (best measured error {e})"))
                    .unwrap_or_default();
                return Err(format!(
                    "no {} model for output {i} fits --max-error {} on {} inputs{best}",
                    settings.architecture.name(),
                    settings.max_error,
                    rows.len()
                ));
            }
            searches.push(result);
        }
        Ok(Self {
            shape,
            encoding,
            data,
            probes,
            labels,
            steps,
            searches,
            config,
            channel,
            exact_contract: unique_result(p, teacher, target),
        })
    }

    // Explore alternative combinations in increasing sum of rank, bounding
    // replay work even for several independent outputs.
    pub fn choices(&self) -> Vec<Vec<usize>> {
        let mut pending = BTreeSet::from([(0usize, vec![0; self.searches.len()])]);
        let mut out = vec![];
        while let Some((rank, indices)) = pending.pop_first() {
            for (i, s) in self.searches.iter().enumerate() {
                if indices[i] + 1 < s.ranked.len() {
                    let mut next = indices.clone();
                    next[i] += 1;
                    pending.insert((rank + 1, next));
                }
            }
            out.push(indices);
            if out.len() == super::MAX_ATTEMPTS {
                break;
            }
        }
        out
    }

    // Offer optimized code alongside the regular lowering. Both must
    // independently pass proof replay and the complete observation check.
    pub fn optimization(&self, choice: &[usize]) -> Option<&'static str> {
        let features = self.encoding.as_ref()?;
        let [rank] = choice else { return None };
        let model = &self.searches[0].ranked[*rank].model;
        match features.kind {
            "recursive" if self.exact_contract => Some("direct-fields"),
            "sequence" if self.exact_contract => {
                let mut used = vec![false; features.names.len()];
                mark_columns(model, &mut used);
                (!used[0] && !used[3..].contains(&true)).then_some("endpoints")
            }
            "graph" => {
                let Model::Affine { linear, .. } = model else {
                    return None;
                };
                let mut weights = linear.weights[3..].iter().copied().filter(|&w| w != 0);
                let a = weights.next()?;
                (weights.next() == Some(a)
                    && weights.next().is_none()
                    && self.shape.inputs()[2].min == 0)
                    .then_some("fused-reductions")
            }
            _ => None,
        }
    }

    pub fn body(
        &self,
        params: &[makoto_syntax::ast::Param],
        choice: &[usize],
        optimized: bool,
    ) -> Result<String, String> {
        let names: Vec<_> = params.iter().map(|p| p.name.name.as_str()).collect();
        if self.channel {
            let s = &self.searches[0];
            let c = &s.ranked[choice[0]];
            if s.trials[c.trial].architecture == Architecture::Scale {
                if let Model::Affine { divisor, .. } = &c.model {
                    return Ok(makoto_learn::preview_body(names[0], *divisor as u16));
                }
            }
        }

        let mut prefix = String::from("learn");
        while names.iter().any(|s| s.starts_with(&prefix)) {
            prefix.push('_');
        }
        let mut inputs = self.shape.inputs();
        let (mut statements, expressions) = if let Some(Features {
            names: features,
            emit,
            kind,
            ..
        }) = &self.encoding
        {
            let mut used = vec![false; features.len()];
            for (s, &rank) in self.searches.iter().zip(choice) {
                mark_columns(&s.ranked[rank].model, &mut used);
            }
            if optimized && *kind == "graph" {
                let mut first = None;
                let mut combined = 0;
                for i in 3..inputs.len() {
                    if used[i] {
                        first.get_or_insert(i);
                        combined += inputs[i].max;
                        inputs[i].max = 0;
                    }
                }
                inputs[first.expect("two fused reductions")].max = combined;
            }
            emit(&names, &prefix, &used, optimized)
        } else {
            (String::new(), self.shape.expressions(&names))
        };
        let mut leaves = Vec::new();
        for (i, output) in self.shape.outputs().into_iter().enumerate() {
            let model = &self.searches[i].ranked[choice[i]].model;
            let code = model
                .emit(&expressions, &inputs, output, &format!("{prefix}{i}"))
                .ok_or("cannot safely emit this model")?;
            statements += &code.statements;
            leaves.push(code.value);
        }
        // Canonicalize the generated block alone. Keep all original user text
        // outside the target body, including comments and whitespace.
        let text = format!(
            "fn candidate() {{\n{statements}{}\n}}",
            self.shape.result(&leaves)
        );
        let source = makoto_syntax::format_file(FileId(0), &text)
            .map_err(|_| "could not format the model")?;
        Ok(source[source.find('{').ok_or("missing function body")?..]
            .trim_end()
            .to_string())
    }

    pub fn benchmark_inputs(&self) -> Vec<Vec<makoto_interp::Value>> {
        let max = if self.encoding.is_some() { 64 } else { 256 };
        super::data::benchmark_indices(self.labels.len(), max)
            .map(|i| self.data.arguments(&self.shape, i))
            .collect()
    }

    pub fn validate(&self, p: &Program, target: FnId, choice: &[usize]) -> Result<Json, String> {
        let (actual, steps) = evaluate(p, target, &self.shape, &self.data)?;
        let outputs = self.shape.outputs();
        let (mut exact, mut worst, mut total) = (0usize, 0u64, 0u64);
        for (i, (x, y)) in self.data.rows.iter().zip(&self.labels).enumerate() {
            for (j, (&expected, &value)) in y.iter().zip(&actual[i]).enumerate() {
                let error = expected.abs_diff(value);
                let model = &self.searches[j].ranked[choice[j]].model;
                if model.predict(x, outputs[j]) != Some(value) {
                    return Err(format!(
                        "emitted code disagrees with model on row {i}, output {j}"
                    ));
                }
                if error > self.config.max_error.into() || (outputs[j].max == 1 && error != 0) {
                    return Err(format!(
                        "error {error} on row {i}, output {j} exceeds budget"
                    ));
                }
                total += error;
                worst = worst.max(error);
            }
            exact += usize::from(*y == actual[i]);
        }
        let rows = serde_json::to_vec(&self.data.rows).expect("integer matrix");
        let mut result = json!({
            "inputs":actual.len(), "exact":exact, "max_error":worst, "total_error":total,
            "sampling":self.data.mode, "exhaustive":self.data.exhaustive,
            "rows_digest":digest(DigestKind::Source,&rows),
            "teacher_steps":self.steps, "candidate_steps":steps
        });
        if let Some(features) = &self.encoding {
            result["inputs_digest"] = json!(features.input_digest);
        }
        if let Some(probes) = &self.probes {
            result["probes"] = probes.clone();
        }
        Ok(result)
    }

    pub fn model(&self, choice: &[usize]) -> Json {
        let mut heads = Vec::new();
        for (s, &rank) in self.searches.iter().zip(choice) {
            let c = &s.ranked[rank];
            let t = &s.trials[c.trial];
            let mut head = parameters(&c.model);
            head["family"] = json!(if t.architecture == Architecture::Scale {
                "unsigned-scale"
            } else {
                t.architecture.name()
            });
            head["selected_trial"] = json!(c.trial);
            head["training_rows"] = json!(s.training_rows);
            head["validation_rows"] = json!(s.validation_rows);
            head["refit_rows"] = json!(s.refit_rows);
            let trials = s.trials.iter().enumerate().map(|(index, trial)| {
                json!({
                    "family": trial.architecture.name(), "capacity": trial.capacity,
                    "rank": s.ranked.iter().position(|c| c.trial == index),
                    "validation_before_refit": trial.validation.map(stats),
                    "score": trial.score.map(stats),
                    "cost": trial.cost, "size": trial.size, "rejection": trial.rejection
                })
            });
            head["trials"] = Json::Array(trials.collect());
            heads.push(head);
        }
        let mut result = if heads.len() == 1 {
            heads.remove(0)
        } else {
            json!({"family":"product","outputs":heads})
        };
        if let Some(Features { names, kind, .. }) = &self.encoding {
            let mut used = vec![false; names.len()];
            for (s, &rank) in self.searches.iter().zip(choice) {
                mark_columns(&s.ranked[rank].model, &mut used);
            }
            result["encoder"] = json!(kind);
            result["features"] = json!(names);
            result["active_features"] = json!(names
                .iter()
                .zip(used)
                .filter_map(|(n, b)| b.then_some(n))
                .collect::<Vec<_>>());
        }
        result["architecture"] = json!(self.config.architecture.name());
        result["max_error"] = json!(self.config.max_error);
        result["observations"] = json!(self.labels.len());
        result
    }
}

pub(super) fn stats(score: Score) -> Json {
    json!({"exact":score.exact,"max_error":score.max_error,"total_error":score.total_error})
}

pub(super) fn parameters(m: &Model) -> Json {
    fn coefficients(l: &Linear) -> Json {
        json!({"weights":l.weights,"bias":l.bias})
    }
    fn branch(t: &Tree) -> Json {
        match t {
            Tree::Leaf(y) => json!(y),
            Tree::Split {
                feature,
                threshold,
                left,
                right,
            } => {
                json!({"feature":feature,"threshold":threshold,"left":branch(left),"right":branch(right)})
            }
        }
    }
    match m {
        Model::Constant(value) => json!({"value":value}),
        Model::Affine { linear, divisor } => {
            json!({"linear":coefficients(linear),"divisor":divisor})
        }
        Model::Relu {
            linear,
            hidden,
            divisor,
        } => json!({
            "linear":coefficients(linear), "divisor":divisor,
            "hidden":hidden.iter().map(|(unit,weight)|json!({"unit":coefficients(unit),"weight":weight})).collect::<Vec<_>>(),
        }),
        Model::Deep {
            layers,
            readout,
            divisor,
        } => json!({
            "layers":layers.iter().map(|l|l.iter().map(coefficients).collect::<Vec<_>>()).collect::<Vec<_>>(),
            "readout":coefficients(readout), "divisor":divisor
        }),
        Model::Tree(tree) => json!({"tree":branch(tree)}),
        Model::Radial(cut) => json!({
            "center":cut.center,"degree":cut.degree,"thresholds":cut.thresholds,"values":cut.values
        }),
        Model::Conic(cut) => json!({
            "center":cut.center,"weights":cut.weights,"threshold":cut.threshold,
            "below":cut.below,"above":cut.above
        }),
        Model::Geometry { coordinates, tree } => {
            let axes: Vec<_> = coordinates
                .iter()
                .map(|axis| {
                    json!({
                        "first": coefficients(&axis.first),
                        "second": axis.second.as_ref().map(coefficients),
                    })
                })
                .collect();
            json!({"coordinates":axes,"tree":branch(tree)})
        }
    }
}

// Avoid scanning a sequence for reductions that no selected output uses.
// Deep layer weights also include earlier activations after the input prefix.
pub(super) fn mark_columns(model: &Model, used: &mut [bool]) {
    fn visit(t: &Tree, used: &mut [bool]) {
        if let Tree::Split {
            feature,
            left,
            right,
            ..
        } = t
        {
            used[*feature] = true;
            visit(left, used);
            visit(right, used);
        }
    }
    let mut mark = |l: &Linear| {
        for (field, &w) in used.iter_mut().zip(&l.weights) {
            *field |= w != 0;
        }
    };
    match model {
        Model::Constant(_) => {}
        Model::Tree(tree) => visit(tree, used),
        Model::Radial(_) => used.fill(true),
        Model::Conic(cut) => {
            let [a, b, c] = cut.weights;
            used[0] |= a != 0 || b != 0;
            used[1] |= b != 0 || c != 0;
        }
        Model::Geometry { coordinates, .. } => {
            for axis in coordinates {
                mark(&axis.first);
                if let Some(second) = &axis.second {
                    mark(second);
                }
            }
        }
        Model::Affine { linear, .. } => mark(linear),
        Model::Relu { linear, hidden, .. } => {
            mark(linear);
            for (h, _) in hidden {
                mark(h);
            }
        }
        Model::Deep {
            layers, readout, ..
        } => {
            mark(readout);
            for unit in layers.iter().flatten() {
                mark(unit);
            }
        }
    }
}

// Guard elimination is only a proposal for equal contracts with a unique
// result. A clause involving result on both sides cannot establish uniqueness.
// The ordinary verifier must still discharge the unguarded implementation.
fn unique_result(p: &Program, teacher: FnId, target: FnId) -> bool {
    use makoto_core::{Spec, SpecBinOp as Op, SpecKind as K};
    fn base(s: &Spec) -> &Spec {
        match &s.kind {
            K::Lift(x) | K::Coerce(x) => base(x),
            _ => s,
        }
    }
    fn defines(s: &Spec) -> bool {
        let K::Binary(Op::Eq, a, b) = &s.kind else {
            return false;
        };
        if !matches!(base(a).kind, K::Result) {
            return false;
        }
        let mut independent = true;
        makoto_validate::build::visit_spec(b, &mut |s| independent &= !matches!(s.kind, K::Result));
        independent
    }
    let a = p.func(teacher);
    let b = p.func(target);
    if !matches!(a.ret, Ty::Int(_))
        || crate::certify::intrinsic_contract(a) != crate::certify::intrinsic_contract(b)
    {
        return false;
    }
    let mut empty = None;
    let mut nonempty = None;
    for c in &a.ensures {
        if defines(&c.prop) {
            return true;
        }
        let K::Binary(Op::Implies, guard, conclusion) = &c.prop.kind else {
            continue;
        };
        if !defines(conclusion) {
            continue;
        }
        let K::Binary(op, len, z) = &guard.kind else {
            continue;
        };
        if !matches!(&base(z).kind,K::Int(n) if n=="0") {
            continue;
        }
        let K::SeqLen(xs) = &base(len).kind else {
            continue;
        };
        let K::View(seq) = &xs.kind else { continue };
        let K::Local(id) = seq.kind else { continue };
        let local = Some(id);
        match op {
            Op::Eq => empty = local,
            Op::Gt => nonempty = local,
            _ => {}
        }
    }
    empty.is_some() && empty == nonempty
}
