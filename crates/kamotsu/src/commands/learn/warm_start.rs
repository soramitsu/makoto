//! Learn the initial value of a checked threshold search. The predictor
//! proposes a value. The original loop guard determines success, and proof
//! replay checks the entire new function against the teacher's contract.
mod rewrite;

use super::data::{self, Measurements, Observations};
use super::exact::Wide;
use super::numeric::Numeric;
use super::options::Task;
use super::shape::Shape;
use super::{fit, graph, Options};
use makoto_core::{FnId, Program, QName, Ty};
use makoto_interp::Value;
use makoto_learn::Architecture;
use rewrite::{Loop, Strategy};
use serde_json::{json, Value as Json};

pub(super) struct WarmStart {
    search: Loop,
    strategies: Vec<Strategy>,
    helper: QName,
    seed: Seed,
    selection: Vec<usize>,
}

enum Seed {
    Small(Box<Small>),
    Wide(Box<Wide>),
}

struct Small {
    model: Numeric,
    data: Observations,
    baseline: Measurements,
}

// Sampling produces sorted rows, and an adaptive acquisition can instead
// put all the extreme cases first. Shuffle before reserving one fifth for
// selection. Keep the same cases for Core counts and paired native timing.
pub(super) fn selection_rows(count: usize) -> Result<Vec<usize>, String> {
    if count < 2 {
        return Err("--warm-start needs at least two distinct observations".into());
    }
    let mut state = 43;
    let mut indices: Vec<_> = (0..count).collect();
    let n = count.div_ceil(5).min(256);
    for i in 0..n {
        let j = i + (data::splitmix(&mut state) % (count - i) as u64) as usize;
        indices.swap(i, j);
    }
    indices.truncate(n);
    indices.sort_unstable();
    Ok(indices)
}

impl WarmStart {
    pub(super) fn train(
        p: &Program,
        teacher: FnId,
        root: &graph::Node,
        options: &Options,
    ) -> Result<Self, String> {
        let item = &p.func(teacher).name;
        let path = format!("src/{}.mkt", item.module);
        let source = std::str::from_utf8(
            root.snapshot
                .get(&path)
                .ok_or_else(|| format!("missing {path}"))?,
        )
        .map_err(|e| e.to_string())?;
        let search = Loop::parse(source, &item.name)?;
        let strategies = search.strategies();
        let mut helper = QName::new(&item.module, format!("{}_seed", options.target.name));
        while source.contains(&helper.name) || p.fns.iter().any(|f| f.name == helper) {
            helper.name.push('_');
        }

        let (seed, selection) = if Wide::applies(p, teacher)? {
            Shape::check_signature(p, teacher, teacher)?;
            let (wide, selection) = Wide::train(
                p,
                teacher,
                source,
                &helper.name,
                root.manifest.language.is_02(),
                options,
            )?;
            (Seed::Wide(Box::new(wide)), selection)
        } else {
            let (small, selection) = Small::train(p, teacher, options)?;
            (Seed::Small(Box::new(small)), selection)
        };
        Ok(Self {
            search,
            strategies,
            helper,
            seed,
            selection,
        })
    }

    // Each entry is [seed rank, rewrite strategy]. Try all strategies for
    // a rank together so a rejected loop entry can still use guarded replay.
    pub(super) fn choices(&self) -> Vec<Vec<usize>> {
        let ranks = match &self.seed {
            Seed::Small(s) => s.model.seed_ranks(),
            Seed::Wide(w) => (0..w.len()).collect(),
        };
        ranks
            .into_iter()
            .flat_map(|rank| (0..self.strategies.len()).map(move |s| vec![rank, s]))
            .collect()
    }

    pub(super) fn body(&self, choice: &[usize]) -> String {
        self.search
            .body(&self.helper.name, self.strategies[choice[1]])
    }

    pub(super) fn strategy(&self, choice: &[usize]) -> &'static str {
        self.strategies[choice[1]].name()
    }

    pub(super) fn helper(&self, choice: &[usize]) -> Result<String, String> {
        let signature = self.search.signature(&self.helper.name);
        let body = match &self.seed {
            Seed::Small(s) => s.model.body(&self.search.params, &choice[..1], false)?,
            Seed::Wide(w) => w.body(choice[0]),
        };
        Ok(format!("{signature} {body}"))
    }

    pub(super) fn model(&self, choice: &[usize]) -> Json {
        let seed = match &self.seed {
            Seed::Small(s) => s.model.model(&choice[..1]),
            Seed::Wide(w) => w.model(choice[0]),
        };
        json!({
            "family": "warm-start", "predictor": self.helper.to_string(),
            "candidate": self.search.candidate, "target": self.search.target,
            "guard": self.search.guard, "strategy": self.strategy(choice),
            "seed": seed
        })
    }

    pub(super) fn benchmark_inputs(&self) -> Vec<Vec<Value>> {
        self.selection
            .iter()
            .map(|&i| match &self.seed {
                Seed::Small(s) => s.data.arguments(s.model.shape(), i),
                Seed::Wide(w) => w.arguments(i),
            })
            .collect()
    }

    pub(super) fn benchmark_results(&self, p: &Program, teacher: FnId) -> Vec<Value> {
        self.selection
            .iter()
            .map(|&i| match &self.seed {
                Seed::Small(s) => {
                    let Ty::Int(ty) = p.func(teacher).ret else {
                        unreachable!("checked scalar result")
                    };
                    Value::int(s.baseline.labels[i][0].into(), ty)
                }
                Seed::Wide(w) => w.result(i),
            })
            .collect()
    }

    pub(super) fn validate(
        &self,
        p: &Program,
        target: FnId,
        choice: &[usize],
    ) -> Result<Json, String> {
        // The numeric error budget applies to the private seed alone.
        // Successful searches can legally return different candidates.
        let predictor = fit::measurable(p, &self.helper)?;
        let (mut report, selected) = match &self.seed {
            Seed::Small(s) => {
                let seed = s.model.validate(p, predictor, &choice[..1])?;
                let actual = data::evaluate(p, target, s.model.shape(), &s.data)?;
                let rows = self
                    .selection
                    .iter()
                    .map(|&i| Selection {
                        input: json!(s.data.rows[i]),
                        teacher: json!(s.baseline.labels[i][0]),
                        result: json!(actual.labels[i][0]),
                        before: s.baseline.steps[i],
                        after: actual.steps[i],
                    })
                    .collect();
                (
                    json!({"inputs": s.data.rows.len(), "sampling": s.data.mode,
                    "probes": s.baseline.probes, "seed": seed}),
                    rows,
                )
            }
            Seed::Wide(w) => w.validate(p, predictor, target, choice[0], &self.selection)?,
        };
        let mut teacher_steps = 0;
        let mut candidate_steps = 0;
        let mut faster = 0;
        let mut slower = 0;
        let mut rows = Vec::new();
        for Selection {
            input,
            teacher,
            result,
            before,
            after,
        } in selected
        {
            teacher_steps += before;
            candidate_steps += after;
            faster += usize::from(after < before);
            slower += usize::from(after > before);
            rows.push(json!({
                "input": input, "teacher": teacher,
                "result": result, "teacher_steps": before, "candidate_steps": after
            }));
        }
        report["selection_rows"] = json!(rows);
        report["faster"] = json!(faster);
        report["slower"] = json!(slower);
        report["teacher_steps"] = json!(teacher_steps);
        report["candidate_steps"] = json!(candidate_steps);
        Ok(report)
    }
}

pub(super) struct Selection {
    pub input: Json,
    pub teacher: Json,
    pub result: Json,
    pub before: u64,
    pub after: u64,
}

impl Small {
    fn train(p: &Program, teacher: FnId, options: &Options) -> Result<(Self, Vec<usize>), String> {
        let Task::Approx {
            sampling,
            probes,
            architecture,
            ..
        } = &options.task
        else {
            return Err("--warm-start requires numeric fitting".into());
        };
        let shape = Shape::with_inputs(p, teacher, teacher, None)?;
        let mut data = Observations::new(&shape.inputs(), sampling)?;
        let baseline = data.acquire(
            p,
            teacher,
            &shape,
            *probes,
            architecture.unwrap_or(Architecture::Auto),
            None,
        )?;
        let selection = selection_rows(data.rows.len())?;
        let (inputs, labels) = data
            .rows
            .iter()
            .zip(&baseline.labels)
            .enumerate()
            .filter(|(i, _)| selection.binary_search(i).is_err())
            .map(|(_, (x, y))| (x.clone(), y.clone()))
            .unzip();
        let seed = Numeric::from_examples(shape, inputs, labels, &options.task)?;
        Ok((
            Self {
                model: seed,
                data,
                baseline,
            },
            selection,
        ))
    }
}
