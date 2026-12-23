//! Learn the initial value of a checked threshold search. The predictor
//! proposes a value. The original loop guard determines success, and proof
//! replay checks the entire new function against the teacher's contract.
mod rewrite;

use super::data::{self, Measurements, Observations};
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
    seed: Numeric,
    data: Observations,
    baseline: Measurements,
    selection: Vec<usize>,
}

// Sampling produces sorted rows, and an adaptive acquisition can instead
// put all the extreme cases first. Shuffle before reserving one fifth for
// selection. Keep the same cases for Core counts and paired native timing.
fn selection_rows(count: usize) -> Vec<usize> {
    let mut state = 43;
    let mut indices: Vec<_> = (0..count).collect();
    let n = count.div_ceil(5).min(256);
    for i in 0..n {
        let j = i + (data::splitmix(&mut state) % (count - i) as u64) as usize;
        indices.swap(i, j);
    }
    indices.truncate(n);
    indices.sort_unstable();
    indices
}

impl WarmStart {
    pub(super) fn train(
        p: &Program,
        teacher: FnId,
        root: &graph::Node,
        options: &Options,
    ) -> Result<Self, String> {
        let Task::Approx {
            sampling,
            probes,
            architecture,
            ..
        } = &options.task
        else {
            return Err("--warm-start requires numeric fitting".into());
        };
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
        if data.rows.len() < 2 {
            return Err("--warm-start needs at least two distinct observations".into());
        }
        let selection = selection_rows(data.rows.len());
        let (inputs, labels) = data
            .rows
            .iter()
            .zip(&baseline.labels)
            .enumerate()
            .filter(|(i, _)| selection.binary_search(i).is_err())
            .map(|(_, (x, y))| (x.clone(), y.clone()))
            .unzip();
        let seed = Numeric::from_examples(shape, inputs, labels, &options.task)?;
        Ok(Self {
            search,
            strategies,
            helper,
            seed,
            data,
            baseline,
            selection,
        })
    }

    // Each entry is [seed rank, rewrite strategy]. Try all strategies for
    // a rank together so a rejected loop entry can still use guarded replay.
    pub(super) fn choices(&self) -> Vec<Vec<usize>> {
        self.seed
            .seed_ranks()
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
        let body = self.seed.body(&self.search.params, &choice[..1], false)?;
        Ok(format!("{signature} {body}"))
    }

    pub(super) fn model(&self, choice: &[usize]) -> Json {
        json!({
            "family": "warm-start", "predictor": self.helper.to_string(),
            "candidate": self.search.candidate, "target": self.search.target,
            "guard": self.search.guard, "strategy": self.strategy(choice),
            "seed": self.seed.model(&choice[..1])
        })
    }

    pub(super) fn benchmark_inputs(&self) -> Vec<Vec<Value>> {
        self.selection
            .iter()
            .map(|&i| self.data.arguments(self.seed.shape(), i))
            .collect()
    }

    pub(super) fn benchmark_results(&self, p: &Program, teacher: FnId) -> Vec<Value> {
        let Ty::Int(ty) = p.func(teacher).ret else {
            unreachable!("checked scalar result")
        };
        self.selection
            .iter()
            .map(|&i| Value::int(self.baseline.labels[i][0].into(), ty))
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
        let seed = self.seed.validate(p, predictor, &choice[..1])?;
        let actual = data::evaluate(p, target, self.seed.shape(), &self.data)?;
        let mut teacher_steps = 0;
        let mut candidate_steps = 0;
        let mut faster = 0;
        let mut slower = 0;
        let mut rows = Vec::new();
        for &i in &self.selection {
            let before = self.baseline.steps[i];
            let after = actual.steps[i];
            teacher_steps += before;
            candidate_steps += after;
            faster += usize::from(after < before);
            slower += usize::from(after > before);
            rows.push(json!({
                "input": self.data.rows[i], "teacher": self.baseline.labels[i][0],
                "result": actual.labels[i][0], "teacher_steps": before, "candidate_steps": after
            }));
        }
        Ok(json!({
            "inputs": self.data.rows.len(), "sampling": self.data.mode,
            "probes": self.baseline.probes, "seed": seed,
            "selection_rows": rows, "faster": faster, "slower": slower,
            "teacher_steps": teacher_steps, "candidate_steps": candidate_steps
        }))
    }
}
