//! Collect labels, fit a model and look for inputs that refute it.
//!
//! A model is accepted only after it meets the budget on inputs that never
//! took part in its fit. Failing inputs join the training set for the next
//! round, and the round after that validates on fresh ones.
use super::layout::{axis, display, range, Layout};
use super::Axis;
use makoto_core::{FnId, Program, QName, Ty};
use makoto_interp::{CheckLoc, Error, Interpreter, Outcome, Run, Value};
use makoto_learn::exact::{
    refine, score, search, stencil, Candidate, Config, Family, Model, Sampler, Score, MAX_TABLE,
};
use num_bigint::BigInt;
use serde_json::{json, Value as Json};
use std::collections::{BTreeMap, BTreeSet};

pub(super) type Row = Vec<BigInt>;

const ROUNDS: usize = 16;
/// Rounds that may add labels without finding a model in the budget.
const STALLS: usize = 3;
const HOLDOUT: usize = 64;

type Call<'a> = &'a dyn Fn(&[Value]) -> Result<Run, Error>;

/// An executable function on scalar coordinates.
pub(super) struct Oracle<'a> {
    name: &'a QName,
    layout: &'a Layout,
    call: Call<'a>,
    known: BTreeMap<Row, Option<Row>>,
    pub usage: Usage,
}

#[derive(Clone, Copy, Debug, Default)]
pub(super) struct Usage {
    pub calls: usize,
    pub steps: u64,
    /// Generated inputs outside the function's precondition.
    pub skipped: usize,
}

fn describe(layout: &Layout, x: &[BigInt]) -> String {
    let row: Vec<_> = layout
        .inputs
        .iter()
        .zip(x)
        .map(|(ty, n)| display(ty, n))
        .collect();
    format!("[{}]", row.join(", "))
}

/// The value of a run, or `None` when the arguments violate a precondition.
/// Any other failed check, fault or limit is an error.
pub(super) fn returned(
    name: &QName,
    layout: &Layout,
    x: &[BigInt],
    run: Run,
) -> Result<Option<Row>, String> {
    let entry = |id: &makoto_interp::CheckId| id.loc == CheckLoc::Entry && id.item == *name;
    if run.violations.iter().any(|v| entry(&v.id)) {
        return Ok(None);
    }
    let fail = |reason: String| format!("{name} failed at input {}: {reason}", describe(layout, x));
    if let Some(v) = run.unknown.iter().find(|v| entry(&v.id)) {
        return Err(fail(format!("cannot decide {}", v.id)));
    }
    if let Some(v) = run.violations.first() {
        return Err(fail(format!("{} does not hold", v.id)));
    }
    if !run.contracts_ok() || !run.conformance.is_empty() {
        return Err(fail("a runtime check does not hold".into()));
    }
    match run.outcome {
        Outcome::Returned(value) => layout.flatten(&value).map(Some).map_err(fail),
        Outcome::Fault(fault) => Err(fail(format!("fault {}", fault.id()))),
        Outcome::ResourceLimit(limit) => Err(fail(format!(
            "{limit}. Restrict the inputs with --bounds or --inputs"
        ))),
        Outcome::Inconclusive(reason) => Err(fail(reason)),
    }
}

/// Run `work` with one interpreter thread for all of its calls.
pub(super) fn drive<T: Send>(
    p: &Program,
    name: &QName,
    id: FnId,
    layout: &Layout,
    work: impl FnOnce(&mut Oracle) -> Result<T, String> + Send,
) -> Result<T, String> {
    // Clauses at entry only matter for functions that have some.
    let checked = !p.func(id).requires.is_empty();
    Interpreter::new(p)
        .map_err(|e| e.to_string())?
        .with_contract_checking(checked)
        .with_function_runner(id, |call| {
            work(&mut Oracle {
                name,
                layout,
                call,
                known: BTreeMap::new(),
                usage: Usage::default(),
            })
        })
        .map_err(|e| e.to_string())?
}

impl Oracle<'_> {
    pub fn label(&mut self, x: &[BigInt]) -> Result<Option<Row>, String> {
        if let Some(y) = self.known.get(x) {
            return Ok(y.clone());
        }
        let run = (self.call)(&self.layout.arguments(x)).map_err(|e| e.to_string())?;
        self.usage.calls += 1;
        self.usage.steps += run.steps;
        let y = returned(self.name, self.layout, x, run)?;
        self.usage.skipped += usize::from(y.is_none());
        self.known.insert(x.to_vec(), y.clone());
        Ok(y)
    }
}

#[derive(Clone, Default)]
pub(super) struct Data {
    pub rows: Vec<Row>,
    pub labels: Vec<Row>,
    seen: BTreeSet<Row>,
}

impl Data {
    pub fn push(&mut self, x: Row, y: Row) -> bool {
        let new = self.seen.insert(x.clone());
        if new {
            self.rows.push(x);
            self.labels.push(y);
        }
        new
    }

    fn column(&self, k: usize) -> Vec<BigInt> {
        self.labels.iter().map(|y| y[k].clone()).collect()
    }
}

/// Where validation inputs come from.
enum Holdout {
    /// New random draws in every round.
    Fresh,
    /// Observations set aside before the first fit.
    Pool(Data),
    /// Every input is in the training set, or too few exist to set any aside.
    None,
}

pub(super) struct Plan {
    train: Data,
    holdout: Holdout,
    pub sampling: &'static str,
    pub exhaustive: bool,
    /// Adaptive queries allowed after the initial sample.
    probes: usize,
    axes: Vec<Axis>,
    anchors: Vec<BigInt>,
    bits: u64,
}

fn mix(i: usize) -> u64 {
    let z = (i as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    (z ^ (z >> 29)).wrapping_mul(0xbf58_476d_1ce4_e5b9) >> 32
}

/// Integer constants in the teacher's checked code. They only seed samples.
pub(super) fn constants(p: &Program, id: FnId) -> Vec<BigInt> {
    fn walk(v: &Json, out: &mut BTreeSet<BigInt>) {
        let n = match v {
            Json::Array(xs) => return xs.iter().for_each(|x| walk(x, out)),
            Json::Object(xs) => return xs.values().for_each(|x| walk(x, out)),
            Json::Number(n) => n.to_string(),
            Json::String(s) => s.clone(),
            _ => return,
        };
        if let Some(n) = super::super::options::decimal(&n) {
            if n.bits() > 4 {
                out.insert(BigInt::from(n.magnitude().clone()));
            }
        }
    }
    let mut found = BTreeSet::new();
    if let Some(model) = makoto_core::contract_model_bytes(p, id)
        .and_then(|bytes| serde_json::from_slice::<Json>(&bytes).ok())
    {
        walk(&model, &mut found);
    }
    // The largest constants are the hardest to meet by chance.
    found.into_iter().rev().take(64).collect()
}

impl Plan {
    pub fn size(&self) -> usize {
        let held = match &self.holdout {
            Holdout::Pool(data) => data.rows.len(),
            _ => 0,
        };
        self.train.rows.len() + held
    }

    /// Set aside a deterministic fifth of the observations.
    pub fn observed(all: Data, sampling: &'static str, keep_all: bool, probes: usize) -> Self {
        let mut plan = Self {
            train: Data::default(),
            holdout: Holdout::None,
            sampling,
            exhaustive: false,
            probes,
            axes: Vec::new(),
            anchors: Vec::new(),
            bits: 0,
        };
        if keep_all || all.rows.len() < 8 {
            plan.train = all;
            return plan;
        }
        let mut order: Vec<usize> = (0..all.rows.len()).collect();
        order.sort_by_key(|&i| (mix(i), i));
        let held: BTreeSet<usize> = order.into_iter().take(all.rows.len() / 5).collect();
        let mut pool = Data::default();
        for (i, (x, y)) in all.rows.into_iter().zip(all.labels).enumerate() {
            let side = if held.contains(&i) {
                &mut pool
            } else {
                &mut plan.train
            };
            side.push(x, y);
        }
        plan.holdout = Holdout::Pool(pool);
        plan
    }

    pub fn provided(
        oracle: &mut Oracle,
        rows: Vec<Row>,
        types: &[Ty],
        keep_all: bool,
        probes: Option<usize>,
    ) -> Result<Self, String> {
        let mut all = Data::default();
        for x in rows {
            if let Some(y) = oracle.label(&x)? {
                all.push(x, y);
            }
        }
        if all.rows.is_empty() {
            return Err("no --inputs row satisfies the function's precondition".into());
        }
        let mut plan = Self::observed(all, "provided", keep_all, probes.unwrap_or(0));
        plan.axes = types.iter().map(axis).collect();
        Ok(plan)
    }

    /// Enumerate a small box. Otherwise draw inputs at every scale, half of
    /// them in groups that differ by one step on one axis.
    pub fn generated(
        oracle: &mut Oracle,
        axes: Vec<Axis>,
        anchors: Vec<BigInt>,
        samples: Option<usize>,
        probes: Option<usize>,
    ) -> Result<Self, String> {
        let size = axes.iter().try_fold(BigInt::from(1), |n, a| {
            a.len().map(|len| n * len).filter(|n| n.bits() < 32)
        });
        let wanted = samples.unwrap_or(256);
        let scale = anchors.iter().map(BigInt::bits).max().unwrap_or(0) + 64;
        let mut plan = Self {
            train: Data::default(),
            holdout: Holdout::Fresh,
            sampling: "generated",
            exhaustive: false,
            probes: probes.unwrap_or(4096),
            bits: scale.max(1024),
            axes,
            anchors,
        };
        let small = size.is_some_and(|n| n <= BigInt::from(samples.unwrap_or(1024)));
        if small {
            plan.sampling = "exhaustive";
            plan.exhaustive = true;
            plan.holdout = Holdout::None;
            let mut x: Row = plan
                .axes
                .iter()
                .map(|a| a.min.clone().expect("finite"))
                .collect();
            loop {
                if let Some(y) = oracle.label(&x)? {
                    plan.train.push(x.clone(), y);
                }
                let Some(j) = (0..x.len()).find(|&j| Some(&x[j]) != plan.axes[j].max.as_ref())
                else {
                    break;
                };
                x[j] += 1;
                for i in 0..j {
                    x[i] = plan.axes[i].min.clone().expect("finite");
                }
            }
        } else {
            let mut sampler = Sampler::new(&plan.axes, &plan.anchors, plan.bits, 0);
            let mut queue = sampler.corners();
            // Rare preconditions can reject most draws. Bound the attempts.
            for _ in 0..wanted.saturating_mul(16) {
                if plan.train.rows.len() >= wanted {
                    break;
                }
                let x = match queue.pop() {
                    Some(x) => x,
                    None => {
                        let x = sampler.row();
                        if plan.train.rows.len() < wanted / 2 {
                            queue = stencil(&plan.axes, &x);
                        }
                        x
                    }
                };
                if let Some(y) = oracle.label(&x)? {
                    plan.train.push(x, y);
                }
            }
        }
        if plan.train.rows.is_empty() {
            return Err("no generated input satisfies the function's precondition. Supply eligible rows with --inputs".into());
        }
        Ok(plan)
    }

    /// Inputs outside the training set, with their labels.
    fn validation(
        &self,
        round: usize,
        train: &Data,
        oracle: Option<&mut Oracle>,
    ) -> Result<Data, String> {
        let mut held = Data::default();
        if let (Holdout::Fresh, Some(oracle)) = (&self.holdout, oracle) {
            let mut sampler = Sampler::new(&self.axes, &self.anchors, self.bits, 1 + round as u64);
            for _ in 0..HOLDOUT * 16 {
                if held.rows.len() == HOLDOUT {
                    break;
                }
                let x = sampler.row();
                if train.seen.contains(&x) || held.seen.contains(&x) {
                    continue;
                }
                if let Some(y) = oracle.label(&x)? {
                    held.push(x, y);
                }
            }
        }
        Ok(held)
    }
}

pub(super) struct Found {
    /// One candidate per output, scored on the training set.
    pub models: Vec<Candidate>,
    pub train: Data,
    pub holdout: Data,
    pub rounds: usize,
    pub counterexamples: usize,
    pub boundary_queries: usize,
    /// A boundary search ran out of queries.
    pub exhausted: bool,
}

pub(super) enum Search {
    Found(Box<Found>),
    /// The smallest maximum error reached on the training rows.
    Missed {
        error: BigInt,
        family: Family,
        rows: usize,
    },
}

pub(super) struct Settings<'a> {
    pub outputs: &'a [Ty],
    pub family: Family,
    pub accurate: bool,
}

/// Statistics over all output coordinates. A row is exact if all of them are.
pub(super) fn measure(models: &[&Model], outputs: &[Ty], data: &Data) -> Score {
    let mut total = Score {
        exact: data.rows.len(),
        max_error: BigInt::default(),
        total_error: BigInt::default(),
    };
    for (x, y) in data.rows.iter().zip(&data.labels) {
        let mut exact = true;
        for ((m, ty), y) in models.iter().zip(outputs).zip(y) {
            let one = score(
                m,
                &range(ty),
                std::slice::from_ref(x),
                std::slice::from_ref(y),
            );
            exact &= one.exact == 1;
            total.total_error += one.total_error;
            total.max_error = total.max_error.max(one.max_error);
        }
        total.exact -= usize::from(!exact);
    }
    total
}

impl Settings<'_> {
    // A boolean is right or wrong. No error budget applies to it.
    fn budget(&self, k: usize, max_error: &BigInt) -> BigInt {
        if self.outputs[k] == Ty::Bool {
            BigInt::default()
        } else {
            max_error.clone()
        }
    }

    fn fits(&self, models: &[Candidate], max_error: &BigInt, x: &[BigInt], y: &[BigInt]) -> bool {
        models.iter().enumerate().all(|(k, c)| {
            let p = range(&self.outputs[k]).clamp(c.model.predict(x));
            BigInt::from((p - &y[k]).magnitude().clone()) <= self.budget(k, max_error)
        })
    }

    pub fn run(
        &self,
        plan: &Plan,
        max_error: &BigInt,
        mut oracle: Option<&mut Oracle>,
    ) -> Result<Search, String> {
        let mut train = plan.train.clone();
        let mut pool = match &plan.holdout {
            Holdout::Pool(data) => data.clone(),
            _ => Data::default(),
        };
        let mut probes = if oracle.is_some() { plan.probes } else { 0 };
        let (mut boundary_queries, mut counterexamples) = (0, 0);
        let mut exhausted = false;
        let mut stalls = 0;
        let mut best = None;
        for round in 0..ROUNDS {
            let mut models = Vec::new();
            let mut unexplained = BTreeSet::new();
            let mut worst = BigInt::default();
            for (k, ty) in self.outputs.iter().enumerate() {
                let labels = train.column(k);
                let mut config = Config {
                    max_error: self.budget(k, max_error),
                    family: self.family,
                    accurate: self.accurate,
                    range: range(ty),
                };
                let mut found = search(&train.rows, &labels, &config)?;
                let missed = found.candidates[0].score.max_error > config.max_error;
                // On a complete domain a table is the function itself.
                if missed
                    && plan.exhaustive
                    && self.family == Family::Auto
                    && train.rows.len() <= MAX_TABLE
                {
                    config.family = Family::Table;
                    found = search(&train.rows, &labels, &config)?;
                }
                let candidate = found.candidates.swap_remove(0);
                let error = &candidate.score.max_error;
                if *error > config.max_error {
                    worst = worst.max(error.clone());
                    if found.unexplained.is_empty() {
                        unexplained.extend((0..train.rows.len()).filter(|&i| {
                            let p = config.range.clamp(candidate.model.predict(&train.rows[i]));
                            p != labels[i]
                        }));
                    }
                    unexplained.extend(found.unexplained);
                }
                models.push(candidate);
            }
            if worst != BigInt::default() {
                let family = models
                    .iter()
                    .max_by_key(|c| &c.score.max_error)
                    .expect("one model per output")
                    .family;
                best = Some((worst, family, train.rows.len()));
                stalls += 1;
                if stalls > STALLS || pool.rows.is_empty() && probes == 0 {
                    break;
                }
                // Label the surroundings of rows without a formula, spread
                // over the whole list.
                let picked: Vec<usize> = unexplained.into_iter().collect();
                let step = picked.len().div_ceil(16).max(1);
                let mut added = false;
                if let Some(oracle) = oracle.as_deref_mut() {
                    for &i in picked.iter().step_by(step) {
                        for x in stencil(&plan.axes, &train.rows[i].clone()) {
                            if probes == 0 {
                                break;
                            }
                            if train.seen.contains(&x) {
                                continue;
                            }
                            probes -= 1;
                            if let Some(y) = oracle.label(&x)? {
                                added |= train.push(x, y);
                            }
                        }
                    }
                }
                if !added {
                    break;
                }
                continue;
            }

            best = None;

            // Pin down each boundary before spending labels on validation.
            let before = train.rows.len();
            if let Some(oracle) = oracle.as_deref_mut().filter(|_| probes != 0) {
                for (k, c) in models.iter().enumerate() {
                    let budget = self.budget(k, max_error);
                    let r = refine(
                        &c.model,
                        &train.rows[..before],
                        &range(&self.outputs[k]),
                        &budget,
                        probes,
                        |x| Ok(oracle.label(x)?.map(|y| y[k].clone())),
                    )?;
                    probes -= r.queries;
                    boundary_queries += r.queries;
                    exhausted |= r.exhausted;
                    for x in r.rows {
                        let y = oracle.label(&x)?.expect("labeled during refinement");
                        train.push(x, y);
                    }
                }
            }
            let settled = (before..train.rows.len())
                .all(|i| self.fits(&models, max_error, &train.rows[i], &train.labels[i]));
            if !settled {
                continue;
            }

            let held = match &plan.holdout {
                Holdout::Pool(_) => pool.clone(),
                _ => plan.validation(round, &train, oracle.as_deref_mut())?,
            };
            let bad: Vec<usize> = (0..held.rows.len())
                .filter(|&i| !self.fits(&models, max_error, &held.rows[i], &held.labels[i]))
                .collect();
            if bad.is_empty() {
                for (k, c) in models.iter_mut().enumerate() {
                    let labels = train.column(k);
                    c.score = score(&c.model, &range(&self.outputs[k]), &train.rows, &labels);
                }
                return Ok(Search::Found(Box::new(Found {
                    models,
                    train,
                    holdout: held,
                    rounds: round + 1,
                    counterexamples,
                    boundary_queries,
                    exhausted,
                })));
            }
            counterexamples += bad.len();
            for &i in &bad {
                train.push(held.rows[i].clone(), held.labels[i].clone());
                let adaptive = !plan.axes.is_empty();
                let Some(oracle) = oracle.as_deref_mut().filter(|_| adaptive) else {
                    continue;
                };
                for x in stencil(&plan.axes, &held.rows[i]) {
                    if probes == 0 || train.seen.contains(&x) {
                        continue;
                    }
                    probes -= 1;
                    if let Some(y) = oracle.label(&x)? {
                        train.push(x, y);
                    }
                }
            }
            if matches!(plan.holdout, Holdout::Pool(_)) {
                let mut rest = Data::default();
                for (x, y) in pool.rows.iter().zip(&pool.labels) {
                    if !train.seen.contains(x) {
                        rest.push(x.clone(), y.clone());
                    }
                }
                pool = rest;
            }
        }
        // Counterexamples kept arriving. Report the last model's error on
        // everything collected so far.
        let (error, family, rows) = match best {
            Some(best) => best,
            None => {
                let mut worst = (BigInt::default(), self.family);
                for (k, ty) in self.outputs.iter().enumerate() {
                    let labels = train.column(k);
                    let config = Config {
                        max_error: BigInt::default(),
                        family: self.family,
                        accurate: true,
                        range: range(ty),
                    };
                    let c = search(&train.rows, &labels, &config)?
                        .candidates
                        .swap_remove(0);
                    if c.score.max_error >= worst.0 {
                        worst = (c.score.max_error, c.family);
                    }
                }
                (worst.0, worst.1, train.rows.len())
            }
        };
        Ok(Search::Missed {
            error: error.max(max_error + 1u8),
            family,
            rows,
        })
    }
}

/// The result for the requested budget, or for the smallest larger one found.
pub(super) struct Explored {
    pub found: Option<Box<Found>>,
    pub budget: BigInt,
    /// The closest family and the rows it was fitted to, if the requested
    /// budget was not met.
    pub missed: Option<(Family, usize)>,
    pub sampling: &'static str,
    pub exhaustive: bool,
    /// Observations before any adaptive query.
    pub size: usize,
    pub usage: Usage,
}

/// Raise a budget that no model meets to the error actually reached. Running
/// the same search again confirms that a suggested budget works.
pub(super) fn settle(
    settings: &Settings,
    plan: &Plan,
    max_error: &BigInt,
    mut oracle: Option<&mut Oracle>,
) -> Result<Explored, String> {
    let mut result = Explored {
        found: None,
        budget: max_error.clone(),
        missed: None,
        sampling: plan.sampling,
        exhaustive: plan.exhaustive,
        size: plan.size(),
        usage: Usage::default(),
    };
    for _ in 0..5 {
        match settings.run(plan, &result.budget, oracle.as_deref_mut())? {
            Search::Found(found) => {
                result.found = Some(found);
                break;
            }
            Search::Missed {
                error,
                family,
                rows,
            } => {
                result.missed = Some((family, rows));
                // No integer budget excuses a wrong boolean.
                if settings.outputs.iter().all(|t| *t == Ty::Bool) {
                    break;
                }
                result.budget = error;
            }
        }
    }
    if let Some(oracle) = oracle {
        result.usage = oracle.usage;
    }
    Ok(result)
}

pub(super) fn summary(data: &Data, s: &Score) -> Json {
    json!({
        "inputs": data.rows.len(), "exact": s.exact,
        "max_error": s.max_error.to_string(), "total_error": s.total_error.to_string(),
    })
}
