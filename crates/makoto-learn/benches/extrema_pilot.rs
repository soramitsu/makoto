//! Choose a stride from the paid pilot readings. The static controls
//! train on the same groups and keep one stride for every test seed.
//! Pass --confidence to compare guarded switches and correlation features.
//! --paired and --sparse-pairs each enable that comparison with paired pilots.
//! --uniform-lags applies the same estimator to a uniform pilot.
//! Set MAKOTO_PILOT_DECISIONS to a CSV path to record decisions in seed order.
#[path = "../examples/extrema/pilot_options.rs"]
mod pilot_options;

use makoto_learn::extrema::{
    series::multiscale::{
        pilot::{
            Decision, Group as PilotGroup, Model as PilotModel, Predictors, Sampling, SwitchModel,
            STRIDES,
        },
        RowModel,
    },
    Direction,
};
use std::{collections::BTreeMap, fmt::Write, thread};

#[path = "extrema_transfer/domains.rs"]
mod domains;
#[path = "extrema_transfer/policy.rs"]
pub mod policy;
#[path = "extrema_transfer/score.rs"]
mod score;
use domains::Group;
use policy::Policy;
use score::{Reference, Scores, SEEDS};

struct Training<'a> {
    id: &'a str,
    fold: usize,
    data: PilotGroup,
}

fn measure(
    groups: &[Group],
    direction: Direction,
    budget: usize,
    sampling: Sampling,
) -> Vec<Training<'_>> {
    let seeds: Vec<_> = (1000..if cfg!(debug_assertions) { 1002 } else { 1512 }).collect();
    groups
        .iter()
        .filter_map(|group| {
            let fold = group.fold?; // External recordings never enter training.
            let values: Vec<_> = group.traces.iter().map(|t| t.values.as_slice()).collect();
            Some(Training {
                id: &group.id,
                fold,
                data: PilotGroup::measure_with(direction, budget, &values, &seeds, sampling)
                    .unwrap(),
            })
        })
        .collect()
}

struct Fit {
    ids: String,
    model: PilotModel,
    switches: Option<(SwitchModel, SwitchModel)>,
}

impl Fit {
    fn new(ids: String, domains: &[&[&PilotGroup]], confidence: bool) -> Self {
        // The ordinary fit uses one vote per field. Switches also need the
        // individual groups within each field to estimate uncertainty.
        let model = if let [data] = domains {
            PilotModel::fit(data).unwrap()
        } else {
            let means: Vec<_> = domains
                .iter()
                .map(|data| PilotGroup::mean(data).unwrap())
                .collect();
            PilotModel::fit(&means.iter().collect::<Vec<_>>()).unwrap()
        };
        let switches = confidence.then(|| {
            let basic = SwitchModel::fit(domains, Predictors::Basic).unwrap();
            let length = SwitchModel::fit(domains, Predictors::Correlation).unwrap();
            assert_eq!(model.static_stride(), basic.static_stride());
            assert_eq!(model.static_stride(), length.static_stride());
            (basic, length)
        });
        Self {
            ids,
            model,
            switches,
        }
    }

    fn cross(sources: [&[Training<'_>]; 2], confidence: bool) -> Self {
        let data = sources.map(|groups| groups.iter().map(|g| &g.data).collect::<Vec<_>>());
        let ids = sources
            .into_iter()
            .flatten()
            .map(|g| g.id)
            .collect::<Vec<_>>()
            .join("|");
        Self::new(ids, &[&data[0], &data[1]], confidence)
    }

    fn same(groups: &[Training<'_>], held: Option<usize>, confidence: bool) -> Self {
        let (ids, data): (Vec<_>, Vec<_>) = groups
            .iter()
            .filter(|g| Some(g.fold) != held)
            .map(|g| (g.id, &g.data))
            .unzip();
        Self::new(ids.join("|"), &[&data], confidence)
    }
}

#[derive(Default)]
struct Results {
    scores: String,
    decisions: String,
}

fn joined<T: ToString>(values: impl IntoIterator<Item = T>) -> String {
    values
        .into_iter()
        .map(|v| v.to_string())
        .collect::<Vec<_>>()
        .join("|")
}

fn diagnostics(rows: &[Decision]) -> String {
    format!(
        ",{},{},{},{}",
        joined(rows.iter().map(|d| d.proposed)),
        joined(rows.iter().map(|d| d.gain)),
        joined(rows.iter().map(|d| d.uncertainty)),
        joined(rows.iter().map(|d| d.length.unwrap_or(0.0))),
    )
}

impl Results {
    fn evaluate(
        &mut self,
        group: &Group,
        direction: Direction,
        budget: usize,
        sampling: Sampling,
        cross: &Fit,
        same: &Fit,
    ) {
        let label = match sampling {
            Sampling::Uniform => "2/8",
            Sampling::UniformLags => "uniform",
            Sampling::Paired => "paired",
            Sampling::Sparse => "sparse",
        };
        let anchors = sampling.anchors(budget.div_ceil(4));
        let id = &group.id;
        let cohort = group.cohort;
        assert!(!cross
            .ids
            .split('|')
            .chain(same.ids.split('|'))
            .any(|s| s == id));
        for trace in &group.traces {
            let station = &trace.station;
            let len = trace.values.len();
            let reference = Reference::new(&trace.values, direction);
            let mut emit = |method: &str, training: &str, schedule: &str, s: Scores| {
                writeln!(self.scores, "{cohort},{id},{station},{len},{training},{direction:?},{budget},{method},{SEEDS},{budget},{:.12},{:.12},{:.9},{:.9},{schedule},{}",
                    s.gap, s.gap_pct, s.exact, s.tail, s.ns).unwrap();
            };
            let control = |policy: Policy| {
                reference.evaluate(budget, |seed, read| {
                    policy.probe(len, direction, budget, seed, read);
                })
            };
            let fixed = |stride| {
                if sampling == Sampling::Uniform {
                    return control(Policy::Rows(
                        RowModel::fixed_stride(direction, budget, stride).unwrap(),
                    ));
                }
                reference.evaluate(budget, |seed, read| {
                    let report = sampling
                        .search_fixed(direction, budget, stride, len, Some(seed), |i| {
                            Ok(((), read(i)))
                        })
                        .unwrap();
                    assert_eq!(report.calls, budget);
                    assert_eq!(report.uniform_calls, anchors);
                })
            };
            emit(
                "refined",
                "-",
                &Policy::Refined.schedule(false),
                control(Policy::Refined),
            );
            for stride in STRIDES {
                emit(
                    &format!("fixed{stride}"),
                    "-",
                    &format!("{label}-{stride}rows"),
                    fixed(stride),
                );
            }
            for (name, fit) in [("cross", cross), ("same", same)] {
                let stride = fit.model.static_stride();
                emit(
                    name,
                    &fit.ids,
                    &format!("{label}-{stride}rows"),
                    fixed(stride),
                );

                let mut run = |suffix: &str, switch: Option<&SwitchModel>, guarded: bool| {
                    let mut choices = [0; SEEDS];
                    let mut details = Vec::with_capacity(SEEDS);
                    let scores = reference.evaluate(budget, |seed, read| {
                        let observe = |i| Ok(((), read(i)));
                        let (stride, report) = if let Some(model) = switch {
                            let (decision, report) =
                                model.search(len, Some(seed), guarded, observe).unwrap();
                            let stride = decision.stride;
                            details.push(decision);
                            (stride, report)
                        } else {
                            fit.model.search(len, Some(seed), observe).unwrap()
                        };
                        assert_eq!(report.calls, budget);
                        assert_eq!(report.uniform_calls, anchors);
                        choices[seed as usize] = stride;
                    });
                    let method = format!("{name}_{suffix}");
                    let mut counts = [0; STRIDES.len()];
                    for choice in choices {
                        counts[STRIDES.binary_search(&choice).unwrap()] += 1;
                    }
                    emit(
                        &method,
                        &fit.ids,
                        &format!("{label}-counts={}", joined(counts)),
                        scores,
                    );
                    let extra = switch.map_or_else(String::new, |_| diagnostics(&details));
                    writeln!(
                        self.decisions,
                        "{cohort},{id},{station},{direction:?},{budget},{method},{}{extra}",
                        joined(choices)
                    )
                    .unwrap();
                };
                if let Some((basic, length)) = &fit.switches {
                    run("pilot", Some(basic), false);
                    run("confident", Some(basic), true);
                    run("length", Some(length), false);
                    run("length_confident", Some(length), true);
                } else {
                    run("pilot", None, false);
                }
            }
        }
    }
}

fn compare(
    domains: &[Vec<Group>; 3],
    direction: Direction,
    budget: usize,
    sampling: Sampling,
    confidence: bool,
) -> Results {
    let training = domains
        .each_ref()
        .map(|groups| measure(groups, direction, budget, sampling));
    let mut out = Results::default();
    for (target, a, b) in [(0, 1, 2), (1, 0, 2), (2, 0, 1)] {
        let cross = Fit::cross([&training[a], &training[b]], confidence);
        let mut folds = BTreeMap::new();
        for group in &domains[target] {
            let same = folds
                .entry(group.fold)
                .or_insert_with(|| Fit::same(&training[target], group.fold, confidence));
            out.evaluate(group, direction, budget, sampling, &cross, same);
        }
    }
    out
}

fn main() -> Result<(), String> {
    let sampling = pilot_options::sampling()?;
    let confidence =
        sampling != Sampling::Uniform || std::env::args().any(|arg| arg == "--confidence");
    let domains = &domains::load();
    println!("{}", domains::HEADER);
    let mut decisions = String::from("cohort,id,station,direction,budget,method,strides");
    if confidence {
        decisions.push_str(",proposals,gains,errors,lengths");
    }
    decisions.push('\n');
    thread::scope(|scope| {
        let mut jobs = Vec::new();
        for direction in [Direction::Min, Direction::Max] {
            for budget in [64, 256, 512] {
                jobs.push(
                    scope.spawn(move || compare(domains, direction, budget, sampling, confidence)),
                );
            }
        }
        for job in jobs {
            let output = job.join().unwrap();
            print!("{}", output.scores);
            decisions.push_str(&output.decisions);
        }
    });
    if let Some(path) = std::env::var_os("MAKOTO_PILOT_DECISIONS") {
        std::fs::write(path, decisions).unwrap();
    }
    Ok(())
}
