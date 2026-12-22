//! Train on two domains and search the third. See docs/learn-extrema-cross-domain.md.
//! Pass --strides for the wider row grids and fixed multiscale controls.
use makoto_learn::extrema::{
    series::multiscale::{Model, RowModel, TrainingGroup},
    Direction,
};
use std::{fmt::Write, thread};

#[path = "extrema_transfer/domains.rs"]
mod domains;
#[path = "extrema_transfer/policy.rs"]
mod policy;
#[path = "extrema_transfer/score.rs"]
mod score;
use domains::Group;
use policy::Policy;
use score::{Reference, SEEDS};

const LIMITS: [usize; 6] = [64, 128, 256, 512, 1024, 2048];

struct Losses<'a> {
    id: &'a str,
    fold: usize,
    rows: TrainingGroup,
    timed: Option<TrainingGroup>,
}

// A loss table never draws from more than one star, participant or event.
// Each event averages its own stations before it contributes to a fit.
fn measure(groups: &[Group], direction: Direction, budget: usize, sweep: bool) -> Vec<Losses<'_>> {
    let seeds: Vec<_> = (1000..if cfg!(debug_assertions) { 1002 } else { 1024 }).collect();
    let limit = if sweep {
        *LIMITS.last().unwrap()
    } else {
        LIMITS[0]
    };
    groups
        .iter()
        .filter_map(|g| {
            let fold = g.fold?;
            let values: Vec<_> = g.traces.iter().map(|t| t.values.as_slice()).collect();
            let rows = TrainingGroup::measure_rows_up_to(direction, budget, &values, &seeds, limit)
                .unwrap();
            let timed = (!sweep && g.traces[0].hz.is_some()).then(|| {
                let traces: Vec<_> = g
                    .traces
                    .iter()
                    .map(|t| (t.hz.unwrap(), t.values.as_slice()))
                    .collect();
                TrainingGroup::measure(direction, budget, &traces, &seeds).unwrap()
            });
            Some(Losses {
                id: &g.id,
                fold,
                rows,
                timed,
            })
        })
        .collect()
}

// Restrict a common training table to nested grids. The original labels
// "cross" and "same" always refer to the 64-row limit.
fn fit(name: &str, groups: &[&TrainingGroup], sweep: bool) -> Vec<(String, RowModel)> {
    let mut fits = vec![(
        name.to_owned(),
        RowModel::fit_up_to(groups, LIMITS[0]).unwrap(),
    )];
    if sweep {
        for &limit in &LIMITS[1..] {
            fits.push((
                format!("{name}{limit}"),
                RowModel::fit_up_to(groups, limit).unwrap(),
            ));
        }
    }
    fits
}

fn cross_fit(sources: [&[Losses<'_>]; 2], sweep: bool) -> (Vec<(String, RowModel)>, String) {
    // Each domain has half the weight regardless of its number of groups.
    let means = sources.map(|source| {
        let groups: Vec<_> = source.iter().map(|g| &g.rows).collect();
        TrainingGroup::mean(&groups).unwrap()
    });
    let models = fit("cross", &[&means[0], &means[1]], sweep);
    let ids = sources
        .into_iter()
        .flatten()
        .map(|g| g.id)
        .collect::<Vec<_>>()
        .join("|");
    (models, ids)
}

fn compare(domains: &[Vec<Group>; 3], direction: Direction, budget: usize, sweep: bool) -> String {
    let losses = domains
        .each_ref()
        .map(|groups| measure(groups, direction, budget, sweep));
    let mut fixed = Vec::new();
    if sweep {
        for stride in [16, 32].into_iter().chain(LIMITS) {
            let model = RowModel::fixed_stride(direction, budget, stride).unwrap();
            fixed.push((format!("fixed{stride}"), model));
        }
    }
    let mut out = String::new();
    for (target, a, b) in [(0, 1, 2), (1, 0, 2), (2, 0, 1)] {
        let (cross, sources) = cross_fit([&losses[a], &losses[b]], sweep);
        for group in &domains[target] {
            // Same-domain controls repeat the earlier folds exactly. Row
            // strides isolate transfer from the change in physical units.
            let train: Vec<_> = losses[target]
                .iter()
                .filter(|g| Some(g.fold) != group.fold)
                .collect();
            let ids = train.iter().map(|g| g.id).collect::<Vec<_>>().join("|");
            let same = fit(
                "same",
                &train.iter().map(|g| &g.rows).collect::<Vec<_>>(),
                sweep,
            );
            let timed = (!sweep && group.traces[0].hz.is_some()).then(|| {
                Model::fit(
                    &train
                        .iter()
                        .map(|g| g.timed.as_ref().unwrap())
                        .collect::<Vec<_>>(),
                )
                .unwrap()
            });
            let id = &group.id;
            let cohort = group.cohort;
            assert!(!sources.split('|').chain(ids.split('|')).any(|x| x == id));
            for trace in &group.traces {
                let station = &trace.station;
                let len = trace.values.len();
                let reference = Reference::new(&trace.values, direction);
                let mut emit = |method: &str, policy: Policy, training: &str| {
                    let s = reference.evaluate(budget, |seed, read| {
                        policy.probe(len, direction, budget, seed, read)
                    });
                    let schedule = policy.schedule(false);
                    writeln!(out, "{cohort},{id},{station},{len},{training},{direction:?},{budget},{method},{SEEDS},{budget},{:.12},{:.12},{:.9},{:.9},{schedule},{}",
                        s.gap, s.gap_pct, s.exact, s.tail, s.ns).unwrap();
                };
                emit("refined", Policy::Refined, "-");
                for (models, training) in [
                    (&cross, sources.as_str()),
                    (&same, ids.as_str()),
                    (&fixed, "-"),
                ] {
                    for (method, model) in models {
                        emit(method, Policy::Rows(*model), training);
                    }
                }
                if !sweep {
                    let native = match (timed, trace.hz) {
                        (Some(m), Some(hz)) => Policy::Time(m, hz),
                        (None, None) => Policy::Rows(same[0].1),
                        _ => unreachable!("inconsistent cadence within group"),
                    };
                    emit("native", native, &ids);
                }
            }
        }
    }
    out
}

fn main() {
    let sweep = std::env::args().any(|arg| arg == "--strides");
    let domains = &domains::load();
    println!("{}", domains::HEADER);
    thread::scope(|scope| {
        let mut jobs = Vec::new();
        for direction in [Direction::Min, Direction::Max] {
            for budget in [64, 256, 512] {
                jobs.push(scope.spawn(move || compare(domains, direction, budget, sweep)));
            }
        }
        for job in jobs {
            print!("{}", job.join().unwrap());
        }
    });
}
