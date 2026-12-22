//! Re-estimate stride during refinement, using only the readings so far.
//! Pass --train to score the candidate policies on separate seeds and
//! only on eligible training groups for examples/extrema/online_fit.py.
//! Set MAKOTO_ONLINE_DECISIONS to save every stage decision in seed order.
use makoto_learn::extrema::{
    series::multiscale::{
        online::{Mode, Search},
        pilot::STRIDES,
        RowModel,
    },
    Direction,
};
use std::{fmt::Write as _, fs::File, io::Write as _, thread};

#[path = "extrema_transfer/domains.rs"]
pub mod domains;
#[path = "extrema_transfer/policy.rs"]
pub mod policy;
#[path = "extrema_transfer/score.rs"]
mod score;
use domains::Group;
use policy::Policy;
use score::{Reference, Scores, SEEDS};

#[derive(Default)]
struct Updates {
    count: usize,
    estimates: usize,
    changes: usize,
    total_length: f64,
}

impl Updates {
    fn mean_length(&self) -> f64 {
        self.total_length / self.estimates.max(1) as f64
    }
}

fn compare(
    domains: &[Vec<Group>; 3],
    direction: Direction,
    budget: usize,
    log: bool,
    training: bool,
) -> (String, String) {
    let first_seed = if training { 1000 } else { 0 };
    let suffix = if training {
        format!(",{first_seed}")
    } else {
        String::new()
    };
    let mut results = String::new();
    let mut decisions = String::new();
    let pilot = budget.div_ceil(4);
    for group in domains.iter().flatten() {
        if training && group.fold.is_none() {
            continue;
        }
        let cohort = group.cohort;
        let id = &group.id;
        for trace in &group.traces {
            let station = &trace.station;
            let len = trace.values.len();
            let reference = Reference::new(&trace.values, direction);
            let mut emit = |method: &str, schedule: &str, s: Scores, u: Updates| {
                writeln!(results, "{cohort},{id},{station},{len},-,{direction:?},{budget},{method},{SEEDS},{budget},{:.12},{:.12},{:.9},{:.9},{schedule},{},{},{},{},{}{suffix}",
                    s.gap, s.gap_pct, s.exact, s.tail, s.ns, u.count, u.estimates, u.changes, u.mean_length()).unwrap();
            };
            let mut control = |name: &str, policy: Policy| {
                let scores = reference.evaluate(budget, |seed, read| {
                    policy.probe(len, direction, budget, first_seed + seed, read);
                });
                emit(name, &policy.schedule(false), scores, Updates::default());
            };
            control("refined", Policy::Refined);
            for stride in STRIDES {
                let fixed = RowModel::fixed_stride(direction, budget, stride).unwrap();
                control(&format!("fixed{stride}"), Policy::Rows(fixed));
            }

            for stride in [256, 1024] {
                for (name, mode) in [
                    ("local", Mode::Local),
                    ("coverage", Mode::Coverage),
                    ("even", Mode::Even),
                ] {
                    let method = format!("{name}{stride}");
                    let search = Search::new(direction, budget, stride, mode).unwrap();
                    let mut runs = Vec::with_capacity(SEEDS);
                    let scores = reference.evaluate(budget, |seed, read| {
                        let seed = first_seed + seed;
                        let (stages, report) = search
                            .search(len, Some(seed), |i| Ok(((), read(i))))
                            .unwrap();
                        assert_eq!(report.calls, budget);
                        assert_eq!(report.uniform_calls, pilot);
                        runs.push((seed, stages));
                    });
                    // Aggregate decisions and format diagnostics outside the timed probes.
                    let mut u = Updates::default();
                    for (seed, stages) in runs {
                        let mut previous = pilot;
                        for d in stages {
                            assert!((previous..budget).contains(&d.calls));
                            assert!(d.current > 0 && d.nominal > 0 && d.next > 0);
                            previous = d.calls;
                            u.count += 1;
                            u.changes += usize::from(d.next != d.nominal);
                            if let Some(length) = d.length {
                                assert!(length.is_finite() && length > 0.);
                                u.estimates += 1;
                                u.total_length += length;
                            }
                            if log {
                                let length = d.length.map_or_else(String::new, |x| x.to_string());
                                writeln!(decisions, "{cohort},{id},{station},{direction:?},{budget},{method},{seed},{},{},{},{},{length}",
                                    d.calls, d.current, d.nominal, d.next).unwrap();
                            }
                        }
                    }
                    emit(&method, &format!("2/8-{method}"), scores, u);
                }
            }
        }
    }
    (results, decisions)
}

fn main() {
    let domains = &domains::load();
    let training = std::env::args().any(|arg| arg == "--train");
    let extra = if training { ",first_seed" } else { "" };
    println!(
        "{},updates,estimates,changes,mean_length{extra}",
        domains::HEADER
    );
    let mut log =
        std::env::var_os("MAKOTO_ONLINE_DECISIONS").map(|path| File::create(path).unwrap());
    if let Some(file) = &mut log {
        writeln!(
            file,
            "cohort,id,station,direction,budget,method,seed,calls,current,nominal,next,length"
        )
        .unwrap();
    }
    let enabled = log.is_some();
    thread::scope(|scope| {
        let mut jobs = Vec::new();
        for direction in [Direction::Min, Direction::Max] {
            for budget in [64, 256, 512] {
                jobs.push(
                    scope.spawn(move || compare(domains, direction, budget, enabled, training)),
                );
            }
        }
        for job in jobs {
            let (results, decisions) = job.join().unwrap();
            print!("{results}");
            if let Some(file) = &mut log {
                file.write_all(decisions.as_bytes()).unwrap();
            }
        }
    });
}
