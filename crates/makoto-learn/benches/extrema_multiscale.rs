//! Fit the exploration share and stride on other stars or EEG participants.
//! See docs/learn-extrema-multiscale.md for folds, controls and units.
use makoto_learn::extrema::{
    series::multiscale::{Model, RowModel, TrainingGroup},
    Direction,
};
use std::{fmt::Write, thread};

#[path = "extrema_transfer/cohort.rs"]
mod cohort;
#[path = "extrema_transfer/score.rs"]
mod score;
use cohort::Recording;
use score::{Reference, SEEDS};

const EEG_HZ: u32 = 160;
const FOLDS: usize = 4;

#[derive(Clone, Copy)]
enum Domain {
    Kepler,
    Eeg,
}

#[path = "extrema_transfer/policy.rs"]
mod policy;
use policy::Policy;

fn compare(domain: Domain, rows: &[Recording], direction: Direction, budget: usize) -> String {
    let name = match domain {
        Domain::Kepler => "kepler",
        Domain::Eeg => "eeg",
    };
    let seeds: Vec<_> = (1000..if cfg!(debug_assertions) { 1002 } else { 1024 }).collect();
    // Each ID has one independent loss table. No shared preprocessing.
    let groups: Vec<_> = rows
        .iter()
        .map(|row| {
            match domain {
                Domain::Kepler => {
                    TrainingGroup::measure_rows(direction, budget, &[&row.values], &seeds)
                }
                Domain::Eeg => {
                    TrainingGroup::measure(direction, budget, &[(EEG_HZ, &row.values)], &seeds)
                }
            }
            .unwrap()
        })
        .collect();

    let mut out = String::new();
    for fold in 0..FOLDS {
        let training: Vec<_> = (0..rows.len()).filter(|i| i % FOLDS != fold).collect();
        let ids = training
            .iter()
            .map(|&i| rows[i].id.as_str())
            .collect::<Vec<_>>()
            .join("|");
        let fit: Vec<_> = training.iter().map(|&i| &groups[i]).collect();
        let (tuned, fixed, learned) = match domain {
            Domain::Kepler => (
                Policy::Rows(RowModel::fit_refined(&fit).unwrap()),
                Policy::Rows(RowModel::fixed(direction, budget).unwrap()),
                Policy::Rows(RowModel::fit(&fit).unwrap()),
            ),
            Domain::Eeg => (
                Policy::Time(Model::fit_refined(&fit).unwrap(), EEG_HZ),
                Policy::Time(Model::fixed(direction, budget).unwrap(), EEG_HZ),
                Policy::Time(Model::fit(&fit).unwrap(), EEG_HZ),
            ),
        };
        for (index, row) in rows.iter().enumerate() {
            let split = if index % FOLDS == fold {
                "test"
            } else {
                "train"
            };
            let id = &row.id;
            let len = row.values.len();
            let reference = Reference::new(&row.values, direction);
            for (method, policy) in [
                ("refined", Policy::Refined),
                ("tuned", tuned),
                ("fixed", fixed),
                ("multiscale", learned),
            ] {
                let s = reference.evaluate(budget, |seed, read| {
                    policy.probe(len, direction, budget, seed, read)
                });
                let schedule = policy.schedule(matches!(domain, Domain::Eeg));
                writeln!(out, "{name},{fold},{split},{id},{ids},{len},{direction:?},{budget},{method},{SEEDS},{budget},{:.12},{:.12},{:.9},{:.9},{},{schedule}",
                    s.gap,s.gap_pct,s.exact,s.tail,s.ns).unwrap();
            }
        }
    }
    out
}

fn main() {
    eprintln!("NASA Kepler via MAST. G. Schalk, EEG Motor Movement/Imagery Dataset v1.0.0, PhysioNet (2009) https://physionet.org/content/eegmmidb/1.0.0/ under ODC-By https://physionet.org/content/eegmmidb/view-license/1.0.0/");
    println!("domain,fold,split,id,train_ids,len,direction,budget,method,seeds,calls,mean_gap,gap_pct,exact_pct,tail_pct,median_ns,schedule");
    let stars = &cohort::load("astronomy", 16);
    let participants = &cohort::load("neuroscience", 20);
    thread::scope(|scope| {
        let mut jobs = Vec::new();
        for direction in [Direction::Min, Direction::Max] {
            for budget in [64, 256, 512] {
                jobs.push(scope.spawn(move || {
                    let mut out = compare(Domain::Kepler, stars, direction, budget);
                    out.push_str(&compare(Domain::Eeg, participants, direction, budget));
                    out
                }));
            }
        }
        for job in jobs {
            print!("{}", job.join().unwrap());
        }
    });
}
