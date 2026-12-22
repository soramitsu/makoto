//! Grouped generalization benchmark. See docs/learn-extrema-transfer.md.
//! Output is one CSV row per recording, fit, direction, cap and method.
use makoto_learn::extrema::Direction;
use std::{collections::HashSet, path::Path, time::Instant};

#[path = "extrema_transfer/search.rs"]
mod search;
use search::{Method, Search, METHODS};

const SEEDS: usize = if cfg!(debug_assertions) { 3 } else { 101 };

struct Recording {
    id: String,
    values: Vec<f64>,
}

fn load(field: &str, expected: usize) -> Vec<Recording> {
    let file = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("examples/extrema/data")
        .join(field)
        .join("cohort/series.csv");
    let csv = std::fs::read_to_string(file).unwrap();
    let mut ids = HashSet::new();
    let recordings: Vec<_> = csv
        .lines()
        .map(|line| {
            let (id, data) = line.split_once(',').unwrap();
            assert!(!id.is_empty() && ids.insert(id));
            let values: Vec<f64> = data.split(',').map(|s| s.parse().unwrap()).collect();
            assert!(values.len() > 512 && values.iter().all(|v| v.is_finite()));
            Recording {
                id: id.to_owned(),
                values,
            }
        })
        .collect();
    assert_eq!(recordings.len(), expected);
    recordings
}

struct Scores {
    gap: f64,
    exact: usize,
    tail: usize,
    ns: u128,
}

fn evaluate(
    model: &Search,
    method: Method,
    values: &[f64],
    direction: Direction,
    budget: usize,
    optimum: f64,
    cutoff: f64,
) -> Scores {
    let mut elapsed = Vec::with_capacity(SEEDS);
    let mut gaps = 0.0;
    let mut exact = 0;
    let mut tail = 0;
    // The observer is outside the learner. Only the length and individual
    // requested values cross into probe(). Check reads for every seed.
    let mut seen = vec![None; values.len()];
    for seed in 0..SEEDS {
        let mut best = None;
        let mut calls = 0;
        let start = Instant::now();
        model.probe(method, values.len(), budget, seed as u64, |i| {
            assert_ne!(seen[i].replace(seed), Some(seed), "repeated probe");
            calls += 1;
            let v = values[i];
            let winner = best.get_or_insert(v);
            *winner = match direction {
                Direction::Max => winner.max(v),
                Direction::Min => winner.min(v),
            };
            v
        });
        elapsed.push(start.elapsed());
        assert_eq!(calls, budget);
        let value = best.unwrap();
        gaps += (optimum - value).abs();
        exact += usize::from(value == optimum);
        tail += usize::from(match direction {
            Direction::Max => value >= cutoff,
            Direction::Min => value <= cutoff,
        });
    }
    elapsed.sort_unstable();
    Scores {
        gap: gaps / SEEDS as f64,
        exact,
        tail,
        ns: elapsed[SEEDS / 2].as_nanos(),
    }
}

fn fold(domain: &str, rows: &[Recording], name: &str, held: impl Fn(usize, &str) -> bool) {
    let training: Vec<_> = rows
        .iter()
        .enumerate()
        .filter(|(i, row)| !held(*i, &row.id))
        .map(|(_, row)| row)
        .collect();
    assert!(training.len() >= 2 && training.len() < rows.len());
    let ids = training
        .iter()
        .map(|r| r.id.as_str())
        .collect::<Vec<_>>()
        .join("|");
    let inputs: Vec<_> = training.iter().map(|r| r.values.as_slice()).collect();
    for direction in [Direction::Min, Direction::Max] {
        let model = Search::fit(direction, &inputs);
        let feature = model.region_feature();
        for (i, row) in rows.iter().enumerate() {
            let split = if held(i, &row.id) { "test" } else { "train" };
            let id = &row.id;
            let len = row.values.len();

            // This reference is for scoring alone, never for scaling probes.
            let mut sorted = row.values.clone();
            sorted.sort_unstable_by(f64::total_cmp);
            let span = sorted[len - 1] - sorted[0];
            let k = len.div_ceil(100);
            let (optimum, cutoff) = match direction {
                Direction::Min => (sorted[0], sorted[k - 1]),
                Direction::Max => (sorted[len - 1], sorted[len - k]),
            };
            for budget in [64, 256, 512] {
                for method in METHODS {
                    let scores = evaluate(
                        &model,
                        method,
                        &row.values,
                        direction,
                        budget,
                        optimum,
                        cutoff,
                    );
                    let method = format!("{method:?}").to_lowercase();
                    let relative = if span > 0.0 {
                        scores.gap * 100.0 / span
                    } else {
                        0.0
                    };
                    let pct = |n: usize| 100.0 * n as f64 / SEEDS as f64;
                    println!(
                        "{domain},{name},{split},{id},{ids},{len},{direction:?},{budget},{method},{SEEDS},{budget},{:.12},{relative:.12},{:.9},{:.9},{},{feature:?}",
                        scores.gap, pct(scores.exact), pct(scores.tail), scores.ns
                    );
                }
            }
        }
    }
}

fn main() {
    eprintln!("NASA Kepler via MAST. USGS Parkfield. G. Schalk, EEG Motor Movement/Imagery Dataset v1.0.0, PhysioNet (2009) https://physionet.org/content/eegmmidb/1.0.0/ under ODC-By https://physionet.org/content/eegmmidb/view-license/1.0.0/");
    println!("domain,fold,split,id,train_ids,len,direction,budget,method,seeds,calls,mean_gap,gap_pct,exact_pct,tail_pct,median_ns,region_feature");
    for (domain, field, n) in [
        ("kepler", "astronomy", 16),
        ("eeg", "neuroscience", 20),
        ("parkfield", "seismology", 17),
    ] {
        let rows = load(field, n);
        for index in 0..4 {
            fold(domain, &rows, &index.to_string(), |i, _| i % 4 == index);
        }
        if domain == "parkfield" {
            // A stricter distribution shift: keep the entire dense array
            // out of training, including every nearby partner station.
            fold(domain, &rows, "array", |_, id| id.starts_with("UPSAR"));
        }
    }
}
