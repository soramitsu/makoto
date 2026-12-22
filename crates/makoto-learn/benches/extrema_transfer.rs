//! Grouped generalization benchmark. See docs/learn-extrema-transfer.md.
//! Output is one CSV row per recording, fit, direction, cap and method.
use makoto_learn::extrema::Direction;

#[path = "extrema_transfer/cohort.rs"]
mod cohort;
use cohort::{load, Recording};

#[path = "extrema_transfer/search.rs"]
mod search;
use search::{Search, METHODS};

#[path = "extrema_transfer/score.rs"]
mod score;
use score::{Reference, SEEDS};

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
            let reference = Reference::new(&row.values, direction);
            for budget in [64, 256, 512] {
                for method in METHODS {
                    let scores = reference.evaluate(budget, |seed, read| {
                        model.probe(method, len, budget, seed, read);
                    });
                    let method = format!("{method:?}").to_lowercase();
                    println!(
                        "{domain},{name},{split},{id},{ids},{len},{direction:?},{budget},{method},{SEEDS},{budget},{:.12},{:.12},{:.9},{:.9},{},{feature:?}",
                        scores.gap, scores.gap_pct, scores.exact, scores.tail, scores.ns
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
