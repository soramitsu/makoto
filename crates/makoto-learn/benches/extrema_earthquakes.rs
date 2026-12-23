//! Leave one earthquake out across USGS recordings, then transfer the
//! full USGS fit to GeoNet. See docs/learn-extrema-earthquakes.md.
use makoto_learn::extrema::{
    series::multiscale::{Model, TrainingGroup},
    Direction,
};
use std::{collections::BTreeMap, fmt::Write, thread};

#[path = "extrema_transfer/score.rs"]
mod score;
#[path = "extrema_transfer/search.rs"]
mod search;
use score::{Reference, Scores, SEEDS};
use search::{Search, METHODS};

#[path = "extrema_transfer/events.rs"]
mod events;
use events::{load, Events, Trace};

// Training seeds are disjoint from the matched 0..101 evaluation seeds.
fn measure(rows: &[Trace], direction: Direction, budget: usize) -> TrainingGroup {
    let seeds: Vec<_> = (1000..if cfg!(debug_assertions) { 1002 } else { 1024 }).collect();
    let records: Vec<_> = rows.iter().map(|r| (r.hz, r.values.as_slice())).collect();
    TrainingGroup::measure(direction, budget, &records, &seeds).unwrap()
}

struct Fit {
    ids: String,
    original: Search,
    tuned: Model,
    multiscale: Model,
}

impl Fit {
    fn train(
        us: &Events,
        losses: &BTreeMap<&str, TrainingGroup>,
        held: Option<&str>,
        direction: Direction,
    ) -> Self {
        // Exactly the same event list selects eligible loss tables and
        // complete recordings for the existing region/lag models.
        let ids: Vec<_> = us
            .keys()
            .map(String::as_str)
            .filter(|&id| Some(id) != held)
            .collect();
        let groups: Vec<_> = ids.iter().map(|id| &losses[id]).collect();
        let traces: Vec<_> = ids
            .iter()
            .flat_map(|&id| &us[id])
            .map(|r| r.values.as_slice())
            .collect();
        Self {
            ids: ids.join("|"),
            original: Search::fit(direction, &traces),
            tuned: Model::fit_refined(&groups).unwrap(),
            multiscale: Model::fit(&groups).unwrap(),
        }
    }

    fn evaluate(
        &self,
        out: &mut String,
        split: &str,
        event: &str,
        rows: &[Trace],
        direction: Direction,
        budget: usize,
    ) {
        assert!(!self.ids.split('|').any(|id| id == event));
        for row in rows {
            let len = row.values.len();
            let reference = Reference::new(&row.values, direction);
            let mut emit = |name: &str, schedule: &str, s: Scores| {
                writeln!(out, "{split},{event},{},{},{len},{},{direction:?},{budget},{name},{SEEDS},{budget},{:.12},{:.12},{:.9},{:.9},{schedule},{}",
                    row.station, row.hz, self.ids, s.gap, s.gap_pct, s.exact, s.tail, s.ns).unwrap();
            };
            for method in METHODS {
                let scores = reference.evaluate(budget, |seed, read| {
                    self.original.probe(method, len, budget, seed, read);
                });
                let name = format!("{method:?}").to_lowercase();
                let feature = match method {
                    search::Method::Region
                    | search::Method::Combined
                    | search::Method::Tiebreak => format!("{:?}", self.original.region_feature()),
                    _ => "-".to_string(),
                };
                emit(&name, &feature, scores);
            }
            for (name, model) in [
                ("tuned", self.tuned),
                ("fixed", Model::fixed(direction, budget).unwrap()),
                ("multiscale", self.multiscale),
            ] {
                let scores = reference.evaluate(budget, |seed, read| {
                    let report = model
                        .search(len, row.hz, Some(seed), |i| Ok(((), read(i))))
                        .unwrap();
                    assert_eq!(report.calls, budget);
                });
                let schedule = format!("{}/8-{}ms", model.pilot_eighths(), model.start_ms());
                emit(name, &schedule, scores);
            }
        }
    }
}

fn compare(us: &Events, nz: &Events, direction: Direction, budget: usize) -> String {
    // These tables are independent. A fold never sees the omitted event's losses.
    let losses: BTreeMap<_, _> = us
        .iter()
        .map(|(id, rows)| (id.as_str(), measure(rows, direction, budget)))
        .collect();
    let mut out = String::new();
    for (event, rows) in us {
        let fit = Fit::train(us, &losses, Some(event), direction);
        fit.evaluate(&mut out, "us", event, rows, direction, budget);
    }
    let frozen = Fit::train(us, &losses, None, direction);
    for (event, rows) in nz {
        frozen.evaluate(&mut out, "nz", event, rows, direction, budget);
    }
    out
}

fn main() {
    eprintln!("USGS National Strong-Motion Project. GNS Science, GeoNet (2020), https://doi.org/10.21420/X0MD-MV58 under https://creativecommons.org/licenses/by/3.0/nz/");
    let us = &load("events", 16, 41);
    let nz = &load("geonet", 12, 36);
    assert!(nz.keys().all(|id| !us.contains_key(id)));
    println!("split,event,station,hz,len,train_events,direction,budget,method,seeds,calls,mean_gap,gap_pct,exact_pct,tail_pct,schedule,median_ns");
    thread::scope(|scope| {
        let mut jobs = Vec::new();
        for direction in [Direction::Max, Direction::Min] {
            for budget in [64, 256, 512] {
                jobs.push(scope.spawn(move || compare(us, nz, direction, budget)));
            }
        }
        for job in jobs {
            print!("{}", job.join().unwrap());
        }
    });
}
