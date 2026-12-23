//! Shared four-fold stars and EEG, held-out US events, and external NZ events.
#[path = "cohort.rs"]
mod cohort;
#[path = "events.rs"]
mod events;

pub const HEADER: &str = "cohort,id,station,len,train_ids,direction,budget,method,seeds,calls,mean_gap,gap_pct,exact_pct,tail_pct,schedule,median_ns";

pub struct Trace {
    pub station: String,
    pub hz: Option<u32>,
    pub values: Vec<f64>,
}

pub struct Group {
    pub cohort: &'static str,
    pub id: String,
    // Groups with no fold are exclusively for external evaluation.
    pub fold: Option<usize>,
    pub traces: Vec<Trace>,
}

fn recordings(name: &'static str, folder: &str, n: usize, hz: Option<u32>) -> Vec<Group> {
    cohort::load(folder, n)
        .into_iter()
        .enumerate()
        .map(|(i, r)| Group {
            cohort: name,
            id: r.id,
            fold: Some(i % 4),
            traces: vec![Trace {
                station: "-".into(),
                hz,
                values: r.values,
            }],
        })
        .collect()
}

fn earthquakes() -> Vec<Group> {
    let mut groups = Vec::new();
    for (cohort, events) in [
        ("us", events::load("events", 16, 41)),
        ("nz", events::load("geonet", 12, 36)),
    ] {
        for (index, (id, rows)) in events.into_iter().enumerate() {
            groups.push(Group {
                cohort,
                id,
                fold: (cohort == "us").then_some(index),
                traces: rows
                    .into_iter()
                    .map(|r| Trace {
                        station: r.station,
                        hz: Some(r.hz),
                        values: r.values,
                    })
                    .collect(),
            });
        }
    }
    groups
}

pub fn load() -> [Vec<Group>; 3] {
    eprintln!("NASA Kepler via MAST. USGS NSMP. GNS Science, GeoNet (2020) https://doi.org/10.21420/X0MD-MV58 under https://creativecommons.org/licenses/by/3.0/nz/. G. Schalk, EEG Motor Movement/Imagery Dataset v1.0.0, PhysioNet (2009) https://physionet.org/content/eegmmidb/1.0.0/ under ODC-By https://physionet.org/content/eegmmidb/view-license/1.0.0/");
    let domains = [
        recordings("kepler", "astronomy", 16, None),
        recordings("eeg", "neuroscience", 20, Some(160)),
        earthquakes(),
    ];
    // A single cohort never mixes irregular and regularly sampled rows.
    for groups in &domains {
        let timed = groups[0].traces[0].hz.is_some();
        assert!(groups
            .iter()
            .flat_map(|g| &g.traces)
            .all(|t| t.hz.is_some() == timed));
    }
    domains
}
