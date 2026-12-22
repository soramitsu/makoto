//! Load station traces grouped by earthquake.
use std::{collections::BTreeMap, path::Path};

pub struct Trace {
    pub station: String,
    pub hz: u32,
    pub values: Vec<f64>,
}

pub type Events = BTreeMap<String, Vec<Trace>>;

pub fn load(folder: &str, expected_events: usize, stations: usize) -> Events {
    let file = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("examples/extrema/data/seismology")
        .join(folder)
        .join("series.csv");
    let mut events = Events::new();
    for row in std::fs::read_to_string(file).unwrap().lines() {
        let mut fields = row.split(',');
        let event = fields.next().unwrap();
        let station = fields.next().unwrap();
        let hz = fields.next().unwrap().parse().unwrap();
        let values: Vec<f64> = fields.map(|v| v.parse().unwrap()).collect();
        let traces = events.entry(event.to_owned()).or_default();
        assert!(!event.is_empty() && !station.is_empty() && hz > 0);
        assert!(traces.iter().all(|r| r.station != station));
        assert!(values.len() > 512 && values.iter().all(|v| v.is_finite() && *v >= 0.0));
        traces.push(Trace {
            station: station.to_owned(),
            hz,
            values,
        });
    }
    assert_eq!(events.len(), expected_events);
    assert_eq!(events.values().map(Vec::len).sum::<usize>(), stations);
    events
}
