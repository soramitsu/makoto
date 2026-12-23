//! Load one native-value series per ID in source order.
use std::{collections::HashSet, path::Path};

pub struct Recording {
    pub id: String,
    pub values: Vec<f64>,
}

pub fn load(field: &str, expected: usize) -> Vec<Recording> {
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
