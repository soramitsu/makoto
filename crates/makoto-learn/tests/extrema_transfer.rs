//! Fairness checks for the offline cross-recording benchmark.
#[path = "../benches/extrema_transfer/search.rs"]
mod search;

use makoto_learn::extrema::Direction;
use search::{Method, Search, METHODS};
use std::collections::HashSet;

fn recording(n: usize, offset: usize) -> Vec<f64> {
    // Tied readings, negative values and variable lengths.
    (0..n)
        .map(|i| ((i * i + offset * i) % 113) as f64 - 45.5)
        .collect()
}

fn trace(model: &Search, method: Method, values: &[f64], budget: usize) -> Vec<usize> {
    let mut reads = Vec::new();
    model.probe(method, values.len(), budget, 37, |i| {
        reads.push(i);
        values[i]
    });
    assert_eq!(reads.len(), budget);
    assert_eq!(reads.iter().collect::<HashSet<_>>().len(), budget);
    reads
}

#[test]
fn every_pilot_is_charged_once_and_matches_its_baseline() {
    let test = recording(2049, 19);
    for direction in [Direction::Min, Direction::Max] {
        let model = Search::fit(direction, &[&recording(1025, 1), &recording(1371, 5)]);
        for budget in [64, 256, 512] {
            let pilot = budget * 3 / 4;
            let uniform = trace(&model, Method::Uniform, &test, pilot);
            for method in [Method::Refined, Method::Lag, Method::Tiebreak] {
                assert_eq!(trace(&model, method, &test, budget)[..pilot], uniform);
            }
            assert_eq!(
                trace(&model, Method::Combined, &test, budget)[..pilot],
                trace(&model, Method::Region, &test, pilot)
            );
        }
    }
}

#[test]
fn changing_units_and_unobserved_extremes_preserves_probe_order() {
    let a = recording(1127, 9);
    let b = recording(1359, 16);
    let test = recording(2029, 11);
    let scale = |x: &[f64], factor: f64| x.iter().map(|v| v * factor + 0.125).collect::<Vec<_>>();
    for direction in [Direction::Min, Direction::Max] {
        let model = Search::fit(direction, &[&a, &b]);
        let scaled = Search::fit(direction, &[&scale(&a, 1024.0), &scale(&b, 0.25)]);
        assert_eq!(model.region_feature(), scaled.region_feature());
        for method in METHODS {
            let original = trace(&model, method, &test, 64);
            let mut changed = scale(&test, 4.0);
            for (i, sample) in changed.iter_mut().enumerate() {
                if !original.contains(&i) {
                    *sample = if i % 2 == 0 { 1e20 } else { -1e20 };
                }
            }
            assert_eq!(trace(&scaled, method, &changed, 64), original);
        }
    }
}
