use super::*;
use crate::{search, Architecture, Bounds, Config, Objective};
use std::collections::BTreeSet;

const BYTE: Bounds = Bounds { min: 0, max: 255 };

fn check(grid: &[Vec<i64>], cap: usize, f: impl Fn(&[i64]) -> bool) -> Model {
    let mut called = Vec::new();
    let run = probe(grid, cap, |i| {
        called.push(i);
        Ok(vec![i64::from(f(&grid[i]))])
    })
    .unwrap();
    assert_eq!(run.samples.indices, called);
    assert_eq!(called.iter().collect::<BTreeSet<_>>().len(), called.len());
    assert!(called.len() <= cap);
    let examples: Vec<_> = called
        .iter()
        .zip(&run.samples.labels)
        .map(|(&i, y)| Sample {
            x: grid[i].clone(),
            y: y[0],
        })
        .collect();
    let outcome = search(
        &examples,
        &[BYTE, BYTE],
        BYTE,
        Config {
            architecture: Architecture::Geometry,
            objective: Objective::Latency,
            max_error: 0,
        },
    )
    .unwrap();
    let model = outcome.ranked.into_iter().next().unwrap().model;
    for x in grid {
        assert_eq!(model.predict(x, BYTE), Some(i64::from(f(x))), "{x:?}");
    }
    model
}

#[test]
fn diagonal_and_folded_surfaces_use_a_single_learned_coordinate() {
    let grid: Vec<_> = (0..1024).map(|i| vec![i / 32, i % 32]).collect();
    for cutoff in [0, 9, 29, 31, 52, 61] {
        check(&grid, 16, |x| x[0] + x[1] > cutoff);
    }
    let model = check(&grid, 16, |x| (2 * x[0] - x[1]).abs() <= 12);
    let Model::Geometry { coordinates, tree } = &model else {
        panic!()
    };
    assert_eq!(coordinates.len(), 1);
    assert_eq!(coordinates[0].first.weights, [2, -1]);
    assert_eq!(coordinates[0].second.as_ref().unwrap().weights, [-2, 1]);
    assert!(matches!(
        tree,
        Tree::Split {
            feature: 0,
            threshold: 12,
            ..
        }
    ));
    let expr = model
        .emit(&["a".into(), "b".into()], &[BYTE; 2], BYTE, "q")
        .unwrap();
    assert!(expr.statements.contains("if qp0a"));
    assert!(expr.value.contains("qp0 <= 12i64"));
}

#[test]
fn observed_pairs_supply_directions_absent_from_the_seed_set() {
    let grid: Vec<_> = (0..1024).map(|i| vec![i / 32, i % 32]).collect();
    let normal = vec![5, -3];
    assert!(directions(2).iter().all(|c| c.first.weights != normal));
    let model = check(&grid, 24, |x| 5 * x[0] - 3 * x[1] > 50);
    let Model::Geometry { coordinates, .. } = model else {
        panic!()
    };
    assert_eq!(coordinates[0].first.weights, normal);
}

#[test]
fn folded_direction_can_be_inferred_with_either_class_first() {
    let grid: Vec<_> = (0..1024).map(|i| vec![i / 32, i % 32]).collect();
    for invert in [false, true] {
        let model = check(&grid, 24, |x| ((7 * x[0] - 4 * x[1]).abs() > 29) ^ invert);
        let Model::Geometry { coordinates, .. } = model else {
            panic!()
        };
        assert_eq!(coordinates.len(), 1);
        assert_eq!(coordinates[0].first.weights, [7, -4]);
        assert_eq!(coordinates[0].second.as_ref().unwrap().weights, [-7, 4]);
    }
    let outside = [&[-4, 0][..], &[4, 0]];
    let inside = [&[0, 0][..], &[1, 0]];
    let s = Separator::fit(1, 0, true, &outside, &inside).unwrap();
    assert_eq!((s.first, s.second), (4, 1));
}

#[test]
fn exact_normal_constraints_match_brute_force_on_signed_data() {
    let low = [&[-9, 1][..], &[4, 6], &[-2, -2]];
    let high = [&[9, -4][..], &[2, -1], &[5, 2]];
    let found = normals(&low, &high);
    assert!(!found.is_empty());
    for a in -64i64..=64 {
        for b in -64i64..=64 {
            let primitive = (2..=64).all(|k| a % k != 0 || b % k != 0);
            let feasible = high.iter().all(|u| {
                low.iter()
                    .all(|v| a * (u[0] - v[0]) + b * (u[1] - v[1]) > 0)
            });
            assert_eq!(found.binary_search(&(a, b)).is_ok(), primitive && feasible);
        }
    }
}

#[test]
fn interpolation_keeps_the_prefix_without_querying_twice() {
    let rows: Vec<_> = (0..32).map(|x| vec![x, x]).collect();
    let mut ids = BTreeSet::new();
    let trace = probe(&rows, 16, |i| {
        assert!(ids.insert(i));
        Ok(vec![i as i64, 0])
    })
    .unwrap();
    assert_eq!(trace.stop, "interpolation");
    assert_eq!(ids.len(), 16);
    for (&index, y) in trace.samples.indices.iter().zip(trace.samples.labels) {
        assert_eq!(y, [index as i64, 0]);
    }
    let repeated = vec![vec![0]; 8];
    assert_eq!(
        probe(&repeated, 8, |i| Ok(vec![i as i64]))
            .unwrap()
            .samples
            .indices
            .len(),
        8
    );
}

#[test]
fn bounds_cover_both_branches_and_invalid_columns_cannot_emit() {
    let mut model = Model::Geometry {
        coordinates: vec![Coordinate {
            first: form(1, &[(0, 1)]),
            second: Some(form(1, &[(0, i64::MAX)])),
        }],
        tree: Tree::Split {
            feature: 0,
            threshold: 5,
            left: Box::new(Tree::Leaf(0)),
            right: Box::new(Tree::Leaf(1)),
        },
    };
    assert_eq!(model.predict(&[0], BYTE), Some(0));
    assert_eq!(model.predict(&[255], BYTE), None);
    assert!(model.emit(&["a".into()], &[BYTE], BYTE, "q").is_none());
    if let Model::Geometry { coordinates, .. } = &mut model {
        coordinates.clear();
    }
    assert!(model.predict(&[0], BYTE).is_none());
    assert!(model.emit(&["a".into()], &[BYTE], BYTE, "q").is_none());
    assert!(probe(&[vec![0], vec![i64::MAX]], 2, |_| panic!()).is_err());
}

#[test]
fn a_hidden_exception_can_survive_agreement() {
    let rows: Vec<_> = (0..256).map(|i| vec![i]).collect();
    let reference = probe(&rows, 32, |i| Ok(vec![i64::from(i > 87)])).unwrap();
    assert_eq!(reference.stop, "agreement");
    assert!(reference.samples.labels.len() <= 10);
    let skipped = (0..256)
        .find(|i| !reference.samples.indices.contains(i))
        .unwrap();
    let different = probe(&rows, 32, |i| {
        Ok(vec![i64::from((i > 87) ^ (i == skipped))])
    })
    .unwrap();
    assert_eq!(different.samples, reference.samples);
}
