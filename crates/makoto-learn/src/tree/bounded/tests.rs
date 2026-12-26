use super::*;
use crate::{search, Architecture, Bounds, Config, Objective};

const BYTE: Bounds = Bounds { min: 0, max: 255 };

fn row(x: i64, y: i64) -> Sample {
    Sample { x: vec![x], y }
}

fn config(architecture: Architecture, max_error: u32) -> Config {
    Config {
        architecture,
        max_error,
        objective: Objective::Latency,
    }
}

fn leaves(tree: &Tree) -> usize {
    match tree {
        Tree::Leaf(_) => 1,
        Tree::Split { left, right, .. } => leaves(left) + leaves(right),
    }
}

#[test]
fn fewer_tests_than_the_squared_error_split() {
    let rows: Vec<_> = [0, 0, 0, 2, 3, 5]
        .into_iter()
        .enumerate()
        .map(|(x, y)| row(x as i64, y))
        .collect();
    let result = search(&rows, &[BYTE], BYTE, config(Architecture::Tree, 1)).unwrap();
    let best = &result.ranked[0];
    let trial = &result.trials[best.trial];
    assert_eq!(trial.architecture, Architecture::ErrorTree);
    assert_eq!(trial.capacity, 1);
    assert_eq!(trial.score.unwrap().max_error, 1);
    assert_eq!(result.trials[0].score.unwrap().max_error, 2);
    let code = best.model.emit(&["x".into()], &[BYTE], BYTE, "v").unwrap();
    assert_eq!(code.value, "if x <= 3i64 { 1i64 } else { 4i64 }");
}

#[test]
fn minimum_leaf_count_matches_every_small_contiguous_partition() {
    // Independent oracle: enumerate all cuts and all eligible leaf constants.
    for bits in 0..1024 {
        let rows: Vec<_> = (0..5)
            .map(|x| row(x, ((bits >> (2 * x)) & 3) - 1))
            .collect();
        for error in 0..=2 {
            let feasible = |ys: &[Sample]| {
                (-1i64..=2).any(|y| ys.iter().all(|s| s.y.abs_diff(y) <= u64::from(error)))
            };
            let optimum = (0u32..16)
                .filter(|cuts| {
                    let mut start = 0;
                    for end in 1..5 {
                        if cuts & (1 << (end - 1)) != 0 {
                            if !feasible(&rows[start..end]) {
                                return false;
                            }
                            start = end;
                        }
                    }
                    feasible(&rows[start..])
                })
                .map(|cuts| cuts.count_ones() as usize + 1)
                .min()
                .unwrap();
            let tree = fit(&rows, error).unwrap();
            assert_eq!(leaves(&tree), optimum);
            assert!(rows
                .iter()
                .all(|s| tree.predict(&s.x).unwrap().abs_diff(s.y) <= error.into()));
        }
    }
}

#[test]
fn equal_keys_move_together_even_at_signed_and_unsigned_limits() {
    let mut rows = [row(-4, 0), row(4, 2), row(4, 4)];
    let tree = fit(&rows, 1).unwrap();
    assert_eq!(tree.predict(&[-4]), Some(0));
    assert_eq!(tree.predict(&[4]), Some(3));
    rows.reverse();
    assert_eq!(fit(&rows, 1), Some(tree));
    assert!(fit(&rows, 0).is_none());

    let (low, high) = (i64::from(i32::MIN), i64::from(u32::MAX));
    let tied = [row(0, low), row(0, high)];
    assert_eq!(fit(&tied, u32::MAX), Some(Tree::Leaf(1073741823)));
    assert!(fit(&tied, 3221225471).is_none());
    let gap = fit(&[row(low, high), row(high, low)], 0).unwrap();
    assert_eq!(gap.predict(&[1073741823]), Some(high));
    assert_eq!(gap.predict(&[1073741824]), Some(low));
}

#[test]
fn full_refit_recovers_an_exception_outside_the_shuffled_subset() {
    let mut rows: Vec<_> = (0..4097).map(|x| row(x, 0)).collect();
    let (order, _) = crate::general::partition(rows.len());
    rows[order[4096]].y = 1;
    let inputs = [Bounds { min: 0, max: 4096 }];
    for kind in [Architecture::Tree, Architecture::ErrorTree] {
        let result = search(&rows, &inputs, BYTE, config(kind, 0)).unwrap();
        let trial = &result.trials[result.ranked[0].trial];
        assert_eq!(trial.architecture, Architecture::ErrorTree);
        assert_eq!(trial.refit_rows, rows.len());
        assert_eq!(trial.score.unwrap().exact, rows.len());
        assert_eq!(trial.validation.unwrap().exact, result.validation_rows);
        if kind == Architecture::ErrorTree {
            assert_eq!(result.trials.len(), 1);
            assert_eq!(result.refit_rows, rows.len());
        }
    }
}

#[test]
fn lookahead_sees_xor_behind_seven_uninformative_columns() {
    let rows: Vec<_> = (0..512)
        .map(|i| {
            let x: Vec<i64> = (0..9).map(|j| (i >> j) & 1).collect();
            Sample { y: x[7] ^ x[8], x }
        })
        .collect();
    let result = search(&rows, &[BYTE; 9], BYTE, config(Architecture::Tree, 0)).unwrap();
    assert_eq!(result.ranked.len(), 1);
    let trial = &result.trials[result.ranked[0].trial];
    assert_eq!(trial.architecture, Architecture::ErrorTree);
    assert_eq!(trial.capacity, 2);
    assert_eq!(trial.score.unwrap().exact, rows.len());
}

#[test]
fn leaf_and_lookahead_limits_do_not_publish_an_unchecked_fit() {
    let rows: Vec<_> = (0..257).map(|x| row(x, x % 2)).collect();
    assert_eq!(fit(&rows[..256], 0).unwrap().depth(), 8);
    assert!(fit(&rows, 0).is_none());

    // No single column explains the labels, and trying all root thresholds
    // on the irrelevant first column would exceed the lookahead budget.
    let rows: Vec<_> = (0..4096)
        .map(|i| {
            let x = vec![i / 4, (i / 2) % 2, i % 2];
            Sample { y: x[1] ^ x[2], x }
        })
        .collect();
    assert!(fit(&rows, 0).is_none());
    assert_eq!(fit(&rows[..16], 0).unwrap().depth(), 2);
}
