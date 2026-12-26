use super::*;
use crate::Bounds;

fn binary(f: impl Fn(&[i64]) -> i64) -> Vec<Sample> {
    (0..64)
        .map(|bits| {
            let x: Vec<_> = (0..6).map(|j| (bits >> j) & 1).collect();
            Sample { y: f(&x), x }
        })
        .collect()
}

fn exact(model: &Model, rows: &[Sample]) -> bool {
    let output = Bounds {
        min: i64::MIN,
        max: i64::MAX,
    };
    rows.iter()
        .all(|s| model.predict(&s.x, output) == Some(s.y))
}

#[test]
fn half_steps_survive_quantization_and_recover_unseen_combinations() {
    let all = binary(|x| x.iter().sum());
    let even: Vec<_> = all.iter().filter(|s| s.y % 2 == 0).cloned().collect();
    let models = path(&even, 1, &[2, 4, 8]);
    for (model, expected) in models.iter().zip([2, 4, 6]) {
        let Some(Model::Boosted { trees, .. }) = model else {
            panic!()
        };
        assert_eq!(trees.len(), expected);
        assert!(trees.iter().all(|t| t.depth() == 1));
        assert_eq!(exact(model.as_ref().unwrap(), &all), expected == 6);
    }
    // The smaller budgets are independent of subsequent refits.
    assert_eq!(models[..2], path(&even, 1, &[2, 4]));
}

#[test]
fn disjoint_signed_interactions_need_depth_two() {
    let rows = binary(|x| 6 + 2 * x[0] * x[1] - 5 * x[2] * x[3] + 7 * x[4] * x[5]);
    let stumps = path(&rows, 1, &[8]);
    assert!(!exact(stumps[0].as_ref().unwrap(), &rows));
    let models = path(&rows, 2, &[2, 4, 8]);
    assert!(!exact(models[0].as_ref().unwrap(), &rows));
    assert!(exact(models[1].as_ref().unwrap(), &rows));
    assert_eq!(models[1], models[2]);
    let Some(Model::Boosted { bias, trees }) = &models[1] else {
        panic!()
    };
    assert_eq!(*bias, 6);
    assert_eq!(trees.len(), 3);
    assert!(trees.iter().all(|t| t.depth() == 2));
}

#[test]
fn refitting_removes_bias_from_correlated_inputs() {
    // x0 and x1 usually coincide. Fitting x0 alone overestimates the
    // contrast by 4, so a second stump must also revise the first one.
    let mut rows = Vec::new();
    for x in 0..2 {
        for y in 0..2 {
            for _ in 0..if x == y { 3 } else { 1 } {
                rows.push(Sample {
                    x: vec![x, y],
                    y: 12 * x + 8 * y - 3,
                });
            }
        }
    }
    let model = path(&rows, 1, &[2]);
    assert!(exact(model[0].as_ref().unwrap(), &rows));
    rows.reverse();
    assert_eq!(model, path(&rows, 1, &[2]));
}

#[test]
fn extreme_labels_keep_wide_signed_corrections() {
    let (low, high) = (i64::from(i32::MIN), i64::from(u32::MAX));
    let mut rows = vec![
        Sample {
            x: vec![low],
            y: high
        };
        4096
    ];
    rows[0] = Sample {
        x: vec![high],
        y: low,
    };
    let model = path(&rows, 2, &[8]).pop().unwrap().unwrap();
    assert!(exact(&model, &rows));
    let Model::Boosted { bias, trees } = model else {
        panic!()
    };
    assert_eq!(bias, high);
    assert_eq!(trees.len(), 1);
    assert_eq!(trees[0].predict(&[high]), Some(low - high));
}

#[test]
fn indistinguishable_labels_prune_to_a_minimax_intercept() {
    let rows: Vec<_> = [0, 1]
        .into_iter()
        .flat_map(|x| [-5, 2].map(|y| Sample { x: vec![x], y }))
        .collect();
    assert_eq!(
        path(&rows, 2, &[8]),
        vec![Some(Model::Boosted {
            bias: -2,
            trees: vec![]
        })]
    );
}
