use super::*;

#[test]
fn queries_only_the_prefix_it_reports() {
    let pool: Vec<_> = (0..256).map(|x| vec![x]).collect();
    let run = |cut, budget| {
        let mut calls = vec![];
        let trace = probe(&pool, budget, |i| {
            calls.push(i);
            Ok(vec![i64::from(i >= cut)])
        })
        .unwrap();
        assert_eq!(calls, trace.indices);
        trace.indices
    };
    let left = run(60, 16);
    let right = run(200, 16);
    assert_eq!(left[..3], right[..3]);
    assert!(left[3] < left[2] && right[3] > right[2]);
    assert_eq!(run(60, 7), left[..7]);
    assert_eq!(run(60, 16), left);
    // No prefix can find every isolated exception. An unseen spike has
    // exactly the same transcript as a constant teacher.
    let constant = run(256, 16);
    let spike = (0..256).find(|i| !constant.contains(i)).unwrap();
    assert_eq!(
        probe(&pool, 16, |i| Ok(vec![i64::from(i == spike)]))
            .unwrap()
            .indices,
        constant
    );
}

#[test]
fn one_path_serves_every_output_and_reweights_irrelevant_axes() {
    let grid: Vec<_> = (0..256).map(|x| vec![x / 16, x % 16, 3]).collect();
    let trace = probe(&grid, 32, |i| Ok(vec![-7, grid[i][1]])).unwrap();
    assert_eq!(trace.views.len(), 4);
    let weight = |j| {
        trace
            .views
            .iter()
            .find(|(g, _)| *g == Geometry::Axis(j))
            .unwrap()
            .1
    };
    assert!(weight(1) > weight(0));
    assert!((trace.views.iter().map(|v| v.1).sum::<f64>() - 1.).abs() < 1e-12);
    for (&i, y) in trace.indices.iter().zip(trace.labels) {
        assert_eq!(y, [-7, grid[i][1]]);
    }
}

#[test]
fn observations_identify_an_oblique_direction() {
    let grid = vec![vec![0, 0], vec![0, 1], vec![1, 0], vec![1, 1]];
    let trace = probe(&grid, 4, |i| Ok(vec![grid[i][0] - grid[i][1]])).unwrap();
    assert!(trace
        .views
        .iter()
        .any(|(v, _)| matches!(v, Geometry::Projection(w)
        if w[0] > 0. && w[0] == -w[1])));
}

#[test]
fn coincident_features_still_have_distinct_positions() {
    let pool = vec![vec![3, 3]; 8];
    let trace = probe(&pool, 8, |i| Ok(vec![i as i64])).unwrap();
    assert_eq!(trace.indices, (0..8).collect::<Vec<_>>());
    assert_eq!(trace.views, [(Geometry::Joint, 1.)]);
}

#[test]
fn rejects_bad_inputs_and_stops_on_oracle_failure() {
    let pool = vec![vec![-1], vec![0], vec![1]];
    for invalid in [&[][..], &[vec![], vec![]], &[vec![0], vec![0, 1]]] {
        assert!(probe(invalid, 2, |_| panic!()).is_err());
    }
    for n in [0, 1, 4, 257] {
        assert!(probe(&pool, n, |_| panic!()).is_err());
    }
    let mut calls = 0;
    assert!(probe(&pool, 3, |_| {
        calls += 1;
        Ok(vec![0; calls])
    })
    .is_err());
    assert_eq!(calls, 2);
    assert_eq!(probe(&pool, 3, |_| Err("stop".into())).unwrap_err(), "stop");
}
