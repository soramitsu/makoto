use crate::extrema::{Claim, Direction, Policy, RegionModel, StopReason, Target};

#[test]
fn expected_gains_match_exhaustive_draws_with_ties() {
    // With two draws, both allocations pick one from each stratum.
    let left = [0, 7, 7];
    let right = [1, 4, 9, 12];
    let histogram = |values: &[usize]| {
        let mut h = [0; 257];
        for &v in values {
            h[v] += 1;
        }
        h
    };
    let mut stratified = 0;
    let mut uniform = 0;
    for &a in &left {
        for &b in &right {
            stratified += a.max(b);
        }
    }
    let all = [left.as_slice(), right.as_slice()].concat();
    for (i, &a) in all.iter().enumerate() {
        for &b in &all[..i] {
            uniform += a.max(b);
        }
    }
    let expected = stratified as f64 / 12.0 - uniform as f64 / 21.0;
    for gain in super::gains(&histogram(&left), &histogram(&right), 2) {
        assert!((gain - expected).abs() < 1e-12);
    }
}

fn periodic(len: usize, extreme: u16) -> Vec<u16> {
    (0..len)
        .map(|t| if t % 16 == 7 { extreme } else { 128 })
        .collect()
}

#[test]
fn fixed_coordinate_learns_only_the_requested_partition() {
    use crate::extrema::RegionFeature::Phase;
    let signal = periodic(1024, 56);
    let train: &[&[u16]] = &[&signal, &signal];
    let fixed = RegionModel::fit_feature(Direction::Min, train, Phase(16)).unwrap();
    assert_eq!(fixed.feature(), Phase(16));
    assert!(fixed.prefers(7, 512) && fixed.prefers(23, 512));
    assert_eq!(fixed.preferred_calls(512, 64), 32);
    assert!(RegionModel::fit_feature(Direction::Max, train, Phase(0)).is_err());
    assert!(RegionModel::fit_feature(Direction::Max, train, Phase(usize::MAX)).is_err());
}

#[test]
fn selects_the_stronger_allocation_and_reports_worst_recording_gain() {
    // One phase in sixteen carries the entire signal. Four draws from
    // the preferred quarter beat three. The other stratum has no hits.
    let miss = |n: usize, hits: usize, draws: usize| {
        (0..draws)
            .map(|i| (n - hits - i) as f64 / (n - i) as f64)
            .product::<f64>()
    };
    let gain = |n| 72.0 * (miss(n, n / 16, 8) - miss(n / 4, n / 16, 4));
    let worst = gain(1024).min(gain(2048));
    for (dir, extreme) in [(Direction::Max, 200), (Direction::Min, 56)] {
        let rows = [periodic(1024, extreme), periodic(2048, extreme)];
        let plan = RegionModel::fit_for_budget(dir, &[&rows[0], &rows[1]], 8).unwrap();
        assert!((plan.validation_gain() - worst).abs() < 1e-10);
        let model = plan.model().unwrap();
        let held = periodic(4096, extreme);
        let mut times = Vec::new();
        let report = plan
            .search(held.len(), Some(42), |t| {
                times.push(t);
                Ok(held[t])
            })
            .unwrap();
        assert_eq!((report.calls, report.uniform_calls), (8, 0));
        assert_eq!(report.claim, Claim::Empirical);
        assert_eq!(report.seed, Some(42));
        assert_eq!(
            times
                .iter()
                .filter(|&&t| model.prefers(t, held.len()))
                .count(),
            4
        );
        assert_eq!(
            report,
            plan.search(held.len(), report.seed, |t| Ok(held[t]))
                .unwrap()
        );
    }
}

#[test]
fn a_flat_validation_row_forces_the_same_probes_as_uniform_search() {
    let signal = periodic(1024, 200);
    let flat = [128; 1024];
    // A flat row cannot improve, even when two other rows agree.
    let plan = RegionModel::fit_for_budget(Direction::Max, &[&signal, &signal, &flat], 8).unwrap();
    assert!(plan.model().is_none());
    assert_eq!(plan.validation_gain(), 0.0);
    let mut policy = Policy::new(Direction::Max, 8, Target::Best);
    policy.seed = Some(99);
    let mut expected = Vec::new();
    let uniform = policy
        .search(101, |t| {
            expected.push(t);
            Ok(t as u16)
        })
        .unwrap();
    let mut actual = Vec::new();
    let result = plan
        .search(101, policy.seed, |t| {
            actual.push(t);
            Ok(t as u16)
        })
        .unwrap();
    assert_eq!(actual, expected);
    assert_eq!(result, uniform);
}

#[test]
fn shorter_recordings_exhaust_and_full_training_scans_cannot_gain() {
    let signal = periodic(1024, 56);
    let train: &[&[u16]] = &[&signal, &signal];
    for budget in [8, 1024] {
        let plan = RegionModel::fit_for_budget(Direction::Min, train, budget).unwrap();
        assert_eq!(plan.model().is_some(), budget == 8);
        let mut seen = [false; 5];
        let report = plan
            .search(5, Some(11), |t| {
                assert!(!std::mem::replace(&mut seen[t], true));
                Ok(90 + t as u16)
            })
            .unwrap();
        assert_eq!(report.calls, 5);
        assert_eq!(report.best.time, 0);
        assert_eq!(report.stop, StopReason::Exhausted);
        assert_eq!(report.claim, Claim::Deterministic { gap: 0 });
    }
}

#[test]
fn invalid_training_budgets_and_measurements_are_rejected() {
    let fit = |rows: &[&[u16]], budget| RegionModel::fit_for_budget(Direction::Max, rows, budget);
    assert!(fit(&[&[1], &[2]], 0).is_err());
    assert!(fit(&[&[1]], 1).is_err());
    assert!(fit(&[&[], &[1]], 1).is_err());
    assert!(fit(&[&[1], &[257]], 1).is_err());
    let signal = periodic(1024, 200);
    let plan = fit(&[&signal, &signal], 8).unwrap();
    assert!(plan.search(0, None, |_| panic!()).is_err());
    assert!(plan.search(100, None, |_| Ok(257)).is_err());
    assert_eq!(
        plan.search(100, None, |_| Err("read".into())).unwrap_err(),
        "read"
    );
}
