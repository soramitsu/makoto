use super::{Claim, Direction::*, Goal, Plan, StopReason, Strategy::*, Value};
use std::collections::HashSet;

#[test]
fn big_endian_values_compare_every_bit_and_keep_the_first_measured_tie() {
    let mut many = [0xff; 32];
    many[0] = 0x7f;
    let mut high = [0; 32];
    high[0] = 0x80;
    let mut higher = high;
    higher[31] = 1;
    let readings = [many, high, higher, higher];

    let mut plan = Plan::new(Max, readings.len(), Goal::Best);
    plan.strategy = Sequential;
    let report = plan
        .search(readings.len(), |i| Ok((i, readings[i])))
        .unwrap();
    assert_eq!(report.best.index, 2);
    assert_eq!(report.best.record, 2);
    assert_eq!(report.best.value, higher);
    assert_eq!(report.claim, Claim::Deterministic { gap: 0 });

    plan.goal = Goal::Threshold(higher);
    let hit = plan.search_by(&readings, |&v| v).unwrap();
    assert_eq!((hit.calls, hit.stop), (3, StopReason::ThresholdReached));
    assert_eq!(super::fit_threshold(Max, &readings, 1, 0.5), Ok(higher));

    plan.goal = Goal::Best;
    plan.direction = Min;
    assert_eq!(plan.search_by(&readings, |&v| v).unwrap().best.value, many);
}

#[test]
fn adjacent_large_integers_remain_distinguishable() {
    let mut low = Plan::new(Min, 3, Goal::Threshold(i128::MIN));
    low.strategy = Sequential;
    let signed = [i128::MIN + 1, i128::MIN, i128::MAX];
    let report = low.search_by(&signed, |&x| x).unwrap();
    assert_eq!((report.calls, report.best.value), (2, i128::MIN));

    let mut high = Plan::new(Max, 3, Goal::Best);
    high.strategy = Sequential;
    let unsigned = [u128::MAX - 1, u128::MAX, 0];
    let report = high.search_by(&unsigned, |&x| x).unwrap();
    assert_eq!((report.calls, report.best.value), (3, u128::MAX));
}

#[test]
fn float_keys_match_numeric_order_including_subnormals_and_signed_zero() {
    fn check<V: Value + PartialOrd>(values: &[V]) {
        for &x in values {
            for &y in values {
                let order = x.key().unwrap().cmp(&y.key().unwrap());
                assert_eq!(Some(order), x.partial_cmp(&y));
            }
        }
    }
    check(&[
        -f32::MAX,
        -1.0,
        (-1f32).next_up(),
        -f32::from_bits(1),
        -0.0,
        0.0,
        f32::from_bits(1),
        1.0,
        1f32.next_up(),
        f32::MAX,
    ]);
    check(&[
        -f64::MAX,
        -1.0,
        (-1f64).next_up(),
        -f64::from_bits(1),
        -0.0,
        0.0,
        f64::from_bits(1),
        1.0,
        1f64.next_up(),
        f64::MAX,
    ]);

    for direction in [Min, Max] {
        let mut plan = Plan::new(direction, 2, Goal::Best);
        plan.strategy = Sequential;
        let report = plan.search_by(&[-0.0f64, 0.0], |&x| x).unwrap();
        assert_eq!(report.best.index, 0);
        assert!(report.best.value.is_sign_negative());
    }
}

#[test]
fn nonfinite_thresholds_fail_before_reads_and_bad_values_abort_immediately() {
    fn reject<V: Value>(good: V, bad: V) {
        let mut plan = Plan::new(Min, 3, Goal::Threshold(bad));
        assert!(plan.search::<()>(3, |_| panic!("unexpected read")).is_err());
        plan.goal = Goal::Best;
        plan.strategy = Sequential;
        let result = plan.search(3, |i| match i {
            0 => Ok(((), good)),
            1 => Ok(((), bad)),
            _ => panic!("continued after invalid value"),
        });
        assert!(result.is_err());
    }
    for bad in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
        reject(0.0, bad);
        reject(0.0, bad as f32);
    }
}

#[test]
fn retains_the_original_borrowed_or_owned_record_on_irregular_rows() {
    #[derive(Clone, Copy)]
    struct Voltage(i32);
    impl Value for Voltage {
        type Key = i32;
        fn key(self) -> Option<i32> {
            Some(self.0)
        }
    }
    let rows = [(3, [11, 9]), (7, [40, -2]), (991, [-8, 3])];
    let mut plan = Plan::new(Min, rows.len(), Goal::Best);
    plan.strategy = Sequential;
    let borrowed = plan
        .search_by(&rows, |(_, channels)| Voltage(channels[1]))
        .unwrap();
    assert!(std::ptr::eq(borrowed.best.record, &rows[1]));
    let owned = plan
        .search(rows.len(), |i| {
            let (time, channels) = rows[i];
            Ok((format!("time={time}"), Voltage(channels[1])))
        })
        .unwrap();
    assert_eq!(owned.best.record, "time=7");
    assert_eq!(owned.best.value.0, -2);
}

#[test]
fn all_strategies_match_an_independent_scan_and_stop_at_the_first_equal_threshold() {
    // Neither zero nor 256 is a physical limit for a generic series.
    let rows = [0, 256, -500, 500, 0, -500, 500, 24, -6];
    for strategy in [
        Sequential,
        Uniform,
        Stratified,
        Refined { uniform_budget: 2 },
    ] {
        for direction in [Min, Max] {
            for budget in [1, 5, usize::MAX] {
                let mut plan = Plan::new(direction, budget, Goal::Best);
                plan.strategy = strategy;
                plan.seed = Some(42);
                let mut order = Vec::new();
                let report = plan
                    .search(rows.len(), |i| {
                        order.push(i);
                        Ok((i, rows[i]))
                    })
                    .unwrap();
                let score = |i: usize| if direction == Min { rows[i] } else { -rows[i] };
                let first = order.iter().copied().min_by_key(|&i| score(i)).unwrap();
                assert_eq!(report.calls, budget.min(rows.len()));
                assert_eq!(report.calls, order.iter().collect::<HashSet<_>>().len());
                assert_eq!(report.best.index, first);
                assert_eq!(report.best.value, rows[first]);
                if report.calls == rows.len() {
                    assert_eq!(report.stop, StopReason::Exhausted);
                    assert_eq!(report.claim, Claim::Deterministic { gap: 0 });
                } else {
                    assert_eq!(report.claim, Claim::Empirical);
                }

                plan.goal = Goal::Threshold(rows[first]);
                let hit = plan.search_by(&rows, |&x| x).unwrap();
                assert_eq!(hit.threshold_hit, Some(true));
                assert_eq!(hit.best.index, first);
                assert_eq!(order[hit.calls - 1], first);
                if hit.calls < rows.len() {
                    assert_eq!(hit.stop, StopReason::ThresholdReached);
                }
            }
        }
    }
}

#[test]
fn stratified_draws_replay_one_per_block_without_length_sized_storage() {
    for len in [37, usize::MAX] {
        let mut plan = Plan::new(Max, 13, Goal::Best);
        plan.strategy = Stratified;
        let mut trace = Vec::new();
        let report = plan
            .search(len, |i| {
                trace.push(i);
                Ok(((), i))
            })
            .unwrap();
        assert_eq!(trace.len(), plan.budget);
        assert_eq!(report.uniform_calls, 0);
        assert!(report.seed.is_some());
        for (block, &i) in trace.iter().enumerate() {
            let edge = |b: usize| (b as u128 * len as u128 / plan.budget as u128) as usize;
            assert!((edge(block)..edge(block + 1)).contains(&i));
        }
        plan.seed = report.seed;
        let mut expected = trace.into_iter();
        let replay = plan
            .search(len, |i| {
                assert_eq!(Some(i), expected.next());
                Ok(((), i))
            })
            .unwrap();
        assert_eq!(report, replay);
    }
}

#[test]
fn only_a_uniform_prefix_can_support_a_rank_claim() {
    let mut plan = Plan::<i64>::new(
        Max,
        12,
        Goal::Rank {
            fraction: 0.5,
            confidence: 0.9,
        },
    );
    for strategy in [Sequential, Stratified, Refined { uniform_budget: 0 }] {
        plan.strategy = strategy;
        assert!(plan
            .search::<()>(100, |_| panic!("unexpected read"))
            .is_err());
    }
    plan.strategy = Refined { uniform_budget: 2 };
    let result = plan.search_by(&[-7; 100], |&x| x).unwrap();
    assert_eq!((result.uniform_calls, result.calls), (2, 12));
    assert_eq!(
        result.claim,
        Claim::Sampling {
            fraction: 0.5,
            confidence: 0.75
        }
    );
}

#[test]
fn unbinned_thresholds_agree_with_count_calibration_and_preserve_precision() {
    use super::fit_threshold;
    use crate::extrema::{calibrate, histogram};

    let counts = [0u16, 0, 9, 20, 20, 50, 123, 256];
    let bins = histogram(counts.len(), |i| Ok(counts[i])).unwrap();
    for direction in [Min, Max] {
        for cap in 1..=counts.len() + 1 {
            for p in [0.01, 0.5, 0.8, 0.95, 1.0] {
                let expected = calibrate(direction, &[bins], cap, p).unwrap().threshold;
                assert_eq!(fit_threshold(direction, &counts, cap, p), Ok(expected));
            }
        }
    }
    let values = [-1.0, -1f64.next_up(), -8.25];
    assert_eq!(fit_threshold(Min, &values, 1, 0.5), Ok(values[1]));
    assert!(fit_threshold(Min, &[f64::NAN], 1, 0.9).is_err());
    assert!(fit_threshold(Max, &[1], 0, 0.9).is_err());
    assert!(fit_threshold(Max, &[1], 1, 1.1).is_err());
    assert!(fit_threshold::<i32>(Max, &[], 1, 0.5).is_err());
}
