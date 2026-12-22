use super::*;
use crate::extrema::{uniform, Claim, Direction::*};

#[test]
fn batch_matches_single_fits_and_complementing_reverses_direction() {
    let row: [Reading; 512] = std::array::from_fn(|t| [(t % 251) as u8; 32]);
    let inverse = row.map(|x| x.map(|b| !b));
    let training: &[&[Reading]] = &[&row, &row[..400]];
    let budgets = [19, 8];
    let batch = Model::fit_for_budgets(Max, training, &budgets).unwrap();
    let reversed = Model::fit_for_budgets(Min, &[&inverse, &inverse[..400]], &budgets).unwrap();
    assert_eq!(batch.len(), budgets.len());
    assert_eq!(reversed.len(), budgets.len());
    for (i, budget) in budgets.into_iter().enumerate() {
        let single = Model::fit_for_budget(Max, training, budget).unwrap();
        let check = |plan: &TunedPlan, data: &[Reading]| {
            assert_eq!(plan.budget(), budget);
            assert_eq!(plan.pilot_calls(100), single.pilot_calls(100));
            assert_eq!(plan.bonus_eighths(), single.bonus_eighths());
            assert_eq!(plan.score(), single.score());
            let mut times = Vec::new();
            let result = plan
                .search(100, Some(123), |t| {
                    times.push(t);
                    Ok(data[t + 160])
                })
                .unwrap();
            (times, result.best.index)
        };
        let expected = check(&single, &row);
        assert_eq!(check(&batch[i], &row), expected);
        assert_eq!(check(&reversed[i], &inverse), expected);
    }
}

#[test]
fn flat_training_uses_fixed_split_and_replays_exact_measured_winners() {
    let row = [[0; 32]; 128];
    let plan = Model::fit_for_budget(Max, &[&row, &row], 13).unwrap();
    assert_eq!(plan.bonus_eighths(), 2);
    for len in [7usize, 100] {
        let cap = len.min(13);
        let pilot = plan.pilot_calls(len);
        assert_eq!(pilot, cap.div_ceil(2));
        let run = |seed| {
            let mut times = Vec::new();
            let result = plan
                .search(len, seed, |t| {
                    assert!(t < len && !times.contains(&t));
                    times.push(t);
                    // The last two observations win by one bit even at saturation.
                    let mut value = [0xff; 32];
                    if times.len() < cap - 1 {
                        value[31] = 0xfe;
                    }
                    Ok(value)
                })
                .unwrap();
            (result, times)
        };
        let (result, times) = run(None);
        assert_eq!(
            (times.len(), result.calls, result.uniform_calls),
            (cap, cap, pilot)
        );
        assert!(uniform::times(len, result.seed.unwrap())
            .take(pilot)
            .eq(times[..pilot].iter().copied()));
        assert_eq!(
            (result.best.index, result.best.value),
            (times[cap - 2], [0xff; 32])
        );
        let claim = if cap == len {
            Claim::Deterministic { gap: 0 }
        } else {
            Claim::Empirical
        };
        assert_eq!(result.claim, claim);
        assert_eq!(run(result.seed), (result, times));
    }
}

#[test]
fn tuning_requires_nonempty_recordings_and_positive_budgets() {
    let row = [[0; 32]; 16];
    let training: &[&[Reading]] = &[&row, &row];
    assert!(Model::fit_for_budget(Max, &[], 8).is_err());
    assert!(Model::fit_for_budget(Max, &[&row], 8).is_err());
    assert!(Model::fit_for_budget(Max, &[&row, &[]], 8).is_err());
    assert!(Model::fit_for_budget(Max, training, 0).is_err());
    assert!(Model::fit_for_budgets(Max, training, &[]).is_err());
    assert!(Model::fit_for_budgets(Max, training, &[8, 0]).is_err());
}

#[test]
fn recurring_peaks_change_both_settings_only_with_enough_support() {
    let mut row = vec![[0x40; 32]; 2048];
    for (i, x) in row.iter_mut().enumerate() {
        if i % 3 == 0 {
            *x = [0x20; 32];
        }
        if i < 512 && i % 23 == 19 {
            *x = [0xff; 32];
        }
    }
    let plans = Model::fit_for_budgets(Max, &[&row, &row], &[64, 256]).unwrap();
    let [small, large] = plans.as_slice() else {
        panic!()
    };
    assert_eq!(
        (small.pilot_calls(row.len()), small.bonus_eighths()),
        (24, 1)
    );
    assert!(small.score() > 0.);
    // At 256 reads the same lift falls below the required 2B/N margin.
    assert_eq!(
        (large.pilot_calls(row.len()), large.bonus_eighths()),
        (128, 2)
    );
    assert_eq!(large.score(), 0.);
    let mut seen = Vec::new();
    let result = small
        .search(row.len(), Some(11), |t| {
            assert!(!seen.contains(&t));
            seen.push(t);
            Ok(row[t])
        })
        .unwrap();
    assert_eq!((result.uniform_calls, result.calls), (24, 64));
    assert!(uniform::times(row.len(), 11)
        .take(24)
        .eq(seen[..24].iter().copied()));
    assert_eq!(
        result.best.value,
        seen.iter().map(|&t| row[t]).max().unwrap()
    );
}

#[test]
fn shortest_recording_limits_support_in_both_validation_directions() {
    let peaks = |n: usize| -> Vec<Reading> {
        (0..n)
            .map(|i| {
                let value = if i < n / 4 && i % 7 == 3 {
                    0xff
                } else if i % 2 == 0 {
                    0x20
                } else {
                    0x40
                };
                [value; 32]
            })
            .collect()
    };
    let short = peaks(2048);
    let long = peaks(8192);
    for training in [[short.as_slice(), long.as_slice()], [&long, &short]] {
        let plans = Model::fit_for_budgets(Max, &training, &[128, 256]).unwrap();
        assert_eq!(
            (plans[0].pilot_calls(1000), plans[0].bonus_eighths()),
            (48, 3)
        );
        // The long validation row alone would allow switching at 256.
        // Its lag and section predictions came from only 2048 readings.
        assert_eq!(
            (plans[1].pilot_calls(1000), plans[1].bonus_eighths()),
            (128, 2)
        );
        assert_eq!(plans[1].score(), 0.);
    }
}
