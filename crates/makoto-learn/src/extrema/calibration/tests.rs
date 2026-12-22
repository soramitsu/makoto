use super::{calibrate, hit_probability, Direction::*, Histogram};

fn histogram(bins: &[(usize, usize)]) -> Histogram {
    let mut row = [0; 257];
    for &(count, frequency) in bins {
        row[count] = frequency;
    }
    row
}

#[test]
fn a_short_recording_can_constrain_the_threshold_in_either_direction() {
    let short = histogram(&[(10, 1), (130, 3), (220, 1)]);
    let long = histogram(&[(256, 1000)]);
    let rule = calibrate(Max, &[short, long], 1, 0.8).unwrap();
    assert_eq!(rule.threshold, 130);
    assert_eq!(rule.recordings[0].qualifying, 4);
    assert_eq!(rule.recordings[0].hit_probability, 0.8);
    assert_eq!(rule.recordings[1].hit_probability, 1.0);

    let mut reversed = [long, short];
    for row in &mut reversed {
        row.reverse();
    }
    let min = calibrate(Min, &reversed, 1, 0.8).unwrap();
    assert_eq!(min.threshold, 256 - 130);
    assert_eq!(min.recordings[1], rule.recordings[0]);
    assert_eq!(min.recordings[0], rule.recordings[1]);
}

#[test]
fn accepts_an_inclusive_probability_boundary() {
    // Four of twenty triples miss both high readings.
    let row = histogram(&[(10, 4), (200, 2)]);
    assert_eq!(calibrate(Max, &[row], 3, 0.8).unwrap().threshold, 200);
    assert_eq!(calibrate(Max, &[row], 3, 0.81).unwrap().threshold, 10);
}

#[test]
fn held_out_probabilities_and_calls_include_misses() {
    let rule = calibrate(Max, &[histogram(&[(100, 1)])], 2, 0.95).unwrap();
    assert_eq!(rule.threshold, 100);
    let held_out = rule.evaluate(&histogram(&[(99, 3), (100, 2)])).unwrap();
    // Of ten pairs, three have no hit. Three out of five first calls miss.
    assert!((held_out.hit_probability - 0.7).abs() < 1e-15);
    assert!((held_out.expected_calls - 1.6).abs() < 1e-15);
    let missed = rule.evaluate(&histogram(&[(99, 10)])).unwrap();
    assert_eq!(missed.hit_probability, 0.0);
    assert_eq!(missed.expected_calls, 2.0);
}

#[test]
fn certainty_requires_a_forced_hit_even_when_misses_round_away() {
    let row = histogram(&[(10, 100), (200, 100)]);
    assert_eq!(calibrate(Min, &[row], 100, 1.0).unwrap().threshold, 200);
    assert_eq!(calibrate(Min, &[row], 101, 1.0).unwrap().threshold, 10);
    let full = calibrate(Max, &[histogram(&[(0, 4), (256, 1)])], usize::MAX, 1.0).unwrap();
    assert_eq!(full.threshold, 256);
    assert_eq!(full.recordings[0].expected_calls, 3.0);
}

#[test]
fn rejects_invalid_inputs() {
    let row = histogram(&[(0, 1)]);
    assert!(calibrate(Max, &[], 1, 0.5).is_err());
    assert!(calibrate(Max, &[row, [0; 257]], 1, 0.5).is_err());
    assert!(calibrate(Max, &[histogram(&[(0, usize::MAX), (1, 1)])], 1, 0.5).is_err());
    assert!(calibrate(Max, &[row], 0, 0.5).is_err());
    for p in [0.0, -1.0, 1.1, f64::NAN] {
        assert!(calibrate(Max, &[row], 1, p).is_err());
    }
}

#[test]
#[cfg(target_pointer_width = "64")]
fn large_histograms_agree_with_the_direct_product() {
    for (n, k, budget) in [(1_000_000, 3_000, 1024), (10_000_000_000, 70_000, 100_000)] {
        let miss = (0..k)
            .map(|i| 1.0 - budget as f64 / (n - i) as f64)
            .product::<f64>();
        assert!((hit_probability(n, k, budget) - (1.0 - miss)).abs() < 1e-12);
    }
    assert!((hit_probability(usize::MAX, 1 << 32, 1 << 32) - (1.0 - (-1.0f64).exp())).abs() < 1e-9);
}
