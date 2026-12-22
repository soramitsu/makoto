use super::super::Claim;
use super::*;

#[test]
fn heap_matches_the_full_envelope_on_small_recordings() {
    for len in 1..=5 {
        for mut code in 0..3usize.pow(len as u32) {
            let row: Vec<u16> = (0..len)
                .map(|_| {
                    let count = 127 + (code % 3) as u16;
                    code /= 3;
                    count
                })
                .collect();
            let change = row
                .windows(2)
                .map(|w| w[0].abs_diff(w[1]))
                .max()
                .unwrap_or(0);
            for direction in [Direction::Max, Direction::Min] {
                for budget in 1..=len {
                    for gap in 0..=2 {
                        check_envelope(&row, change, direction, budget, gap);
                    }
                }
            }
        }
    }
}

fn check_envelope(row: &[u16], change: u16, direction: Direction, budget: usize, gap: u16) {
    let len = row.len();
    let mut upper = vec![MAX_COUNT; len];
    let mut seen = Vec::new();
    let report = search(len, direction, budget, change, gap, |time| {
        assert_eq!(upper[time], *upper.iter().max().unwrap());
        let count = row[time];
        let point = Observation { time, count };
        assert!(!seen.contains(&point));
        seen.push(point);
        for (t, limit) in upper.iter_mut().enumerate() {
            let bound = direction.score(count) + change * time.abs_diff(t) as u16;
            *limit = (*limit).min(bound);
        }
        Ok(count)
    })
    .unwrap();
    let best = *seen
        .iter()
        .min_by_key(|p| MAX_COUNT - direction.score(p.count))
        .unwrap();
    let remaining = upper.iter().max().unwrap() - direction.score(best.count);
    assert_eq!(report.best, best);
    assert_eq!(report.calls, seen.len());
    assert_eq!(report.uniform_calls, 0);
    assert_eq!(report.claim, Claim::Deterministic { gap: remaining });
    assert!(report.calls <= budget);
    let stop = if report.calls == len {
        StopReason::Exhausted
    } else if remaining <= gap {
        StopReason::GapCertified
    } else {
        assert_eq!(report.calls, budget);
        StopReason::BudgetReached
    };
    assert_eq!(report.stop, stop);
}

#[test]
fn sparse_bounds_do_not_overflow_long_recordings() {
    let run = |change| search(usize::MAX, Direction::Min, 3, change, 0, |_| Ok(100)).unwrap();
    let flat = run(0);
    assert_eq!(flat.calls, 1);
    assert_eq!(flat.stop, StopReason::GapCertified);
    assert_eq!(flat.claim, Claim::Deterministic { gap: 0 });
    let sparse = run(MAX_COUNT);
    assert_eq!(sparse.calls, 3);
    assert_eq!(sparse.stop, StopReason::BudgetReached);
    assert_eq!(sparse.claim, Claim::Deterministic { gap: 100 });
}

#[test]
fn reject_inconsistent_changes_even_at_a_physical_limit() {
    for direction in [Direction::Max, Direction::Min] {
        for extreme in [0, MAX_COUNT] {
            let result = search(3, direction, 3, 1, 0, |t| {
                Ok(if t == 1 { 128 } else { extreme })
            });
            assert!(result.unwrap_err().contains("per-tick change"));
        }
        let result = search(3, direction, 3, 1, 0, |_| Ok(direction.score(MAX_COUNT))).unwrap();
        assert_eq!(result.calls, 1);
        assert_eq!(result.stop, StopReason::PhysicalLimit);
        assert_eq!(result.claim, Claim::Deterministic { gap: 0 });
    }
}
