use super::*;

#[test]
fn bin_ranges_cover_every_time_once_even_in_short_rows() {
    for feature in FEATURES {
        for len in [1, 3, 15, 16, 17, 71, 1001, 1025, 2357] {
            let mut seen = vec![false; len];
            for i in 0..feature.bins() {
                let (first, step, size) = feature.range(i, len);
                for j in 0..size {
                    let t = first + j * step;
                    assert_eq!(feature.bin(t, len), i);
                    assert!(!std::mem::replace(&mut seen[t], true));
                }
            }
            assert!(seen.into_iter().all(|v| v));
        }
    }
}

#[test]
fn learns_both_directions_and_transfers_to_an_unseen_length() {
    for dir in [Direction::Max, Direction::Min] {
        for feature in [Phase(16), Position(16)] {
            let row = |n| {
                (0..n)
                    .map(|t| {
                        if feature.bin(t, n) == 7 {
                            dir.score(200)
                        } else {
                            128
                        }
                    })
                    .collect::<Vec<_>>()
            };
            let model = RegionModel::fit(dir, &[&row(4096), &row(8192)]).unwrap();
            assert!(model.validation_gain() > 0.7);
            let held = row(16384);
            let mut hits = 0;
            for seed in 0..256 {
                let report = model
                    .search(held.len(), 1, Some(seed), |t| Ok(held[t]))
                    .unwrap();
                hits += usize::from(report.best.count == dir.score(200));
            }
            // The signal occupies 1/16 of the row and 1/4 of preferred times.
            assert!(hits > 40, "{hits} hits");
        }
    }
}

#[test]
fn allocation_winner_replay_and_certification() {
    let model = RegionModel::fit(Direction::Max, &[&[128; 100], &[128; 120]]).unwrap();
    assert!(!model.prefers(0, 0));
    for len in [1, 3, 129, 1001, usize::MAX] {
        for cap in [1, 8, 73, 1024] {
            let mut seen = std::collections::HashSet::new();
            let mut preferred = 0;
            let mut best = None;
            let count = |t: usize| 90 + (t % 5) as u16;
            let r = model
                .search(len, cap, None, |t| {
                    assert!(t < len && seen.insert(t));
                    preferred += usize::from(model.prefers(t, len));
                    if best.is_none_or(|b: Observation| b.count < count(t)) {
                        best = Some(Observation {
                            time: t,
                            count: count(t),
                        });
                    }
                    Ok(count(t))
                })
                .unwrap();
            assert_eq!(r.calls, cap.min(len));
            assert_eq!(r.calls, seen.len());
            assert_eq!(r.uniform_calls, 0);
            assert_eq!(Some(r.best), best);
            assert_eq!(preferred, model.preferred_calls(len, cap));
            assert_eq!(
                r.claim,
                if cap >= len {
                    Claim::Deterministic { gap: 0 }
                } else {
                    Claim::Empirical
                }
            );
            assert_eq!(r, model.search(len, cap, r.seed, |t| Ok(count(t))).unwrap());
        }
    }
}

#[test]
fn malformed_data_and_physical_limits() {
    for training in [&[&[3][..]][..], &[&[], &[1]], &[&[257], &[1]]] {
        assert!(RegionModel::fit(Direction::Min, training).is_err());
    }
    let model = RegionModel::fit(Direction::Min, &[&[2], &[3]]).unwrap();
    assert!(model.search(0, 3, None, |_| panic!()).is_err());
    assert!(model.search(3, 0, None, |_| panic!()).is_err());
    assert!(model.search(20, 5, None, |_| Ok(257)).is_err());
    assert_eq!(
        model
            .search(20, 5, None, |_| Err("read".into()))
            .unwrap_err(),
        "read"
    );
    let r = model.search(20, 5, None, |_| Ok(0)).unwrap();
    assert_eq!(r.calls, 1);
    assert_eq!(r.stop, StopReason::PhysicalLimit);
    assert_eq!(r.claim, Claim::Deterministic { gap: 0 });
}
