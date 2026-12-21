use super::*;
use std::cmp::Reverse;

#[test]
fn all_widths_match_scans_with_earliest_ties() {
    for len in 1..=6 {
        for mut code in 0..3usize.pow(len as u32) {
            let row: Vec<_> = (0..len)
                .map(|time| {
                    let count = [0, 120, 256][code % 3];
                    code /= 3;
                    Observation { time, count }
                })
                .collect();
            for width in 1..=len {
                let mut reads = 0;
                let mut expected = row.windows(width).enumerate();
                windows(
                    len,
                    width,
                    |time| {
                        assert_eq!(time, reads);
                        reads += 1;
                        Ok(row[time].count)
                    },
                    |window| {
                        let (start, slice) = expected.next().unwrap();
                        let min = *slice.iter().min_by_key(|p| p.count).unwrap();
                        let max = *slice.iter().min_by_key(|p| Reverse(p.count)).unwrap();
                        assert_eq!(window, WindowExtrema { start, min, max });
                    },
                )
                .unwrap();
                assert_eq!(reads, len);
                assert!(expected.next().is_none());
            }
        }
    }
}

#[test]
fn invalid_dimensions_fail_before_reading() {
    for (len, width) in [(0, 0), (0, 1), (3, 0), (3, 4)] {
        assert!(windows(len, width, |_| unreachable!(), |_| unreachable!()).is_err());
    }
}

#[test]
fn read_failure_preserves_only_completed_windows() {
    for bad in [Err("offline".to_string()), Ok(257)] {
        let mut starts = Vec::new();
        let error = windows(
            8,
            2,
            |time| match time {
                0..=2 => Ok(100),
                3 => bad.clone(),
                _ => unreachable!(),
            },
            |window| starts.push(window.start),
        )
        .unwrap_err();
        assert_eq!(starts, [0, 1]);
        match bad {
            Err(message) => assert_eq!(error, message),
            Ok(_) => assert!(error.contains("257")),
        }
    }
}

#[test]
fn huge_width_does_not_preallocate() {
    let error = windows(
        usize::MAX,
        usize::MAX,
        |time| {
            if time < 3 {
                Ok(128)
            } else {
                Err("offline".into())
            }
        },
        |_| unreachable!(),
    );
    assert_eq!(error, Err("offline".into()));
}
