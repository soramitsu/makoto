use super::{checked_read, Direction, Observation, MAX_COUNT};
use std::ops::Range;

/// One maximal run of consecutive times meeting an inclusive threshold.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Excursion {
    /// Half-open span of the run. Its duration in ticks is `times.len()`.
    pub times: Range<usize>,
    /// First occurrence of the most extreme count in the run.
    pub best: Observation,
    /// Sum of distances from the threshold in count-ticks. A reading
    /// exactly at the threshold contributes to duration but adds zero here.
    pub excess: u128,
}

/// Scan once in chronological order with constant working space. Emit each
/// run at or above `threshold` for Max or at or below it for Min, including
/// runs touching either end of the recording. Filter by duration in `emit`.
///
/// An empty recording or invalid threshold fails before any read. On a
/// failed or invalid read, only previously completed runs have been emitted.
///
/// ```
/// use makoto_learn::extrema::{excursions, Direction};
/// let counts = [120, 90, 88, 90, 130, 89];
/// let mut dips = Vec::new();
/// excursions(counts.len(), Direction::Min, 90, |t| Ok(counts[t]), |e| {
///     if e.times.len() >= 2 {
///         dips.push((e.times, e.best.time, e.excess));
///     }
/// })?;
/// assert_eq!(dips, [(1..4, 2, 2)]);
/// # Ok::<(), String>(())
/// ```
pub fn excursions(
    len: usize,
    direction: Direction,
    threshold: u16,
    mut read: impl FnMut(usize) -> Result<u16, String>,
    mut emit: impl FnMut(Excursion),
) -> Result<(), String> {
    if len == 0 || threshold > MAX_COUNT {
        return Err("excursions need a nonempty recording and a threshold in 0..=256".into());
    }
    let cutoff = direction.score(threshold);
    let mut current = None;
    for time in 0..len {
        let count = checked_read(&mut read, time)?;
        let score = direction.score(count);
        if score < cutoff {
            if let Some(run) = current.take() {
                emit(run);
            }
            continue;
        }
        let reading = Observation { time, count };
        let run = current.get_or_insert(Excursion {
            times: time..time + 1,
            best: reading,
            excess: 0,
        });
        run.times.end = time + 1;
        run.excess += u128::from(score - cutoff);
        if score > direction.score(run.best.count) {
            run.best = reading;
        }
    }
    if let Some(run) = current {
        emit(run);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn runs_touching_the_edges_include_ties_and_preserve_the_first_best() {
        for direction in [Direction::Max, Direction::Min] {
            let scores = [256, 256, 100, 99, 100, 80, 80, 101, 102];
            let mut runs = Vec::new();
            let mut reads = 0;
            excursions(
                scores.len(),
                direction,
                direction.score(100),
                |t| {
                    assert_eq!(t, reads);
                    reads += 1;
                    Ok(direction.score(scores[t]))
                },
                |e| {
                    runs.push((
                        e.times,
                        e.best.time,
                        direction.score(e.best.count),
                        e.excess,
                    ))
                },
            )
            .unwrap();
            assert_eq!(reads, scores.len());
            assert_eq!(
                runs,
                [(0..3, 0, 256, 312), (4..5, 4, 100, 0), (7..9, 8, 102, 3)]
            );
        }
    }

    #[test]
    fn invalid_settings_and_read_errors_do_not_emit_partial_runs() {
        for (len, threshold) in [(0, 100), (100, 257)] {
            assert!(excursions(
                len,
                Direction::Max,
                threshold,
                |_| unreachable!(),
                |_| unreachable!()
            )
            .is_err());
        }
        for bad in [Err("offline".to_string()), Ok(257)] {
            let mut events = Vec::new();
            let result = excursions(
                6,
                Direction::Min,
                100,
                |t| match t {
                    0 | 2 => Ok(80),
                    1 => Ok(120),
                    3 => bad.clone(),
                    _ => unreachable!(),
                },
                |e| events.push(e.times),
            );
            assert!(result.is_err());
            assert_eq!(events.len(), 1);
            assert_eq!(events[0], 0..1);
        }
    }
}
