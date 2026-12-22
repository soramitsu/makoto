use super::{checked_read, Direction, Observation};
use std::collections::VecDeque;

/// Exact extrema with absolute observation times in the recording.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WindowExtrema {
    /// First time in the window, inclusive.
    pub start: usize,
    pub min: Observation,
    pub max: Observation,
}

/// Read each time once in order and emit both extrema of every complete
/// window of `width` consecutive counts. Windows advance one tick at a time.
/// The earliest occurrence in each window wins ties. The scan takes O(len)
/// time and O(width) auxiliary space.
///
/// A width outside `1..=len` fails before reading. A read error or a count
/// outside `0..=256` stops the scan immediately. Windows already emitted
/// remain valid.
///
/// ```
/// use makoto_learn::extrema::windows;
///
/// let counts = [110, 137, 137, 112];
/// let mut ranges = Vec::new();
/// windows(counts.len(), 3, |t| Ok(counts[t]), |w| {
///     ranges.push((w.start, w.max.count - w.min.count, w.max.time));
/// })?;
/// assert_eq!(ranges, [(0, 27, 1), (1, 25, 1)]);
/// # Ok::<(), String>(())
/// ```
pub fn windows(
    len: usize,
    width: usize,
    mut read: impl FnMut(usize) -> Result<u16, String>,
    mut emit: impl FnMut(WindowExtrema),
) -> Result<(), String> {
    if width == 0 || width > len {
        return Err("window width must be between one and the recording length".into());
    }
    let mut minima = VecDeque::new();
    let mut maxima = VecDeque::new();
    for time in 0..len {
        let count = checked_read(&mut read, time)?;
        let reading = Observation { time, count };
        let start = (time + 1).saturating_sub(width);
        let min = update(&mut minima, Direction::Min, start, reading);
        let max = update(&mut maxima, Direction::Max, start, reading);
        if time + 1 >= width {
            emit(WindowExtrema { start, min, max });
        }
    }
    Ok(())
}

fn update(
    queue: &mut VecDeque<Observation>,
    direction: Direction,
    start: usize,
    reading: Observation,
) -> Observation {
    if queue.front().is_some_and(|p| p.time < start) {
        queue.pop_front();
    }
    // A strictly better new reading outlasts every weaker candidate it
    // displaces. Keep equal counts in chronological order until they expire.
    let score = direction.score(reading.count);
    while queue
        .back()
        .is_some_and(|p| direction.score(p.count) < score)
    {
        queue.pop_back();
    }
    queue.push_back(reading);
    queue[0]
}

#[cfg(test)]
mod tests;
