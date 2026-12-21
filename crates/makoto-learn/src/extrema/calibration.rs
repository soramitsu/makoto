use super::{checked_read, validate_probability, Direction, MAX_COUNT};

/// Bin `c` counts the time positions with exactly `c` active sensors.
pub type Histogram = [usize; MAX_COUNT as usize + 1];

/// Count active-sensor frequencies in one complete recording for [calibrate].
/// Reads each time once in increasing order, rejecting empty recordings,
/// read failures and counts outside `0..=256`.
pub fn histogram(
    len: usize,
    mut read: impl FnMut(usize) -> Result<u16, String>,
) -> Result<Histogram, String> {
    if len == 0 {
        return Err("a histogram needs a nonempty recording".into());
    }
    let mut bins = [0; MAX_COUNT as usize + 1];
    for time in 0..len {
        bins[usize::from(checked_read(&mut read, time)?)] += 1;
    }
    Ok(bins)
}

/// An empirical stopping rule fitted to whole recordings.
#[derive(Clone, Debug, PartialEq)]
pub struct Calibration {
    pub direction: Direction,
    pub threshold: u16,
    pub budget: usize,
    /// Requested hit probability on **each** training recording.
    pub probability: f64,
    /// Training results, in input order.
    pub recordings: Vec<CalibrationRow>,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct CalibrationRow {
    pub length: usize,
    /// Number of positions meeting the inclusive threshold.
    pub qualifying: usize,
    pub hit_probability: f64,
    /// Mean calls up to the first hit, including capped misses.
    pub expected_calls: f64,
}

/// Fit the highest attainable threshold for maxima or the lowest for minima.
/// The probability is for uniform draws without replacement on each fixed
/// training recording. It does not transfer automatically to a new recording.
pub fn calibrate(
    direction: Direction,
    histograms: &[Histogram],
    budget: usize,
    probability: f64,
) -> Result<Calibration, String> {
    validate_probability(probability)?;
    if budget == 0 || histograms.is_empty() {
        return Err("calibration needs a positive budget and at least one recording".into());
    }

    // Higher scores always mean stricter thresholds. Intersect the feasible
    // prefixes across recordings so long recordings get no extra weight.
    let mut score = usize::from(MAX_COUNT);
    for histogram in histograms {
        let counts = tails(direction, histogram)?;
        // Score zero qualifies everywhere, so the prefix is nonempty.
        score = counts[..=score]
            .partition_point(|&k| hit_probability(counts[0], k, budget) >= probability)
            - 1;
    }
    let mut rule = Calibration {
        direction,
        threshold: direction.score(score as u16),
        budget,
        probability,
        recordings: Vec::with_capacity(histograms.len()),
    };
    for histogram in histograms {
        rule.recordings.push(rule.evaluate(histogram)?);
    }
    Ok(rule)
}

impl Calibration {
    /// Evaluate the frozen threshold on another complete recording.
    pub fn evaluate(&self, histogram: &Histogram) -> Result<CalibrationRow, String> {
        if self.threshold > MAX_COUNT || self.budget == 0 {
            return Err("invalid calibration threshold or budget".into());
        }
        let counts = tails(self.direction, histogram)?;
        let length = counts[0];
        let qualifying = counts[usize::from(self.direction.score(self.threshold))];
        let budget = self.budget.min(length);
        let hit_probability = hit_probability(length, qualifying, budget);
        // Sum the survival probabilities C(N-i,K)/C(N,K) for i=0..B-1
        // by the hockey-stick identity, without iterating over the budget.
        let expected_calls = (budget as f64 + (length - budget + 1) as f64 * hit_probability)
            / (qualifying as f64 + 1.0);
        Ok(CalibrationRow {
            length,
            qualifying,
            hit_probability,
            expected_calls,
        })
    }
}

fn tails(direction: Direction, histogram: &Histogram) -> Result<Histogram, String> {
    let mut counts = [0; MAX_COUNT as usize + 1];
    let mut total = 0usize;
    for score in (0..=MAX_COUNT).rev() {
        total = total
            .checked_add(histogram[usize::from(direction.score(score))])
            .ok_or("recording length overflow")?;
        counts[usize::from(score)] = total;
    }
    if total == 0 {
        return Err("empty recording histogram".into());
    }
    Ok(counts)
}

// 1 - C(N-K,B)/C(N,B). Interchanging K and B leaves the miss rate unchanged.
pub(super) fn hit_probability(n: usize, k: usize, budget: usize) -> f64 {
    let b = budget.min(n);
    if b > n - k {
        return 1.0;
    }
    if k == 0 {
        return 0.0;
    }
    // Reserve 1.0 for certainty even when a small miss rate rounds away.
    let almost_one = 1.0_f64.next_down();
    let (terms, removed) = (k.min(b), k.max(b));
    // Count ordered samples exactly while they fit. Rounding intermediate
    // ratios can otherwise reject a threshold right at the requested rate.
    let samples = (0..terms).try_fold((1u128, 1u128), |(all, misses), i| {
        let all = all.checked_mul((n - i) as u128)?;
        Some((all, misses * (n - removed - i) as u128))
    });
    if let Some((all, misses)) = samples {
        return ((all - misses) as f64 / all as f64).min(almost_one);
    }
    let (x, y, size) = (terms as f64, removed as f64, n as f64);
    let rate = x * y / size;
    if rate >= 38.0 {
        // P(miss) <= exp(-KB/N), already below half an ulp at 1.
        return almost_one;
    }
    let log_miss = if terms < 65_536 {
        (0..terms)
            .map(|i| (-y / (n - i) as f64).ln_1p())
            .sum::<f64>()
    } else {
        // Both K and B are huge but KB/N < 38, so R = N-K-B > 10^8.
        // Group Stirling's log factorials into small log ratios to avoid
        // cancelling O(N log N) terms. The omitted 1/(12N) corrections
        // change the result by less than KB/(6 R^3).
        let r = (n - k - b) as f64;
        (r + 0.5) * (rate / r).ln_1p() + x * (-y / size).ln_1p() + y * (-x / size).ln_1p()
    };
    (-log_miss.exp_m1()).min(almost_one)
}

#[cfg(test)]
mod tests;
