//! Learn how many uniform probes to take and how far to look around a
//! promising reading. No absolute time origin or shared amplitude scale is
//! required. Training uses complete recordings, search only the paid probes.
//! For irregular observations, use [TrainingGroup::measure_rows] and
//! [RowModel] to learn distances in retained rows instead of elapsed time.
//!
//! ```
//! use makoto_learn::extrema::{Direction, series::multiscale::{Model, TrainingGroup}};
//!
//! // Each group might contain several stations observing one earthquake.
//! let past = [0.0, 0.1, 1.4, 3.0, 2.0, 0.1, 0.0, 0.0];
//! let group = TrainingGroup::measure(Direction::Max, 4, &[(200, &past)], &[11, 12])?;
//! let model = Model::fit(&[&group])?;
//! let new = [0i32, 1, 3, 9, 6, 2, 1, 0];
//! let result = model.search(new.len(), 100, Some(17), |i| Ok(((), new[i])))?;
//! assert_eq!(result.calls, 4);
//! # Ok::<(), String>(())
//! ```

use super::{Direction, Goal, Plan, Report, Sample, Strategy, Value};

pub mod online;
pub mod pilot;

// First candidate is ordinary 75% refinement. Exact ties prefer a simpler
// schedule. All candidates use the same random permutation on each series.
const PILOTS: [usize; 5] = [6, 4, 2, 1, 7];
const START_MS: [u32; 7] = [0, 10, 20, 40, 80, 160, 320];

fn row_level(stride: usize) -> Result<usize, String> {
    if !stride.is_power_of_two() {
        return Err("row stride must be a positive power of two".into());
    }
    Ok(stride.ilog2() as usize)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Grid {
    Time,
    Rows,
}

/// Mean losses for one independent training group at one budget.
/// Cache these separately to omit entire groups during cross-validation.
#[derive(Clone, Debug)]
pub struct TrainingGroup {
    direction: Direction,
    budget: usize,
    grid: Grid,
    losses: Vec<f64>,
}

impl TrainingGroup {
    /// Give a set of related groups one vote in a later fit. For example,
    /// average the losses across stars and separately across earthquakes,
    /// then fit on the two means to weight each domain equally.
    /// All inputs must use the same stride grid, direction and budget.
    pub fn mean(groups: &[&Self]) -> Result<Self, String> {
        let (direction, budget, grid) = Self::settings(groups)?;
        let losses = (0..groups[0].losses.len())
            .map(|i| groups.iter().map(|g| g.losses[i]).sum::<f64>() / groups.len() as f64)
            .collect();
        Ok(Self {
            direction,
            budget,
            grid,
            losses,
        })
    }

    fn settings(groups: &[&Self]) -> Result<(Direction, usize, Grid), String> {
        let first = groups.first().ok_or("missing training groups")?;
        if groups
            .iter()
            .any(|g| g.grid != first.grid || g.losses.len() != first.losses.len())
        {
            return Err("training groups need the same stride grid".into());
        }
        if groups
            .iter()
            .any(|g| g.direction != first.direction || g.budget != first.budget)
        {
            return Err("training groups need the same direction and budget".into());
        }
        Ok((first.direction, first.budget, first.grid))
    }

    /// Score the candidate policies on (samples per second, values) pairs.
    /// Each recording contributes its mean absolute gap divided by its
    /// range. Constant recordings contribute zero. Use independent seeds
    /// for later testing and exclude all recordings of the held-out event.
    pub fn measure(
        direction: Direction,
        budget: usize,
        recordings: &[(u32, &[f64])],
        seeds: &[u64],
    ) -> Result<Self, String> {
        Self::score(
            direction,
            budget,
            Grid::Time,
            START_MS.len(),
            recordings.iter().map(|&(hz, values)| (Some(hz), values)),
            seeds,
        )
    }

    /// Score initial strides of 1, 2, 4, 8, 16, 32 and 64 retained rows.
    /// Use [RowModel::fit] for these groups. No regular cadence is assumed.
    pub fn measure_rows(
        direction: Direction,
        budget: usize,
        recordings: &[&[f64]],
        seeds: &[u64],
    ) -> Result<Self, String> {
        Self::measure_rows_up_to(direction, budget, recordings, seeds, 64)
    }

    /// Score every power of two from one through `max_stride` retained rows.
    /// The limit must itself be a power of two. The resulting scores can be
    /// reused for smaller grids with [RowModel::fit_up_to].
    ///
    /// ```
    /// use makoto_learn::extrema::{Direction, series::multiscale::{RowModel, TrainingGroup}};
    ///
    /// let past: Vec<_> = (0..4096).map(|i| (i as f64 / 100.0).sin()).collect();
    /// let group = TrainingGroup::measure_rows_up_to(Direction::Max, 64, &[&past], &[11, 12], 2048)?;
    /// let short = RowModel::fit_up_to(&[&group], 64)?;
    /// let wide = RowModel::fit(&[&group])?;
    /// let fixed = RowModel::fixed_stride(Direction::Max, 64, 1024)?;
    /// assert!(short.start_rows() <= 64 && wide.start_rows() <= 2048);
    /// assert_eq!(fixed.start_rows(), 1024);
    /// # Ok::<(), String>(())
    /// ```
    pub fn measure_rows_up_to(
        direction: Direction,
        budget: usize,
        recordings: &[&[f64]],
        seeds: &[u64],
        max_stride: usize,
    ) -> Result<Self, String> {
        Self::score(
            direction,
            budget,
            Grid::Rows,
            row_level(max_stride)? + 1,
            recordings.iter().map(|&values| (None, values)),
            seeds,
        )
    }

    fn score<'a>(
        direction: Direction,
        budget: usize,
        grid: Grid,
        levels: usize,
        recordings: impl ExactSizeIterator<Item = (Option<u32>, &'a [f64])>,
        seeds: &[u64],
    ) -> Result<Self, String> {
        let count = recordings.len();
        if budget == 0 || count == 0 || seeds.is_empty() {
            return Err("expected a positive budget, training recordings and seeds".into());
        }
        let mut losses = vec![0.0; levels * PILOTS.len()];
        for (hz, values) in recordings {
            if hz == Some(0) || values.is_empty() || !values.iter().all(|v| v.is_finite()) {
                return Err("expected a positive sample rate and finite training data".into());
            }
            let low = values.iter().copied().fold(f64::INFINITY, f64::min);
            let high = values.iter().copied().fold(f64::NEG_INFINITY, f64::max);
            if high == low || budget >= values.len() {
                continue;
            }
            let optimum = match direction {
                Direction::Max => high,
                Direction::Min => low,
            };
            // Halving is exact for the large magnitudes that overflow a span.
            let scale = if (high - low).is_finite() { 1.0 } else { 0.5 };
            let span = scale * high - scale * low;
            for (index, loss) in losses.iter_mut().enumerate() {
                let model = Model::candidate(direction, budget, index);
                let step = model.step(hz);
                let mut sum = 0.0;
                for &seed in seeds {
                    let result =
                        model.run(values.len(), step, Some(seed), |i| Ok(((), values[i])))?;
                    sum += (scale * optimum - scale * result.best.value).abs() / span;
                }
                *loss += sum / seeds.len() as f64;
            }
        }
        for loss in &mut losses {
            *loss /= count as f64;
        }
        Ok(Self {
            direction,
            budget,
            grid,
            losses,
        })
    }
}

/// A fixed-budget policy learned on whole groups. Start with uniform
/// exploration and spend the remaining calls at decreasing spatial strides.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Model {
    direction: Direction,
    budget: usize,
    eighths: usize,
    level: usize,
}

impl Model {
    fn candidate(direction: Direction, budget: usize, index: usize) -> Self {
        Self {
            direction,
            budget,
            eighths: PILOTS[index % PILOTS.len()],
            level: index / PILOTS.len(),
        }
    }

    /// Choose the lowest mean normalized gap with equal group weights.
    /// The fitted policy may choose ordinary adjacent refinement.
    pub fn fit(groups: &[&TrainingGroup]) -> Result<Self, String> {
        Self::select(groups, Grid::Time, None)
    }

    /// Tune only the fraction of uniform probes, keeping stride one.
    pub fn fit_refined(groups: &[&TrainingGroup]) -> Result<Self, String> {
        Self::select(groups, Grid::Time, Some(1))
    }

    fn select(
        groups: &[&TrainingGroup],
        grid: Grid,
        levels: Option<usize>,
    ) -> Result<Self, String> {
        let (direction, budget, units) = TrainingGroup::settings(groups)?;
        if units != grid {
            return Err("training and search must use the same stride units".into());
        }
        let available = groups[0].losses.len();
        let count = levels.map_or(available, |n| n * PILOTS.len());
        if count > available {
            return Err("requested stride exceeds the measured grid".into());
        }
        let loss = |i: usize| groups.iter().map(|g| g.losses[i]).sum::<f64>();
        let index = (0..count)
            .min_by(|&a, &b| loss(a).total_cmp(&loss(b)))
            .unwrap();
        Ok(Self::candidate(direction, budget, index))
    }

    /// A fixed comparison policy with a quarter-budget pilot and 80 ms
    /// starting stride. No training examples are used.
    pub fn fixed(direction: Direction, budget: usize) -> Result<Self, String> {
        if budget == 0 {
            return Err("expected a positive search budget".into());
        }
        Ok(Self {
            direction,
            budget,
            eighths: 2,
            level: 4,
        })
    }

    /// Number of uniform probes as eighths of the effective budget.
    pub fn pilot_eighths(self) -> usize {
        self.eighths
    }

    /// Initial stride in milliseconds. Zero denotes adjacent refinement.
    pub fn start_ms(self) -> u32 {
        START_MS[self.level]
    }

    /// Read at most the trained budget, keeping original records and values.
    /// Round the starting time interval to the nearest sample, then divide
    /// the stride by four at each stage until it reaches one sample.
    pub fn search<R, V: Value>(
        self,
        len: usize,
        hz: u32,
        seed: Option<u64>,
        read: impl FnMut(usize) -> Result<(R, V), String>,
    ) -> Result<Report<Sample<R, V>>, String> {
        if hz == 0 {
            return Err("sample rate must be positive".into());
        }
        self.run(len, self.step(Some(hz)), seed, read)
    }

    fn step(self, hz: Option<u32>) -> usize {
        match hz {
            Some(hz) => ((u64::from(hz) * u64::from(self.start_ms()) + 500) / 1000).max(1) as usize,
            None => 1usize << self.level,
        }
    }

    fn run<R, V: Value>(
        self,
        len: usize,
        step: usize,
        seed: Option<u64>,
        read: impl FnMut(usize) -> Result<(R, V), String>,
    ) -> Result<Report<Sample<R, V>>, String> {
        let cap = len.min(self.budget);
        let pilot = (cap as u128 * self.eighths as u128).div_ceil(8) as usize;
        let mut plan = Plan::new(self.direction, cap, Goal::Best);
        plan.seed = seed;
        plan.strategy = Strategy::Refined {
            uniform_budget: pilot,
        };
        plan.run_steps(len, None, step, read)
    }
}

/// A multiscale policy for irregular series. Distances count recorded
/// observations, including across gaps between successive time stamps.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RowModel(Model);

impl RowModel {
    /// Fit the uniform share and row stride using all measured levels.
    pub fn fit(groups: &[&TrainingGroup]) -> Result<Self, String> {
        Model::select(groups, Grid::Rows, None).map(Self)
    }

    /// Fit only strides through `max_stride`, a power of two within the
    /// grid scored by [TrainingGroup::measure_rows_up_to].
    pub fn fit_up_to(groups: &[&TrainingGroup], max_stride: usize) -> Result<Self, String> {
        Model::select(groups, Grid::Rows, Some(row_level(max_stride)? + 1)).map(Self)
    }

    /// Tune just the uniform share while keeping the stride at one row.
    pub fn fit_refined(groups: &[&TrainingGroup]) -> Result<Self, String> {
        Self::fit_up_to(groups, 1)
    }

    /// Fixed comparison with a quarter-budget pilot and a 16-row stride.
    pub fn fixed(direction: Direction, budget: usize) -> Result<Self, String> {
        Self::fixed_stride(direction, budget, 16)
    }

    /// Use a quarter-budget pilot and a fixed power-of-two starting stride
    /// in retained rows, without training.
    pub fn fixed_stride(
        direction: Direction,
        budget: usize,
        stride: usize,
    ) -> Result<Self, String> {
        let mut model = Model::fixed(direction, budget)?;
        model.level = row_level(stride)?;
        Ok(Self(model))
    }

    /// Uniform exploration share in eighths of the available budget.
    pub fn pilot_eighths(self) -> usize {
        self.0.pilot_eighths()
    }

    /// Initial stride in retained rows.
    pub fn start_rows(self) -> usize {
        self.0.step(None)
    }

    /// Search with the fitted budget. Each requested index costs one read.
    pub fn search<R, V: Value>(
        self,
        len: usize,
        seed: Option<u64>,
        read: impl FnMut(usize) -> Result<(R, V), String>,
    ) -> Result<Report<Sample<R, V>>, String> {
        self.0.run(len, self.start_rows(), seed, read)
    }
}

#[cfg(test)]
mod tests;
