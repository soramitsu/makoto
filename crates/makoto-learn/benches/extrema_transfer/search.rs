//! Adapt the count learners to recordings with unrelated physical scales.
//! Only probe priorities use rank features. The caller scores the actual
//! measurements in their native units, including ties inside a rank bin.
use makoto_learn::extrema::{
    series::{Goal, Plan, Strategy},
    CombinedModel, Direction, RegionFeature,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Method {
    Uniform,
    Stratified,
    Refined,
    Region,
    Lag,
    Combined,
    Tiebreak,
}

pub const METHODS: [Method; 7] = [
    Method::Uniform,
    Method::Stratified,
    Method::Refined,
    Method::Region,
    Method::Lag,
    Method::Combined,
    Method::Tiebreak,
];

/// Two levels per percentile. The best two levels cover the 1% tail
/// (including cutoff ties). Start on opposite edges of four-count lag bins
/// so both directions have identical resolution and avoid stops at 0/256.
fn feature(direction: Direction, sorted: &[f64], value: f64) -> u16 {
    let better = match direction {
        Direction::Min => sorted.partition_point(|&v| v < value),
        Direction::Max => sorted.len() - sorted.partition_point(|&v| v <= value),
    };
    let rank = (200 * better / sorted.len()) as u16;
    match direction {
        Direction::Min => 4 + rank,
        Direction::Max => 251 - rank,
    }
}

#[test]
fn rank_features_preserve_tail_ties_and_reverse_lag_bins() {
    let sorted: Vec<_> = (0..501).map(|i| (i / 4) as f64).collect();
    let reversed: Vec<_> = sorted.iter().rev().map(|v| -v).collect();
    for v in (-1..=126).map(f64::from) {
        let low = feature(Direction::Min, &sorted, v);
        let high = feature(Direction::Max, &reversed, -v);
        assert!(low > 0 && high < 256);
        assert_eq!(low / 4 + high / 4, 63);
        assert_eq!(low <= 5, v <= sorted[sorted.len().div_ceil(100) - 1]);
        assert_eq!(high >= 250, low <= 5);
    }
}

pub struct Search {
    direction: Direction,
    learned: CombinedModel,
}

impl Search {
    pub fn fit(direction: Direction, training: &[&[f64]]) -> Self {
        let rows: Vec<Vec<_>> = training
            .iter()
            .map(|row| {
                let mut sorted = row.to_vec();
                sorted.sort_unstable_by(f64::total_cmp);
                row.iter()
                    .map(|&v| feature(direction, &sorted, v))
                    .collect()
            })
            .collect();
        let slices: Vec<_> = rows.iter().map(Vec::as_slice).collect();
        Self {
            direction,
            learned: CombinedModel::fit(direction, &slices).unwrap(),
        }
    }

    pub fn region_feature(&self) -> RegionFeature {
        self.learned.region().feature()
    }

    // No test row, histogram, extrema or scale are available here. Each call
    // to read costs one probe, even when it supplies a pilot measurement.
    pub fn probe(
        &self,
        method: Method,
        len: usize,
        budget: usize,
        seed: u64,
        mut read: impl FnMut(usize) -> f64,
    ) {
        use Method::*;
        let pilot = budget - budget / 4;
        let mut plan = Plan::new(self.direction, budget, Goal::Best);
        plan.seed = Some(seed);
        match method {
            Uniform | Refined | Stratified => {
                plan.strategy = match method {
                    Uniform => Strategy::Uniform,
                    Stratified => Strategy::Stratified,
                    _ => Strategy::Refined {
                        uniform_budget: pilot,
                    },
                };
                let report = plan.search(len, |i| Ok(((), read(i)))).unwrap();
                assert_eq!(report.calls, budget);
            }
            Region => self.regional(len, budget, seed, |i| {
                read(i);
            }),
            Lag | Combined | Tiebreak => {
                // The pilot order is value-independent. Cache the paid pilot
                // once, then replay it to the original model with the frozen
                // empirical scale. Follow-up probes use that same scale.
                let mut cache = Vec::with_capacity(pilot);
                let mut collect = |i| cache.push((i, read(i)));
                if method == Combined {
                    self.regional(len, pilot, seed, collect);
                } else {
                    plan.budget = pilot;
                    plan.search(len, |i| {
                        collect(i);
                        Ok(((), 0.0))
                    })
                    .unwrap();
                }
                let mut sorted: Vec<_> = cache.iter().map(|&(_, v)| v).collect();
                sorted.sort_unstable_by(f64::total_cmp);
                let mut cached = cache.into_iter();
                let observe = |i| {
                    let value = if let Some((time, v)) = cached.next() {
                        assert_eq!(time, i, "model changed its pilot order");
                        v
                    } else {
                        read(i)
                    };
                    Ok(feature(self.direction, &sorted, value))
                };
                let seed = Some(seed);
                let result = match method {
                    Lag => self.learned.lag().search(len, budget, seed, observe),
                    Combined => self.learned.search(len, budget, seed, observe),
                    Tiebreak => self.learned.search_tiebreak(len, budget, seed, observe),
                    _ => unreachable!(),
                }
                .unwrap();
                assert_eq!(result.calls, budget);
                assert_eq!(cached.len(), 0);
            }
        }
    }

    // RegionModel allocates probes by index alone. An interior code disables
    // the count-only early stop. Its count winner is deliberately unused.
    fn regional(&self, len: usize, budget: usize, seed: u64, mut visit: impl FnMut(usize)) {
        let result = self
            .learned
            .region()
            .search(len, budget, Some(seed), |i| {
                visit(i);
                Ok(128)
            })
            .unwrap();
        assert_eq!(result.calls, budget);
    }
}
