//! Combine learned time regions and adaptive offset proposals under one budget.
use super::{lag::Guidance, Direction, LagModel, RegionModel, Report};

/// A regional sampler and a lag predictor trained on the same recordings
/// for the same direction. Both searches are empirical until a physical
/// limit is reached or every time has been measured.
#[derive(Clone, Debug)]
pub struct CombinedModel {
    region: RegionModel,
    lag: LagModel,
}

impl CombinedModel {
    /// Fit on at least two complete recordings aligned to the same origin.
    /// Keep the recording to be searched separate from these examples.
    pub fn fit(direction: Direction, training: &[&[u16]]) -> Result<Self, String> {
        Ok(Self {
            region: RegionModel::fit(direction, training)?,
            lag: LagModel::fit(direction, training)?,
        })
    }

    /// Inspect the selected regions or run the regional sampler alone.
    pub fn region(&self) -> &RegionModel {
        &self.region
    }

    /// Run the offset predictor alone with a uniform pilot.
    pub fn lag(&self) -> &LagModel {
        &self.lag
    }

    /// Spend three quarters of the available calls (rounded up) using
    /// [RegionModel::search]. Spend the rest on lag proposals from all
    /// measurements so far. No call is uniform over the whole recording.
    pub fn search(
        &self,
        len: usize,
        budget: usize,
        seed: Option<u64>,
        read: impl FnMut(usize) -> Result<u16, String>,
    ) -> Result<Report, String> {
        self.lag.search_guided(
            Guidance::RegionalPilot(&self.region),
            len,
            budget,
            seed,
            read,
        )
    }

    /// Use the same uniform pilot as [LagModel::search]. Among equally
    /// ranked pending proposals, prefer targets in learned regions, then
    /// earlier observations. Each observation proposes one offset at a time.
    pub fn search_tiebreak(
        &self,
        len: usize,
        budget: usize,
        seed: Option<u64>,
        read: impl FnMut(usize) -> Result<u16, String>,
    ) -> Result<Report, String> {
        self.lag.search_guided(
            Guidance::RegionalTies(&self.region),
            len,
            budget,
            seed,
            read,
        )
    }
}

#[cfg(test)]
mod tests;
