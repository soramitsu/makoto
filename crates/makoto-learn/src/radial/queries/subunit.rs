//! Subunit-width radial bands on a complete byte square. The thin-band
//! prior chooses queries only. The ordinary radial fitter still gets
//! measured examples, and the normal proof checks still apply.
use super::{domain, geometry, midpoint, Axis, Bounds, Data, Frontier, Point};
use std::sync::OnceLock;

mod clipped;
mod order;
/// Allow extra coverage for the clipped prior after its learned prefix.
pub const MAX_CLIPPED_PROBES: usize = 16_384;
pub const MAX_BAND_PROBES: usize = order::ORDER.len();
const SIDE: usize = 256;
const AREA: usize = SIDE * SIDE;

/// Metadata for a probe, computed before receiving its answer.
#[derive(Debug)]
pub struct BandStep {
    pub kind: &'static str,
    /// Candidate bands before a split or boundary check. Zero in other phases.
    pub candidates: usize,
    /// Number of those bands predicting the second observed label.
    pub votes: usize,
    /// Ticks per unit of radius. Zero outside the discrete band search.
    pub scale: usize,
}

#[derive(Debug)]
pub struct BandTrace {
    pub samples: geometry::Trace,
    pub steps: Vec<BandStep>,
    pub stop: &'static str,
}

// For each power, store every signed offset once, ordered by the
// smallest integer tick t with score <= (t/scale)^power.
struct Lattice {
    degree: u32,
    bounds: Vec<i64>,
    ends: Vec<usize>,
    offsets: Vec<[i16; 2]>,
}

impl Lattice {
    fn new(degree: u32, scale: usize) -> Self {
        let bounds: Vec<_> = (0..=128 * scale)
            .map(|t| ((t as i128).pow(degree) / (scale as i128).pow(degree)) as i64)
            .collect();
        let mut buckets = vec![Vec::new(); bounds.len()];
        for x in -128i16..=128 {
            for y in -128i16..=128 {
                let z = i64::from(x).pow(degree) + i64::from(y).pow(degree);
                let tick = bounds.partition_point(|&upper| upper < z);
                if tick > 0 && tick < bounds.len() {
                    buckets[tick].push([x, y]);
                }
            }
        }
        let mut offsets = Vec::new();
        let ends = buckets
            .into_iter()
            .map(|bucket| {
                offsets.extend(bucket);
                offsets.len()
            })
            .collect();
        Self {
            degree,
            bounds,
            ends,
            offsets,
        }
    }
    fn offsets(&self, inner: usize, outer: usize) -> &[[i16; 2]] {
        &self.offsets[self.ends[inner]..self.ends[outer]]
    }
}

fn tables(scale: usize) -> &'static [Lattice; 3] {
    static COARSE: OnceLock<[Lattice; 3]> = OnceLock::new();
    static FINE: OnceLock<[Lattice; 3]> = OnceLock::new();
    let cache = if scale == 4 { &COARSE } else { &FINE };
    cache.get_or_init(|| [2, 4, 6].map(|p| Lattice::new(p, scale)))
}

fn xy(i: usize) -> Point {
    [(i % SIDE) as i64, (i / SIDE) as i64]
}

#[derive(Clone, Copy)]
struct Band {
    axis: Axis,
    // Scores in (lo,hi] carry the inside label, which can be either class.
    lo: i64,
    hi: i64,
    label: usize,
    offsets: &'static [[i16; 2]],
}

impl Band {
    fn at(self, i: usize) -> usize {
        let z = self.axis.score(xy(i));
        if self.lo < z && z <= self.hi {
            self.label
        } else {
            1 - self.label
        }
    }
    // Accumulate only the thin band. The exterior contributes a uniform
    // offset when the label on the band is the first observed class.
    fn vote(self, votes: &mut [i32], outside: &mut i32, weight: i32) {
        let [h, k] = self.axis.center;
        let by = if self.label == 0 {
            *outside += weight;
            -weight
        } else {
            weight
        };
        for &[dx, dy] in self.offsets {
            let x = (h + i64::from(dx)) as usize;
            let y = (k + i64::from(dy)) as usize;
            if x < SIDE && y < SIDE {
                votes[x + SIDE * y] += by;
            }
        }
    }
}

struct Bank {
    live: Vec<Band>,
    votes: Vec<i32>,
    outside: i32,
    scale: usize,
}

impl Bank {
    fn new(scale: usize, data: &Data) -> Self {
        let mut bank = Self {
            live: Vec::new(),
            votes: vec![0; AREA],
            outside: 0,
            scale,
        };
        // Use both orientations. A different reading could be the first
        // exterior point after starting inside a band.
        for label in [1, 0] {
            let mut inside = Vec::new();
            let mut outside = Vec::new();
            for &(p, c) in &data.points {
                if c == label {
                    inside.push(p);
                } else {
                    outside.push(p);
                }
            }
            let [x, y] = inside[0];
            for grid in tables(scale) {
                // For anchor tick k, the width-w ring can end only at
                // ticks k..k+w-1. Enumerate its centers by reflection.
                for k in 1..grid.bounds.len() {
                    for &[dx, dy] in grid.offsets(k - 1, k) {
                        let h = x - i64::from(dx);
                        let v = y - i64::from(dy);
                        if !(0..256).contains(&h) || !(0..256).contains(&v) {
                            continue;
                        }
                        let axis = Axis {
                            center: [h, v],
                            degree: grid.degree,
                        };
                        let mut low = grid.bounds[k - 1];
                        let mut high = grid.bounds[k];
                        // Initial bounds on the occupied interval. A new
                        // inside score can only enlarge the needed range.
                        let largest = grid.bounds[(k + scale / 2 - 1).min(grid.bounds.len() - 1)];
                        let smallest = grid.bounds[k.saturating_sub(scale / 2)];
                        if !inside[1..].iter().all(|&p| {
                            let z = axis.score(p);
                            low = low.min(z - 1);
                            high = high.max(z);
                            smallest < z && z <= largest
                        }) {
                            continue;
                        }
                        for width in [scale / 4, scale / 2] {
                            let last = (k + width - 1).min(grid.bounds.len() - 1);
                            for t in k.max(width)..=last {
                                let (lo, hi) = (grid.bounds[t - width], grid.bounds[t]);
                                if lo > low || hi < high {
                                    continue;
                                }
                                let offsets = grid.offsets(t - width, t);
                                if inside.len() > offsets.len() {
                                    continue;
                                }
                                if outside.iter().any(|&p| {
                                    let z = axis.score(p);
                                    lo < z && z <= hi
                                }) {
                                    continue;
                                }
                                let b = Band {
                                    axis,
                                    lo,
                                    hi,
                                    label,
                                    offsets,
                                };
                                b.vote(&mut bank.votes, &mut bank.outside, 1);
                                bank.live.push(b);
                            }
                        }
                    }
                }
            }
        }
        bank
    }

    fn update(&mut self, i: usize, label: usize) {
        self.live.retain(|&b| {
            if b.at(i) == label {
                true
            } else {
                b.vote(&mut self.votes, &mut self.outside, -1);
                false
            }
        });
    }

    fn next(&self, seen: &[bool]) -> Option<(usize, BandStep)> {
        let n = self.live.len();
        let votes = |i: usize| (self.outside + self.votes[i]) as usize;
        let step = |i, kind| {
            (
                i,
                BandStep {
                    kind,
                    candidates: n,
                    votes: votes(i),
                    scale: self.scale,
                },
            )
        };
        let mut best = 0;
        let mut pick = None;
        for (i, &v) in self.votes.iter().enumerate() {
            let yes = (self.outside + v) as usize;
            debug_assert!(yes <= n);
            let balance = yes.min(n - yes);
            if !seen[i] && balance > best {
                best = balance;
                pick = Some(i);
            }
        }
        if let Some(i) = pick {
            return Some(step(i, "split"));
        }
        // All remaining templates predict the same grid. Pin the two
        // inclusive cutoffs and their next attainable scores with real
        // queries before asking the unrestricted radial models to agree.
        let b = *self.live.first()?;
        let mut edges = [(i64::MAX, 0usize); 4];
        for i in 0..AREA {
            let z = b.axis.score(xy(i));
            for (j, t) in [b.lo, b.hi].into_iter().enumerate() {
                let side = 2 * j + usize::from(z > t);
                let gap = (z - t).abs();
                let key = (gap, !seen[i], i);
                let (prev, idx) = edges[side];
                if key < (prev, !seen[idx], idx) {
                    edges[side] = (gap, i);
                }
            }
        }
        edges
            .into_iter()
            .find(|&(dist, i)| dist < i64::MAX && !seen[i])
            .map(|(_, i)| step(i, "boundary"))
    }
}

/// Translate the trained discovery order with wraparound on each byte axis.
/// Only the probe positions wrap. The fitted radial geometry never wraps.
pub fn subunit_order([dx, dy]: [u8; 2]) -> Vec<u16> {
    order::ORDER
        .iter()
        .map(|i| {
            let [x, y] = i.to_le_bytes();
            u16::from_le_bytes([x.wrapping_add(dx), y.wrapping_add(dy)])
        })
        .collect()
}

/// Place the learned probes first. Follow with distinct quarter-turns
/// and an odd stride to fill the last few gaps without another table.
/// The prior applies to the search phase only and assumes a full byte grid.
pub fn clipped_order() -> Vec<u16> {
    let mut points = Vec::with_capacity(MAX_CLIPPED_PROBES);
    let mut seen = vec![false; AREA];
    let mut insert = |v: u16| {
        if !std::mem::replace(&mut seen[usize::from(v)], true) {
            points.push(v);
        }
        points.len() == MAX_CLIPPED_PROBES
    };
    for rotations in 0..4 {
        for &v in &clipped::ORDER {
            let [mut x, mut y] = v.to_le_bytes();
            for _ in 0..rotations {
                (x, y) = (255 - y, x);
            }
            if insert(u16::from_le_bytes([x, y])) {
                return points;
            }
        }
    }
    for i in 0..=u16::MAX {
        if insert(i.wrapping_mul(40_503)) {
            break;
        }
    }
    points
}

/// Explore a byte square for a band a quarter or half a grid unit wide.
pub fn probe_subunit(
    rows: &[Vec<i64>],
    inputs: &[Bounds],
    budget: usize,
    measure: impl FnMut(usize) -> Result<Vec<i64>, String>,
) -> Result<BandTrace, String> {
    probe_subunit_with_order(rows, inputs, budget, &order::ORDER, measure)
}

/// Supply a pre-trained order of distinct x + 256*y offsets for the
/// all-equal phase. The policy never consumes an unmeasured teacher label.
pub fn probe_subunit_with_order(
    rows: &[Vec<i64>],
    inputs: &[Bounds],
    budget: usize,
    order: &[u16],
    mut measure: impl FnMut(usize) -> Result<Vec<i64>, String>,
) -> Result<BandTrace, String> {
    domain(inputs)?;
    let max_budget = MAX_CLIPPED_PROBES.min(order.len());
    if !(2..=max_budget).contains(&budget) || order.len() > AREA {
        return Err(format!(
            "expected 2..={MAX_CLIPPED_PROBES} probes and an order covering the budget with at most 65536 entries"
        ));
    }
    if rows.len() != AREA || inputs.iter().any(|b| b.max - b.min != 255) {
        return Err("subunit needs a complete 256 by 256 grid".into());
    }
    let mut pool = vec![usize::MAX; AREA];
    for (index, r) in rows.iter().enumerate() {
        if r.len() != 2
            || r.iter()
                .zip(inputs)
                .any(|(&x, b)| !(b.min..=b.max).contains(&x))
        {
            return Err("subunit needs two coordinates within the declared bounds".into());
        }
        let i = (r[0] - inputs[0].min + 256 * (r[1] - inputs[1].min)) as usize;
        if pool[i] != usize::MAX {
            return Err("subunit needs distinct rows".into());
        }
        pool[i] = index;
    }
    let mut seen = vec![false; AREA];
    for &z in order {
        if std::mem::replace(&mut seen[z as usize], true) {
            return Err("duplicate subunit order entry".into());
        }
    }
    seen.fill(false);
    let mut trace = BandTrace {
        samples: geometry::Trace {
            indices: Vec::new(),
            labels: Vec::new(),
            views: Vec::new(),
        },
        steps: Vec::new(),
        stop: "budget",
    };
    let mut data = Data::default();
    let mut bank: Option<Bank> = None;
    let mut front = Frontier::default();
    let bounds = [Bounds { min: 0, max: 255 }; 2];
    let mut full = Vec::new();
    let mut general = false;
    let basic = |kind| BandStep {
        kind,
        candidates: 0,
        votes: 0,
        scale: 0,
    };
    for &planned in order.iter().take(budget) {
        let (i, step) = if data.values.len() < 2 {
            (planned as usize, basic("cover"))
        } else {
            if !general && bank.is_none() {
                bank = Some(Bank::new(4, &data));
            }
            if bank
                .as_ref()
                .is_some_and(|b| b.live.is_empty() && b.scale == 4)
            {
                bank = Some(Bank::new(16, &data));
            }
            if let Some(query) = bank.as_ref().and_then(|b| b.next(&seen)) {
                query
            } else {
                if !general {
                    general = true;
                    bank = None;
                    full = (0..AREA).map(xy).collect();
                    // Keep informative rows at the front for prefix pruning.
                    data.points.reverse();
                }
                front.update(&bounds, &data)?;
                match front.choose(&full, &seen, &data, midpoint(&bounds)) {
                    Some(i) => (i, basic("fit")),
                    None if front.axes.len() > super::LIMIT => {
                        // A subsample is insufficient to establish agreement.
                        // Compare each chunk to a common reference profile.
                        let reference = front.axes[0];
                        let mut split = None;
                        for chunk in front.axes[1..].chunks(super::LIMIT - 1) {
                            let mut profiles: Vec<_> = chunk
                                .iter()
                                .map(|&a| super::Profile::new(a, &data))
                                .collect();
                            profiles.push(super::Profile::new(reference, &data));
                            split = super::disagreement(&full, &seen, &profiles, 0..AREA);
                            if split.is_some() {
                                break;
                            }
                        }
                        if let Some(i) = split {
                            (i, basic("fit"))
                        } else {
                            trace.stop = "minimal-agreement";
                            break;
                        }
                    }
                    None => {
                        trace.stop = "minimal-agreement";
                        break;
                    }
                }
            }
        };
        debug_assert!(!seen[i]);
        let row = pool[i];
        let y = measure(row)?;
        if y.len() != 1 {
            return Err("subunit requires a single output".into());
        }
        data.push(xy(i), y[0])
            .ok_or("too many distinct responses for radial")?;
        if data.values.len() > 2 {
            return Err("subunit expects two distinct responses at most".into());
        }
        if let Some(b) = &mut bank {
            b.update(i, usize::from(y[0] != data.values[0]));
        }
        seen[i] = true;
        trace.samples.indices.push(row);
        trace.samples.labels.push(y);
        trace.steps.push(step);
    }
    Ok(trace)
}
