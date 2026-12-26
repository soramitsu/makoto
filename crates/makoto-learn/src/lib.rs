//! Fit integer models to observations and render ordinary Makoto expressions.
//!
//! Sample scores guide selection only. Candidates need the same contract
//! checks and proof replay as handwritten code.

pub mod action;
pub mod bit_tree;
mod boosted;
pub mod conic;
pub mod discover;
mod emit;
pub mod exact;
pub mod extrema;
pub mod feature_graph;
pub mod fold;
mod general;
pub mod geometry;
pub mod graph;
pub mod hidden_fold;
pub mod hidden_graph;
pub mod induction;
mod interventions;
pub mod length;
pub mod memory;
pub mod oblique;
pub mod ordered;
pub mod radial;
mod regression;
pub mod representation;
pub mod sequence;
mod tree;
pub mod wide;

pub use emit::Expression;
pub use general::{
    search, Architecture, Bounds, Candidate, Config, Linear, Model, Objective, Sample, Score,
    Search, Trial,
};
pub use tree::Tree;

// The scaling studies compile minimize.rs alone with rustc and patch its exact
// text. Attach the search that needs num-bigint here instead of in that file.
#[path = "."]
mod machine {
    pub mod minimize;

    pub(crate) const fn word(state: &mut u64) -> u128 {
        minimize::word(state)
    }
}

pub mod minimize {
    //! Budgeted black-box minimization on integer boxes and finite feature pools.
    //! For machine integers, coordinates and costs are offsets from their type minima.
    //! Use [`big`] for unbounded coordinates or costs, in their original units.
    //! In the machine-integer API,
    //! a full-width axis has maximum offset u128::MAX, not a representable length.
    //! Models choose queries. Only measured values can win or stop the search.

    // Reserve space for short runs without trusting an unbounded user budget.
    const INITIAL_CAPACITY: usize = 256;
    const SEED: u64 = 0x6d616b6f746f;

    pub mod big;

    pub use crate::machine::minimize::*;
    pub(crate) use crate::machine::word;
}

// Inclusive positive u32 divisors d for which low <= floor(x / d) <= high.
// A reversed interval is empty. Widen before adding one at the u32 boundary.
fn divisors(x: u32, low: u32, high: u32) -> (u64, u64) {
    let first = u64::from(x) / (u64::from(high) + 1) + 1;
    let last = x.checked_div(low).unwrap_or(u32::MAX);
    (first, u64::from(last))
}

/// Fit `floor(x / scale)` with at most `max_error` absolute error on each
/// observation. Divisors start at 256 so the output fits u8 for every u16.
/// Prefer a power of two (a shift), then less total absolute error, then
/// the smallest divisor. Repeated observations carry repeated weight.
pub fn fit_scale(samples: &[(u16, u8)], max_error: u8) -> Result<u16, String> {
    if samples.is_empty() {
        return Err("preview fitting needs at least one observation".into());
    }

    let (mut lo, mut hi) = (256, u64::from(u16::MAX));
    for &(x, y) in samples {
        let (first, last) = divisors(
            x.into(),
            y.saturating_sub(max_error).into(),
            y.saturating_add(max_error).into(),
        );
        lo = lo.max(first);
        hi = hi.min(last);
    }
    if lo > hi {
        return Err(format!(
            "no divisor in 256..=65535 fits every preview observation within {max_error}"
        ));
    }
    let (lo, hi) = (lo as u16, hi as u16);

    let shifts = (8..16)
        .map(|bits| 1u16 << bits)
        .filter(|d| (lo..=hi).contains(d));
    if let Some(scale) = shifts.min_by_key(|&d| {
        samples
            .iter()
            .map(|&(x, y)| u128::from((x / d).abs_diff(y.into())))
            .sum::<u128>()
    }) {
        return Ok(scale);
    }

    // Score every remaining candidate without rescanning the observations
    // at each divisor. At d = floor(x/q) + 1 the prediction drops below q.
    // Its absolute error changes by one, toward y if q > y and away otherwise.
    // Each observation contributes at most 255 changes regardless of range.
    let mut delta = vec![0i128; usize::from(hi - lo) + 1];
    for &(x, y) in samples {
        for q in (x / hi + 1)..=(x / lo) {
            let offset = x / q + 1 - lo;
            delta[usize::from(offset)] += if q > u16::from(y) { -1 } else { 1 };
        }
    }
    let mut best = 0;
    for i in 1..delta.len() {
        delta[i] += delta[i - 1];
        if delta[i] < delta[best] {
            best = i;
        }
    }
    Ok(lo + best as u16)
}

/// Fit `floor(target / stride)` to observed ranks. Maximize the number of
/// exact predictions over all positive u32 strides, breaking ties toward
/// the smallest. Fail if no observation can be matched.
pub fn fit_stride(samples: &[(u32, usize)]) -> Result<u32, String> {
    if samples.is_empty() {
        return Err("lookup fitting needs at least one observed rank".into());
    }

    // Every achievable rank contributes one interval. A sweep of its
    // endpoints finds the highest overlap in O(n log n), even at u32::MAX.
    let mut events = Vec::new();
    for &(target, rank) in samples {
        let Ok(rank) = u32::try_from(rank) else {
            continue;
        };
        let (first, last) = divisors(target, rank, rank);
        if first <= last {
            events.push((first, 1isize));
            events.push((last + 1, -1));
        }
    }
    // At equal positions apply removals first so adjacent intervals never
    // count as overlapping. A winning position always starts an interval.
    events.sort_unstable();
    let (mut active, mut most, mut best) = (0, 0, None);
    for (position, change) in events {
        active += change;
        if active > most {
            most = active;
            best = Some(position as u32);
        }
    }
    best.ok_or_else(|| "no positive u32 stride predicts any observed rank".into())
}

/// Render a preview body using a parsed parameter name and fitted divisor.
pub fn preview_body(input: &str, scale: u16) -> String {
    format!("{{\n    ({input} / {scale}) as u8\n}}")
}

/// Render a sorted lookup using parsed identifiers and a fitted stride.
/// Only unique matches bypass the teacher, preserving its choice of index
/// for repeated keys. A failed prediction gives no evidence of absence.
pub fn lookup_body(data: &str, target: &str, teacher: &str, stride: u32) -> String {
    let mut k = String::from("k");
    while [data, target, teacher].contains(&k.as_str()) {
        k.push('_');
    }
    format!(
        "{{
    let {k} = ({target} / {stride}) as usize;
    if {k} < {data}.len() && {data}[{k}] == {target} {{
        // Let the original search choose between duplicates.
        if ({k} == 0 || {data}[{k} - 1] != {target}) && ({k} + 1 == {data}.len() || {data}[{k} + 1] != {target}) {{
            return Some({k});
        }}
    }}
    {teacher}(&{data}, {target})
}}"
    )
}

#[cfg(test)]
mod tests;
