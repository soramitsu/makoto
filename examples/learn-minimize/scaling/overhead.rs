//! Measure optimizer overhead on recorded costs and end-to-end native
//! latency on a shifted quadratic. Check every proposal before timing.
#![allow(dead_code)]
mod current {
    pub mod minimize;
}
mod previous {
    pub mod minimize;
}

use std::hint::black_box;
use std::time::Instant;

const LENGTH: usize = 256;
const INSTANCES: usize = 5;
// Keep the number of timed searches constant when changing the
// interval between alternating versions on a heavily shared host.
const LOOPS: usize = if cfg!(short_batches) { 1 } else { 10 };
const SIZES: usize = if cfg!(overflow_dimensions) {
    4 * INSTANCES
} else if cfg!(evict_dimensions) {
    2 * INSTANCES
} else {
    INSTANCES
};
const MAX: u128 = (1 << 48) - 1;

// Cycle the same cost streams for adjacent and strided dimensions,
// within both caches, exceeding six slots, or exceeding twelve.
fn size(base: usize, instance: usize) -> usize {
    if cfg!(collide_dimensions) || cfg!(evict_dimensions) || cfg!(overflow_dimensions) {
        base + 6 * instance
    } else if cfg!(vary_dimensions) {
        base + instance
    } else {
        base
    }
}

// The 48-bit differences leave room for the weighted sum in u128.
// Fixed shifts give different targets in the same box.
fn quadratic(input: &[u128], shift: usize) -> u128 {
    input.iter().enumerate().fold(1, |sum, (j, &x)| {
        let target = ((j + shift * input.len() + 1) as u128 * 0x9e37_79b9_7f4a) & MAX;
        sum + (1 + (j % 7) as u128) * x.abs_diff(target).pow(2)
    })
}

macro_rules! search {
    ($solver:ident, $d:expr, $budget:expr, $costs:expr, $shift:expr) => {{
        let mut values = $costs.iter();
        $solver::minimize::minimize(&vec![MAX; $d], $budget, None, |input| {
            let input = black_box(input);
            Ok(match $shift {
                Some(index) => quadratic(input, index),
                None => *values.next().unwrap(),
            })
        })
        .unwrap()
    }};
}

fn measure(new: bool, dimension: usize, budget: usize, costs: &[u128], live: bool) -> u128 {
    let clock = Instant::now();
    for _ in 0..LOOPS {
        for (i, row) in costs.chunks_exact(LENGTH).cycle().take(SIZES).enumerate() {
            let shift = live.then_some(i);
            let dimension = size(dimension, i);
            if new {
                black_box(search!(current, dimension, budget, row, shift));
            } else {
                black_box(search!(previous, dimension, budget, row, shift));
            }
        }
    }
    clock.elapsed().as_nanos()
}

fn main() {
    let bytes = std::fs::read("costs.bin").unwrap();
    assert_eq!(bytes.len(), 2 * INSTANCES * LENGTH * 16);
    let values: Vec<_> = bytes
        .chunks_exact(16)
        .map(|b| u128::from_le_bytes(b.try_into().unwrap()))
        .collect();
    println!("workload,d,budget,repeat,runs,previous_ns,current_ns");
    for (d, costs) in [320, 640]
        .into_iter()
        .zip(values.chunks_exact(INSTANCES * LENGTH))
    {
        for (label, live) in [("replay", false), ("quadratic", true)] {
            for (i, row) in costs.chunks_exact(LENGTH).cycle().take(SIZES).enumerate() {
                let shift = live.then_some(i);
                let dim = size(d, i);
                let reference = search!(previous, dim, LENGTH, row, shift);
                assert_eq!(reference.evaluations, LENGTH);
                for budget in [64, 128, LENGTH] {
                    let a = search!(previous, dim, budget, row, shift);
                    let b = search!(current, dim, budget, row, shift);
                    assert_eq!((a.evaluations, b.evaluations), (budget, budget));
                    for (j, expected) in reference.model.observations()[..budget].iter().enumerate()
                    {
                        let x = &a.model.observations()[j];
                        let y = &b.model.observations()[j];
                        assert_eq!(x.input, expected.input);
                        assert_eq!(y.input, expected.input);
                        assert_eq!(x.value, expected.value);
                        assert_eq!(y.value, expected.value);
                    }
                }
            }
            for budget in [64, 128, 256] {
                for repeat in 1..=2400 / (LOOPS * SIZES) {
                    let flip = repeat % 2 == 0;
                    let first = measure(flip, d, budget, costs, live);
                    let next = measure(!flip, d, budget, costs, live);
                    let (old, new) = if flip { (next, first) } else { (first, next) };
                    println!(
                        "{label},{d},{budget},{repeat},{},{old},{new}",
                        LOOPS * SIZES
                    );
                }
            }
        }
    }
}
