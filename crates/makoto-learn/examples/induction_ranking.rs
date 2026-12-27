//! Equal-budget induction on compositions withheld from the operator corpus.
//! The timer covers fitting, including interventions and failed attempts.
//! Validation and the once-per-run construction of the learned table are separate.
use makoto_learn::induction::{learn_with, Costs, Ranking, Stats, WORK_LIMIT};
use std::collections::{BTreeSet, HashSet};
use std::time::Instant;

type Task = (&'static str, &'static [u32], u32, fn(&[u64]) -> u64);
const TWO: &[u32] = &[8, 8];
const THREE: &[u32] = &[8, 8, 8];
const TASKS: &[Task] = &[
    // Checked operations may fault in an unselected arm.
    ("saturating_sub", TWO, 8, |r| r[0].saturating_sub(r[1])),
    ("absolute_difference", TWO, 8, |r| r[0].abs_diff(r[1])),
    ("divide_or_zero", TWO, 8, |r| {
        r[0].checked_div(r[1]).unwrap_or(0)
    }),
    ("remainder_or_input", TWO, 8, |r| {
        r[0].checked_rem(r[1]).unwrap_or(r[0])
    }),
    // Byte arithmetic wraps before any subsequent shift or combination.
    ("multiply_add", THREE, 8, |r| (r[0] * r[1] + r[2]) & 255),
    ("half_wrapped_sum", TWO, 8, |r| ((r[0] + r[1]) & 255) >> 1),
    ("clear_bits", TWO, 8, |r| r[0] & !r[1]),
    ("masked_xor", THREE, 8, |r| (r[0] ^ r[1]) & r[2]),
    ("bit_blend", THREE, 8, |r| (r[0] & r[2]) | (r[1] & !r[2])),
    // Changing the result or argument type forces at least one cast.
    ("wide_sum", TWO, 16, |r| r[0] + r[1]),
    ("wide_product", TWO, 16, |r| r[0] * r[1]),
    ("narrow_sum", &[16, 8], 8, |r| (r[0] + r[1]) & 255),
];

// Keep the published twelve-task comparison separate from the guard and
// machine-word stress cases. These use the same intervention and work limits.
const STRESS: &[Task] = &[
    ("guarded_div_rem_xor", TWO, 8, |r| {
        r[0].checked_div(r[1]).map_or(0, |q| q ^ (r[0] % r[1]))
    }),
    ("guarded_half_quotient", TWO, 8, |r| {
        r[0].checked_div(r[1]).unwrap_or(0) >> 1
    }),
    ("half_distance", TWO, 8, |r| r[0].abs_diff(r[1]) >> 1),
    ("u32_divide_or_input", &[32, 32], 32, |r| {
        r[0].checked_div(r[1]).unwrap_or(r[0])
    }),
    ("u64_distance", &[64, 64], 64, |r| r[0].abs_diff(r[1])),
    ("u32_mix", &[32, 32], 32, |r| {
        ((r[0] ^ r[1]) + r[0]) & u64::from(u32::MAX)
    }),
    ("u32_wide_sum", &[32, 32], 64, |r| r[0] + r[1]),
    ("u64_half_sum", &[64, 64], 64, |r| {
        r[0].wrapping_add(r[1]) >> 1
    }),
    ("xor_half", TWO, 8, |r| {
        ((r[0] ^ (r[0] >> 1)) + (r[1] ^ (r[1] >> 1))) & 255
    }),
];

fn mask(width: u32) -> u64 {
    u64::MAX >> (64 - width)
}

fn draw(state: &mut u64, width: u32) -> u64 {
    *state ^= *state << 13;
    *state ^= *state >> 7;
    *state ^= *state << 17;
    *state & mask(width)
}

fn observations(widths: &[u32]) -> Vec<Vec<u64>> {
    let max = mask(widths[1]);
    let mut rows: Vec<_> = [
        [21, 34, 7],
        [231, 89, 137],
        [0, max, 1],
        [max, 0, 255],
        [max, max, 255],
        [89, 89, 42],
        [157, 0, 11],
        [0, 0, 0],
    ]
    .iter()
    .map(|r| r[..widths.len()].to_vec())
    .collect();
    let mut state = 0x9f85_2b73_692c_451bu64;
    while rows.len() < 64 {
        let row = widths.iter().map(|&w| draw(&mut state, w)).collect();
        if !rows.contains(&row) {
            rows.push(row);
        }
    }
    rows
}

// Start from all 65,536 byte pairs. For three bytes, use a 16x16 grid
// for the first pair and sweep every last byte. For a u16 first argument,
// use the same grid for its high and low bytes. For a wide pair, cross
// 256 distinct values including powers of two, neighbors, extrema and
// independently seeded words. This samples the domain at both widths.
fn grid(widths: &[u32]) -> impl Iterator<Item = Vec<u64>> + '_ {
    let levels = [
        0, 1, 2, 3, 7, 8, 15, 16, 31, 63, 64, 127, 128, 200, 254, 255,
    ];
    let mut words = BTreeSet::new();
    let width = widths[0];
    if width >= 32 {
        words.insert(mask(width));
        for bit in 0..width {
            let power = 1u64 << bit;
            words.extend([power - 1, power, power + 1]);
        }
        let mut state = 0x8a5c_14b6_7d32_0ef9u64;
        while words.len() < 256 {
            words.insert(draw(&mut state, width));
        }
    }
    let words: Vec<_> = words.into_iter().collect();
    (0..65536usize).map(move |i| {
        let (a, b, c) = (levels[i >> 12], levels[(i >> 8) & 15], (i & 255) as u64);
        match widths {
            [8, 8] => vec![(i >> 8) as u64, c],
            [8, 8, 8] => vec![a, b, c],
            [16, 8] => vec![256 * a + b, c],
            [32, 32] | [64, 64] => vec![words[i >> 8], words[i & 255]],
            _ => unreachable!(),
        }
    })
}

fn compare(
    (name, widths, output, target): Task,
    costs: &Costs,
    budget: usize,
    first: usize,
) -> bool {
    let rows = observations(widths);
    let labels: Vec<_> = rows.iter().map(|r| target(r)).collect();
    let modes = [
        ("size", Ranking::Size),
        ("learned", Ranking::Learned(costs)),
        ("adaptive", Ranking::Adaptive(costs)),
    ];
    let mut results = [None, None, None];
    let mut times = [[0; 3]; 3];
    let mut trace = None;
    // Rotate through all three positions for each order within each task.
    for (repeat, trial) in times.iter_mut().enumerate() {
        for offset in 0..modes.len() {
            let side = (first + repeat + offset) % modes.len();
            let mut stats = Stats::default();
            let mut queries = Vec::new();
            let start = Instant::now();
            let fit = learn_with(
                &rows,
                widths,
                &labels,
                output,
                |row| {
                    queries.push(row.to_vec());
                    Ok(target(row))
                },
                modes[side].1,
                budget,
                &mut stats,
            );
            trial[side] = start.elapsed().as_nanos();
            assert!(stats.work <= budget);
            assert_eq!(stats.queries, queries.len());
            if let Some(expected) = &trace {
                assert_eq!(&queries, expected, "{name} changed intervention trace");
            } else {
                trace = Some(queries);
            }
            if let Some((_, previous)) = &results[side] {
                assert_eq!(previous, &stats, "{name} search changed across repeats");
            }
            results[side] = Some((fit, stats));
        }
    }
    let seen: HashSet<_> = rows.into_iter().chain(trace.unwrap()).collect();
    let unseen: Vec<_> = grid(widths).filter(|x| !seen.contains(x)).collect();
    let mut exact = true;
    for (side, result) in results.into_iter().enumerate() {
        let (fit, stats) = result.unwrap();
        let (status, correct) = match fit {
            Ok(model) => {
                assert!(seen.iter().all(|x| model.predict(x) == Some(target(x))));
                let hits = unseen
                    .iter()
                    .filter(|x| model.predict(x) == Some(target(x)))
                    .count();
                let status = if hits == unseen.len() {
                    "fit"
                } else {
                    exact = false;
                    "mismatch"
                };
                (status, hits.to_string())
            }
            Err(e) if e.contains("work budget") => ("work_limit", String::new()),
            Err(e) if e.contains("storage budget") => ("class_limit", String::new()),
            Err(e) => panic!("{name}: {e}"),
        };
        let mut durations = times.map(|trial| trial[side]);
        durations.sort_unstable();
        println!(
            "{name},{budget},{},{status},{correct},{},{},{},{},{},{},{},{}",
            modes[side].0,
            unseen.len(),
            stats.candidates,
            stats.peak_classes,
            stats.work,
            stats.queries,
            stats.rounds,
            stats.fallbacks,
            durations[1],
        );
    }
    exact
}

fn main() {
    let costs = Costs::builtin();
    let mut exact = true;
    println!("case,budget,ranking,status,unseen_exact,unseen_n,candidates,peak_classes,work,queries,rounds,fallbacks,median_ns");
    for budget in [1 << 16, WORK_LIMIT] {
        for (i, &task) in TASKS.iter().chain(STRESS).enumerate() {
            exact &= compare(task, &costs, budget, i);
        }
    }
    assert!(
        exact,
        "at least one fitted program disagreed on the test grid"
    );
}
