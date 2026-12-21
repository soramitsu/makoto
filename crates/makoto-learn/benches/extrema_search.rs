//! Compare policies on paired trials. Generation and exhaustive scoring
//! stay outside the timer. No held-out optimum is available to the search.
use makoto_learn::extrema::{Claim, Direction, Policy, Target};
use std::collections::BTreeMap;
use std::hint::black_box;
use std::time::{Duration, Instant};

#[path = "../examples/extrema/recordings.rs"]
mod recordings;

#[derive(Default)]
struct Stats {
    calls: usize,
    gap: usize,
    exact: usize,
    certified: usize,
    top_percent: usize,
    elapsed: Vec<Duration>,
}

fn compare(len: usize, trials: usize, budget: usize, direction: Direction) {
    let mut results = BTreeMap::new();
    for trial in 0..trials {
        for row in recordings::suite(len, 42 + trial as u64) {
            let optimum = *match direction {
                Direction::Min => row.counts.iter().min(),
                Direction::Max => row.counts.iter().max(),
            }
            .unwrap();

            let mut measure = |name, target, refine| {
                let mut policy = Policy::new(direction, budget, target);
                policy.seed = Some(trial as u64);
                let counts = black_box(row.counts.as_slice());
                let read = |t: usize| Ok(counts[t]);
                let start = Instant::now();
                let report = black_box(if refine {
                    policy.search_refined(len, budget * 3 / 4, read)
                } else {
                    policy.search(len, read)
                })
                .unwrap();
                let elapsed = start.elapsed();

                let best = report.best.count;
                let gap = best.abs_diff(optimum);
                assert_eq!(counts[report.best.time], best);
                assert!(report.calls <= budget);
                if let Claim::Deterministic { gap: bound } = report.claim {
                    assert!(gap <= bound);
                }
                // Count ties favorably, like Target::Rank.
                let better = counts
                    .iter()
                    .filter(|&&c| match direction {
                        Direction::Max => c > best,
                        Direction::Min => c < best,
                    })
                    .count();
                let stats = results
                    .entry((row.name, name))
                    .or_insert_with(Stats::default);
                stats.calls += report.calls;
                stats.gap += usize::from(gap);
                stats.exact += usize::from(gap == 0);
                stats.certified += usize::from(report.claim == Claim::Deterministic { gap: 0 });
                stats.top_percent += usize::from(better < len.div_ceil(100));
                stats.elapsed.push(elapsed);
            };
            measure("uniform", Target::Best, false);
            measure("refined", Target::Best, true);
            if let Some(max_change) = row.max_change {
                measure("bounded", Target::Bounded { max_change, gap: 0 }, false);
            }
        }
    }

    for ((recording, policy), mut stats) in results {
        stats.elapsed.sort_unstable();
        let median = stats.elapsed[trials / 2].as_nanos();
        let mean = |x: usize| x as f64 / trials as f64;
        println!(
            "{recording},{len},{direction:?},{budget},{policy},{trials},{:.2},{:.3},{:.2},{:.2},{:.2},{median}",
            mean(stats.calls), mean(stats.gap), mean(stats.exact) * 100.0,
            mean(stats.certified) * 100.0, mean(stats.top_percent) * 100.0
        );
    }
}

fn main() {
    let trials = if cfg!(debug_assertions) { 3 } else { 65 };
    println!("recording,len,direction,budget,policy,trials,mean_calls,mean_gap,exact_pct,certified_exact_pct,rank_hit_pct,median_ns");
    for len in [4096, 65_536] {
        for direction in [Direction::Min, Direction::Max] {
            for budget in [64, 512] {
                compare(len, trials, budget, direction);
            }
        }
    }
}
