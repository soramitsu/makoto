//! F122 replay and ablation. Keep the first ranked fit, with no proof-based
//! retries. The teacher is used again only by the separate exhaustive scorer.
use makoto_learn::{geometry, oblique, search, Architecture, Bounds, Config, Objective, Sample};

fn compare(
    name: &str,
    pool: &[Vec<i64>],
    budget: usize,
    cases: usize,
    label: impl Fn(usize, &[i64]) -> bool,
) {
    let bounds = vec![Bounds { min: 0, max: 255 }; pool[0].len()];
    let output = Bounds { min: 0, max: 1 };
    let mut scores = vec![[0usize; 7]; 3];
    for case in 0..cases {
        let oracle = |i: usize| Ok(vec![i64::from(label(case, &pool[i]))]);
        let old = geometry::probe(pool, budget, oracle).unwrap();
        let new = oblique::probe(pool, budget, oracle).unwrap();
        for (mode, trace) in [&old, &old, &new.samples].into_iter().enumerate() {
            let config = Config {
                architecture: if mode == 0 {
                    Architecture::Tree
                } else {
                    Architecture::Geometry
                },
                max_error: 0,
                objective: Objective::Accuracy,
            };
            let observed: Vec<_> = trace
                .indices
                .iter()
                .zip(&trace.labels)
                .map(|(&i, y)| Sample {
                    x: pool[i].clone(),
                    y: y[0],
                })
                .collect();
            let fit = search(&observed, &bounds, output, config).unwrap();
            let stats = &mut scores[mode];
            stats[0] += observed.len();
            stats[1] = stats[1].max(observed.len());
            let agreement = mode == 2 && new.stop == "agreement";
            stats[4] += usize::from(agreement);
            let Some(candidate) = fit.ranked.first() else {
                stats[6] += 1;
                continue;
            };
            let errors = pool
                .iter()
                .filter(|x| candidate.model.predict(x, output) != Some(i64::from(label(case, x))))
                .count();
            stats[2] += usize::from(errors == 0);
            stats[3] += errors;
            stats[5] += usize::from(agreement && errors > 0);
        }
    }
    for (mode, s) in ["old_tree", "old_geometry", "active_geometry"]
        .iter()
        .zip(scores)
    {
        println!(
            "{name},{mode},{budget},{cases},{},{},{},{},{},{},{}",
            s[0], s[1], s[2], s[3], s[4], s[5], s[6]
        );
    }
}

// Retrospective diagnostic only. Freeze a trace before looking at the
// errors of its prefixes. Neither the sampler nor the fitter sees them.
fn prefixes() {
    println!("family,side,queries,stop,errors");
    let byte = Bounds { min: 0, max: 255 };
    for (name, side, a, b, folded, threshold) in [
        ("diagonal", 256, 1, 1, false, 237),
        ("stripe", 256, 1, -1, true, 39),
        ("tilt", 256, 2, -1, false, 107),
        ("slope", 256, 5, -3, false, 173),
        ("band", 256, 5, -3, true, 70),
        ("thin", 32, 5, -3, true, 0),
    ] {
        // Kamotsu increments the first argument first. The 32² study
        // instead keeps the original F122 pool order for matched replay.
        let pool: Vec<_> = (0..side * side)
            .map(|i| {
                if side == 256 {
                    vec![i % side, i / side]
                } else {
                    vec![i / side, i % side]
                }
            })
            .collect();
        let label = |x: &[i64]| {
            let z: i64 = a * x[0] + b * x[1];
            i64::from(if folded { z.abs() } else { z } > threshold)
        };
        let trace = oblique::probe(&pool, 32, |i| Ok(vec![label(&pool[i])])).unwrap();
        let measured = trace.samples.indices.len();
        let mut rows = Vec::new();
        for (i, y) in trace.samples.indices.into_iter().zip(trace.samples.labels) {
            rows.push(Sample {
                x: pool[i].clone(),
                y: y[0],
            });
            let n = rows.len();
            if n < 2 {
                continue;
            }
            let config = Config {
                architecture: Architecture::Geometry,
                max_error: 0,
                objective: Objective::Latency,
            };
            let fit = search(&rows, &[byte; 2], byte, config).unwrap();
            let model = &fit.ranked[0].model;
            let errors = pool
                .iter()
                .filter(|x| model.predict(x, byte) != Some(label(x)))
                .count();
            let stop = if n == measured { trace.stop } else { "budget" };
            println!("{name},{side},{n},{stop},{errors}");
        }
    }
}

fn main() {
    if std::env::args().nth(1).as_deref() == Some("--prefixes") {
        return prefixes();
    }
    println!("family,policy,cap,cases,total_queries,max_queries,exact_functions,errors,agreements,false_agreements,refusals");
    let grid: Vec<_> = (0..1024).map(|i| vec![i / 32, i % 32]).collect();
    compare("axis", &grid, 16, 62, |i, x| x[i / 31] > (i % 31) as i64);
    for n in [8, 10, 12, 13, 14, 15, 16] {
        compare("diagonal", &grid, n, 62, |i, x| x[0] + x[1] > i as i64);
    }
    compare("tilt", &grid, 16, 93, |i, x| {
        2 * x[0] - x[1] > i as i64 - 31
    });
    for n in [11, 12, 16] {
        compare("stripe", &grid, n, 31, |i, x| {
            (x[0] - x[1]).abs() > i as i64
        });
    }
    compare("fold", &grid, 16, 62, |i, x| {
        (2 * x[0] - x[1]).abs() > i as i64
    });
    compare("corner", &grid, 16, 62, |i, x| {
        if i < 31 {
            x[0].max(x[1]) > i as i64
        } else {
            x[0].min(x[1]) > i as i64 - 31
        }
    });
    // Outside the query dictionary. Some ordered normals can still be inferred.
    for n in [16, 20, 24] {
        compare("unlisted", &grid, n, 31, |i, x| {
            5 * x[0] - 3 * x[1] > i as i64 * 5 - 45
        });
    }
    // Unequal weights with a new sign pattern, evaluated after refinement.
    compare("positive", &grid, 24, 32, |i, x| {
        7 * x[0] + 4 * x[1] > i as i64 * 10 + 9
    });
    // Both sides of the band intersect the grid. Neither orientation is seeded.
    for n in [16, 20, 24, 32, 48] {
        compare("new_band", &grid, n, 31, |i, x| {
            (5 * x[0] - 3 * x[1]).abs() > 3 * i as i64
        });
    }
    compare("wide_band", &grid, 24, 31, |i, x| {
        (7 * x[0] - 4 * x[1]).abs() > 4 * i as i64 + 1
    });
    compare("disk", &grid, 16, 15, |i, x| {
        (x[0] - 15).pow(2) + (x[1] - 15).pow(2) > (i as i64 + 1).pow(2)
    });
    let byte: Vec<_> = (0..256).map(|x| vec![x]).collect();
    compare("cut", &byte, 11, 255, |i, x| x[0] > i as i64);
    compare("spike", &byte, 11, 256, |i, x| x[0] == i as i64);
}
