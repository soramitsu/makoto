//! Compare adaptive measurements with the same sampler deprived of feedback.
//! Both policies fit an integer tree using real labels at their chosen rows.
//! Exhaustive scoring happens after selection and fitting. No compiler proof
//! is attempted here. See examples/learn-general for the checked workflow.
use makoto_learn::{geometry::probe, search, Architecture, Bounds, Config, Objective, Sample};

fn compare(
    name: &str,
    pool: &[Vec<i64>],
    budget: usize,
    cases: usize,
    target: impl Fn(usize, &[i64]) -> bool,
) {
    let inputs = vec![Bounds { min: 0, max: 255 }; pool[0].len()];
    let output = Bounds { min: 0, max: 1 };
    let config = Config {
        architecture: Architecture::Tree,
        objective: Objective::Accuracy,
        max_error: 0,
    };
    let fixed = probe(pool, budget, |_| Ok(vec![0])).unwrap();
    for adaptive in [false, true] {
        let mut exact = 0;
        let mut errors = 0;
        for case in 0..cases {
            let label = |i: usize| i64::from(target(case, &pool[i]));
            let indices = if adaptive {
                probe(pool, budget, |i| Ok(vec![label(i)])).unwrap().indices
            } else {
                fixed.indices.clone()
            };
            let samples: Vec<_> = indices
                .into_iter()
                .map(|i| Sample {
                    x: pool[i].clone(),
                    y: label(i),
                })
                .collect();
            let fit = search(&samples, &inputs, output, config).unwrap();
            let candidate = &fit
                .ranked
                .first()
                .expect("a tree must fit the probes")
                .model;
            let wrong = pool
                .iter()
                .enumerate()
                .filter(|(i, x)| candidate.predict(x, output) != Some(label(*i)))
                .count();
            exact += usize::from(wrong == 0);
            errors += wrong;
        }
        let policy = if adaptive { "adaptive" } else { "coverage" };
        println!(
            "{name},{policy},{budget},{cases},{exact},{errors},{}",
            cases * (pool.len() - budget)
        );
    }
}

fn main() {
    println!("family,policy,probes,cases,exact_functions,errors,unmeasured_rows");
    let byte: Vec<_> = (0..256).map(|x| vec![x]).collect();
    compare("cut", &byte, 11, 255, |i, x| x[0] > i as i64);
    compare("spike", &byte, 11, 256, |i, x| x[0] == i as i64);
    let grid: Vec<_> = (0..1024).map(|i| vec![i / 32, i % 32]).collect();
    compare("axis", &grid, 16, 62, |i, x| x[i / 31] > (i % 31) as i64);
    compare("diagonal", &grid, 16, 62, |i, x| x[0] + x[1] > i as i64);
}
