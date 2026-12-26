//! Compare size-ranked integer fits on the same sensor grids. The byte count
//! uses standardized Makoto expressions. This probe does no proof or timing.
use makoto_learn::{search, Architecture, Bounds, Config, Model, Objective, Sample, Score};

const U8: Bounds = Bounds { min: 0, max: 255 };
const I8: Bounds = Bounds {
    min: -128,
    max: 127,
};

fn score(model: &Model, rows: &[Sample], output: Bounds) -> Score {
    let mut score = Score::default();
    for row in rows {
        let prediction = model.predict(&row.x, output).expect("valid integer fit");
        let error = prediction.abs_diff(row.y);
        score.exact += usize::from(error == 0);
        score.max_error = score.max_error.max(error);
        score.total_error += error;
    }
    score
}

type Readings = [i64; 6];

fn compare(
    case: &str,
    hold_out_odd: bool,
    output: Bounds,
    max_error: u32,
    label: fn(Readings, Readings) -> i64,
) {
    let (mut train, mut test) = (Vec::new(), Vec::new());
    for rank in 0..4096 {
        let x: Readings = std::array::from_fn(|i| (rank >> (2 * (5 - i))) & 3);
        let high = x.map(|v| i64::from(v >= 2));
        let row = Sample {
            x: x.to_vec(),
            y: label(x, high),
        };
        // Withhold entire threshold patterns, including every choice of the
        // low bits. All marginals through five coordinates stay balanced.
        if hold_out_odd && high.iter().sum::<i64>() % 2 == 1 {
            test.push(row);
        } else {
            train.push(row);
        }
    }
    assert_eq!(test.len(), if hold_out_odd { 2048 } else { 0 });

    use Architecture::*;
    for architecture in [Affine, Tree, ErrorTree, Relu, Deep, Boosted, Auto] {
        let config = Config {
            architecture,
            objective: Objective::Size,
            max_error,
        };
        let fit = search(&train, &[U8; 6], output, config).unwrap();
        let report = |request: &str, skip_boosted: bool| {
            print!(
                "{case},{max_error},{},{},{request},",
                train.len(),
                test.len()
            );
            let Some(candidate) = fit
                .ranked
                .iter()
                .find(|c| !skip_boosted || fit.trials[c.trial].architecture != Boosted)
            else {
                println!("no-fit,,,,,,,,,,");
                return;
            };
            let trial = &fit.trials[candidate.trial];
            let model = &candidate.model;
            let (trees, depth) = match model {
                Model::Tree(tree) => (1, tree.depth()),
                Model::Boosted { trees, .. } => (
                    trees.len(),
                    trees.iter().map(|tree| tree.depth()).max().unwrap_or(0),
                ),
                _ => (0, 0),
            };
            let observed = score(model, &train, output);
            assert_eq!(trial.score, Some(observed));
            assert!(observed.max_error <= u64::from(max_error));
            print!(
                "{},{trees},{depth},{},{},{},{},{},",
                trial.architecture.name(),
                trial.size.unwrap(),
                trial.cost.unwrap(),
                observed.exact,
                observed.max_error,
                observed.total_error,
            );
            if test.is_empty() {
                println!(",,");
            } else {
                let s = score(model, &test, output);
                println!("{},{},{}", s.exact, s.max_error, s.total_error);
            }
        };
        // Boosted trials are appended. Removing them preserves the earlier
        // families' duplicate handling, validation and relative rank.
        if architecture == Auto {
            report("previous-auto", true);
        }
        report(architecture.name(), false);
    }
}

fn main() {
    println!(
        "case,budget,train_n,test_n,request,selected,trees,max_tree_depth,bytes,cost,\
         train_exact,train_max,train_total,test_exact,test_max,test_total"
    );
    let count = |_: Readings, high: Readings| high.iter().sum();
    compare("count-full", false, U8, 0, count);
    compare("count", true, U8, 0, count);
    compare("signed", true, I8, 0, |_, [a, b, c, d, e, f]| {
        3 + 9 * a - 7 * b + 5 * c - 5 * d + 3 * e - 2 * f
    });
    compare("pairs", true, I8, 0, |_, [a, b, c, d, e, f]| {
        4 * a * b - 2 * c * d + e * (1 - f)
    });
    compare("jitter", true, U8, 1, |x, high| {
        // Balanced +/-1 perturbation from the six low bits.
        5 + 2 * high.iter().sum::<i64>() + 1 - 2 * (x.iter().sum::<i64>() % 2)
    });
    compare("affine", true, I8, 0, |[a, b, c, d, e, f], _| {
        7 + a + 2 * b + 3 * c - 4 * d + e - f
    });
    // Controls for smaller models. Keep the unused input coordinates so
    // every family sees the same sensor layout and training grid.
    compare("distance-full", false, U8, 0, |x, _| (x[0] - x[1]).abs());
    compare("gate-full", false, U8, 0, |_, h| h[0] * h[1]);
    compare("maximum-full", false, U8, 0, |x, _| {
        x[0].max(x[1]).max(x[2])
    });
    // Third-order parity on the full grid cannot be represented by a sum
    // of depth-two trees. The two labels lie strictly inside the output range.
    compare("parity-full", false, U8, 0, |_, [a, b, c, ..]| {
        1 + (a ^ b ^ c)
    });
}
