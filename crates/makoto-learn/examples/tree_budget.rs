//! Reproduce the shallow tree comparison in docs/learn-algorithms.md.
//! This survey probe uses the public Rust fitter. It does not time or verify code.
use makoto_learn::{search, Architecture, Bounds, Config, Model, Objective, Sample, Tree};

const BYTE: Bounds = Bounds { min: 0, max: 255 };
const BIT: Bounds = Bounds { min: 0, max: 1 };

// Keep up to two levels of the existing tests. Can a constant replace
// each remaining subtree within the allowed error on the rows reaching it?
fn prunable(t: &Tree, rows: &[&Sample], error: i64, remaining: usize) -> bool {
    let Tree::Split {
        feature,
        threshold,
        left,
        right,
    } = t
    else {
        return true;
    };
    if remaining == 0 {
        let low = rows.iter().map(|s| s.y).min().unwrap();
        let high = rows.iter().map(|s| s.y).max().unwrap();
        return high - low <= 2 * error;
    }
    let (a, b): (Vec<_>, Vec<_>) = rows
        .iter()
        .copied()
        .partition(|s| s.x[*feature] <= *threshold);
    prunable(left, &a, error, remaining - 1) && prunable(right, &b, error, remaining - 1)
}

// Independent check on eight-point tables. Try all boundaries after which
// one more interval suffices, for up to four consecutive constant leaves.
fn feasible(rows: &[Sample], error: i64) -> bool {
    let mut reachable = [false; 9];
    reachable[0] = true;
    for _ in 0..4 {
        for start in (0..rows.len()).rev() {
            if !reachable[start] {
                continue;
            }
            let (mut lo, mut hi) = (rows[start].y, rows[start].y);
            for (j, row) in rows.iter().enumerate().skip(start) {
                lo = lo.min(row.y);
                hi = hi.max(row.y);
                if hi - lo > 2 * error {
                    break;
                }
                reachable[j + 1] = true;
            }
        }
    }
    reachable[rows.len()]
}

#[derive(Default)]
struct Counts {
    tables: usize,
    bounded: usize,
    shallow: usize,
    pruned: usize,
    fitted: usize,
    auto: usize,
    cheaper: usize,
    no_extra_error: usize,
}

impl Counts {
    fn record(&mut self, rows: &[Sample], domain: Bounds, error: u32, possible: bool) {
        let config = Config {
            architecture: Architecture::Auto,
            objective: Objective::Latency,
            max_error: error,
        };
        let bounds = vec![domain; rows[0].x.len()];
        let fit = search(rows, &bounds, BYTE, config).unwrap();
        // A deeper trial can collapse identical children. Inspect actual trees.
        let trees: Vec<_> = fit
            .ranked
            .iter()
            .filter_map(|c| match &c.model {
                Model::Tree(t) if fit.trials[c.trial].architecture == Architecture::Tree => Some(t),
                _ => None,
            })
            .collect();
        let refs: Vec<_> = rows.iter().collect();

        let shallow = trees.iter().any(|t| t.depth() <= 2);
        let pruned = trees
            .iter()
            .any(|t| prunable(t, &refs, i64::from(error), 2));
        assert!((!shallow || pruned) && (!pruned || possible));
        // Retain the bounded trial even if it duplicated a greedy tree.
        let bounded = fit
            .trials
            .iter()
            .find(|t| t.architecture == Architecture::ErrorTree)
            .unwrap();
        let score = bounded.score.expect("bounded fit on this family");
        assert!(score.max_error <= u64::from(error));
        assert_eq!(bounded.capacity <= 2, possible);
        // The new proposal is appended after the original families. Skipping
        // it preserves their exact order and duplicate handling.
        let best = fit.ranked.iter().map(|c| &fit.trials[c.trial]).find(|t| {
            !matches!(
                t.architecture,
                Architecture::ErrorTree | Architecture::Boosted
            )
        });
        self.tables += 1;
        self.bounded += usize::from(bounded.capacity <= 2);
        self.shallow += usize::from(shallow);
        self.pruned += usize::from(pruned);
        self.fitted += usize::from(!trees.is_empty());
        self.auto += usize::from(best.is_some());
        if let Some(trial) = best.filter(|t| bounded.cost.unwrap() < t.cost.unwrap()) {
            let baseline = trial.score.unwrap();
            self.cheaper += 1;
            self.no_extra_error += usize::from(
                score.max_error <= baseline.max_error && score.total_error <= baseline.total_error,
            );
        }
    }

    fn report(&self, case: &str) {
        println!(
            "{case},{},{},{},{},{},{},{},{}",
            self.tables,
            self.bounded,
            self.shallow,
            self.pruned,
            self.fitted,
            self.auto,
            self.cheaper,
            self.no_extra_error
        );
    }
}

fn main() {
    println!("family,tables,bounded_d2,tree_d2,pruned_d2,tree_any,auto_any,bounded_cheaper,cheaper_no_extra_error");
    let mut bands = Counts::default();
    for a in 1..16 {
        for b in a + 1..16 {
            for c in b + 1..16 {
                let rows: Vec<_> = (0..256)
                    .map(|x| Sample {
                        x: vec![x],
                        y: [a, b, c].iter().filter(|&&t| x >= 16 * t).count() as i64,
                    })
                    .collect();
                bands.record(&rows, BYTE, 0, true);
            }
        }
    }
    bands.report("four_bands");

    let mut tables = Counts::default();
    for table in 0..65536 {
        let rows: Vec<_> = (0..8)
            .map(|x| Sample {
                x: vec![x],
                y: (table >> (2 * x)) & 3,
            })
            .collect();
        tables.record(&rows, BYTE, 1, feasible(&rows, 1));
    }
    tables.report("eight_levels");

    let mut pairs = Counts::default();
    for a in 0..9 {
        for b in a + 1..9 {
            let rows: Vec<_> = (0..512)
                .map(|i| {
                    let x: Vec<i64> = (0..9).map(|k| (i >> k) & 1).collect();
                    Sample { y: x[a] ^ x[b], x }
                })
                .collect();
            // Splitting first on a, then on b, always suffices.
            pairs.record(&rows, BIT, 0, true);
        }
    }
    pairs.report("two_of_nine_xor");
}
