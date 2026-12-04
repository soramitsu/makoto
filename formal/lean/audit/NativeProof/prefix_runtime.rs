// The included fragments are the complete production directions, Case,
// Cuts, traversal and Differences methods. The search hint is deliberately
// replaceable; the unchanged output rows are the acceptance boundary.
use std::sync::atomic::{AtomicUsize, Ordering};
static EVENTS: [AtomicUsize; 4] = [const { AtomicUsize::new(0) }; 4];
fn event(index: usize) {
    EVENTS[index].fetch_add(1, Ordering::Relaxed);
}
mod search {
    pub(super) fn refute(_: &[Vec<i128>]) -> Option<()> {
        None
    }
}
mod lower_prefix {
    include!(env!("PREFIX_DIFFERENCE"));
}
mod lower {
    use std::collections::{BTreeMap, HashMap, VecDeque};
    type Id = usize;
    type Row = Vec<i128>;
    type Branch = Vec<Row>;
    type Result<T> = std::result::Result<T, String>;
    const TYPE: &str = "wrong type";
    const LIMIT: &str = "budget";
    const OVERFLOW: &str = "overflow";
    const MAX_STEPS: usize = 65536;
    const MAX_BRANCHES: usize = 128;
    const MAX_ROWS: usize = 128;
    include!(env!("PREFIX_FORMULA"));
    include!(env!("PREFIX_METHODS"));

    pub(super) fn examples() {
        use Formula::{Nonnegative as N, Or};
        let run = |fs: Vec<Formula>, roots, mut cuts: Cuts, reason: usize| {
            for e in &super::EVENTS {
                e.store(0, super::Ordering::Relaxed);
            }
            let output = expand_with_cuts(&fs, roots, &mut cuts).unwrap();
            assert!(super::EVENTS[reason].load(super::Ordering::Relaxed) > 0);
            println!("{output:?}");
        };
        run(
            vec![N(vec![0, 1]), N(vec![-1, -1])],
            vec![(0, true), (1, true)],
            Cuts::None,
            0,
        );
        run(
            vec![N(vec![3, 2, -3]), N(vec![-4, 1, 2])],
            vec![(0, false), (1, true)],
            Cuts::None,
            1,
        );
        run(
            vec![
                N(vec![0, 1, 0]),
                N(vec![0, 0, 1]),
                Or(0, 1),
                N(vec![2, 0, 1]),
            ],
            vec![(2, true), (3, true)],
            Cuts::Replay(&[1]),
            2,
        );
        run(
            vec![
                N(vec![0, 1, -1, 0, 0, 0]),
                N(vec![0, 0, 1, -1, 0, 0]),
                N(vec![-1, -1, 0, 1, 0, 0]),
                N(vec![0, 0, 0, 0, 1, 0]),
                N(vec![0, 0, 0, 0, 0, 1]),
                Or(3, 4),
            ],
            vec![(5, true), (0, true), (1, true), (2, true)],
            Cuts::None,
            3,
        );
        let extreme = expand_with_cuts(
            &[N(vec![i128::MIN, i128::MIN])],
            vec![(0, false)],
            &mut Cuts::None,
        );
        assert!(extreme.is_err());
        // A replayed cut can also stop before any arithmetic atom is recorded.
        run(
            vec![N(vec![0, 1, 0]), N(vec![0, 0, 1]), Or(0, 1)],
            vec![(2, true)],
            Cuts::Replay(&[1]),
            2,
        );
        let mut gcd_inputs = vec![
            vec![-1, 2, -4],
            vec![0, 0, 0],
            vec![-3, 6, 5],
            vec![i128::MAX, i128::MIN, 0],
            vec![i128::MIN, 0, i128::MIN],
        ];
        for row in &mut gcd_inputs {
            reduce_integer_row(row);
        }
        println!("{gcd_inputs:?}");
        let ctx = Context {
            width: 4,
            columns: BTreeMap::from([(2, (2, ())), (7, (1, ()))]),
        };
        println!("{:?}", project(vec![vec![vec![5, 2, -3, 0]]], &ctx));
        println!("{:?}", project(vec![], &ctx));
        let feasible = [
            N(vec![-1, 1, -1, 0, 0, 0]),
            N(vec![0, 0, 1, -1, 0, 0]),
            N(vec![0, 0, 0, 1, 0, 0]),
            N(vec![0, 0, 0, 0, 1, 0]),
            N(vec![0, 0, 0, 0, 0, 1]),
            Or(3, 4),
        ];
        let leaves = expand_with_cuts(
            &feasible,
            vec![(5, true), (0, true), (1, true), (2, true)],
            &mut Cuts::None,
        )
        .unwrap();
        println!("{leaves:?}");
        let mut produced = Vec::new();
        let fs = [
            Formula::Constant(true),
            Formula::Not(0),
            Formula::And(0, 1),
            Formula::Iff(0, 1),
        ];
        let _ = expand_with_cuts(&fs, vec![(1, false)], &mut Cuts::Produce(&mut produced)).unwrap();
    }
}
fn main() {
    lower::examples();
}
