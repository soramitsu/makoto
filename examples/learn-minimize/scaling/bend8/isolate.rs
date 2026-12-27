//! Time five 640D searches in one independently compiled solver.
//! The Makoto planner rotates the library order outside the measured region.
#![allow(dead_code)]

mod minimize;

use std::hint::black_box;
use std::sync::OnceLock;
use std::time::Instant;

const D: usize = 640;
const BUDGET: usize = 256;
const RUNS: usize = 5;

#[no_mangle]
pub extern "C" fn time_replay() -> u64 {
    static VALUES: OnceLock<Vec<u128>> = OnceLock::new();
    let values = VALUES.get_or_init(|| {
        // overhead.sh --prepare writes five 320D rows followed by five 640D rows.
        let bytes = include_bytes!("costs.bin");
        assert_eq!(bytes.len(), 2 * RUNS * BUDGET * 16);
        bytes[bytes.len() / 2..]
            .chunks_exact(16)
            .map(|word| u128::from_le_bytes(word.try_into().unwrap()))
            .collect()
    });
    let start = Instant::now();
    for row in values.chunks_exact(BUDGET) {
        let mut costs = row.iter();
        let run = minimize::minimize(&vec![(1 << 48) - 1; D], BUDGET, None, |x| {
            black_box(x);
            Ok(*costs.next().unwrap())
        })
        .unwrap();
        assert_eq!(run.evaluations, BUDGET);
        black_box(run);
    }
    start.elapsed().as_nanos() as u64
}
