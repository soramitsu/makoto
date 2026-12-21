//! Compile only the production optimizer and a small Python callback adapter.
//! No Makoto compiler, generated code or proof replay enters the timer.
#[allow(dead_code)]
#[path = "../../../crates/makoto-learn/src/minimize.rs"]
mod backend;

// The callback borrows a fixed buffer for the duration of each call.
// Apply the same Q48-to-box conversion as Trial.grid, in that order.
// Q48 values have already been rounded by the common benchmark objective.
// BBOB function offsets are in [-1000, 1000]. Translate them above zero so
// the optimizer cannot terminate at a spurious lower bound.
#[no_mangle]
pub extern "C" fn search_box(
    dimension: usize,
    budget: usize,
    objective: extern "C" fn(*const f64) -> f64,
) -> usize {
    const SCALE: u64 = 1 << 48;
    const OFFSET: i128 = 1024 * SCALE as i128;
    let mut row = vec![0f64; dimension];
    let maxes = vec![u128::from(SCALE - 1); dimension];
    let result = backend::minimize(&maxes, budget, None, |x| {
        for (out, &v) in row.iter_mut().zip(x) {
            *out = (v as u64 as f64) * (10. / (SCALE - 1) as f64) - 5.;
        }
        let q = objective(row.as_ptr()) * SCALE as f64;
        if !q.is_finite() || q <= -OFFSET as f64 || q >= (1u128 << 126) as f64 || q.fract() != 0. {
            return Err("invalid Q48 cost".into());
        }
        Ok((OFFSET + q as i128) as u128)
    });
    result.map_or(0, |r| r.evaluations)
}
