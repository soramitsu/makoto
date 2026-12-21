//! Time an actual call to the native target API, including model destruction.
//! This separate check uses the same Q48 box and offset as the full trials.
#![allow(dead_code)]
mod minimize;

#[no_mangle]
pub extern "C" fn stop_at(
    dimension: usize,
    budget: usize,
    ceiling: u64,
    objective: extern "C" fn(*const f64) -> f64,
) -> isize {
    const SCALE: u64 = 1 << 48;
    const OFFSET: i128 = 1024 * SCALE as i128;
    let mut row = vec![0.; dimension];
    let spans = vec![u128::from(SCALE - 1); dimension];
    let result = minimize::minimize(&spans, budget, Some(ceiling.into()), |x| {
        for (out, &v) in row.iter_mut().zip(x) {
            *out = (v as u64 as f64) * (10. / (SCALE - 1) as f64) - 5.;
        }
        let q = objective(row.as_ptr()) * SCALE as f64;
        if !q.is_finite() || q <= -OFFSET as f64 || q >= (1u128 << 126) as f64 || q.fract() != 0. {
            return Err("invalid Q48 cost".into());
        }
        Ok((OFFSET + q as i128) as u128)
    });
    match result {
        Ok(r) if r.stop == minimize::Stop::Target => r.evaluations as isize,
        Ok(r) if r.stop == minimize::Stop::Budget => -(r.evaluations as isize),
        _ => 0,
    }
}
