//! Both the synthetic check and the recording benchmark use the same designs.
use makoto_learn::extrema::series::multiscale::pilot::Sampling;

pub fn sampling() -> Result<Sampling, String> {
    let flag = |name: &str| std::env::args().any(|arg| arg == name);
    match (
        flag("--paired"),
        flag("--sparse-pairs"),
        flag("--uniform-lags"),
    ) {
        (false, false, false) => Ok(Sampling::Uniform),
        (true, false, false) => Ok(Sampling::Paired),
        (false, true, false) => Ok(Sampling::Sparse),
        (false, false, true) => Ok(Sampling::UniformLags),
        _ => Err("choose only one of --paired, --sparse-pairs and --uniform-lags".into()),
    }
}
