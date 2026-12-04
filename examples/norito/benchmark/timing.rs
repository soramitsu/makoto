//! Common timing and input stream for the native Norito comparisons.
use std::{hint::black_box, time::Instant};

unsafe extern "C" {
    fn benchmark_thread_cpu_ns() -> u64;
    fn benchmark_prepare_thread() -> i32;
}

pub(crate) fn prepare_thread() {
    assert_eq!(
        unsafe { benchmark_prepare_thread() },
        0,
        "benchmark thread setup"
    );
    #[cfg(target_os = "macos")]
    println!("Both implementations use the same user-initiated scheduling class");
}

pub(crate) struct Sample {
    wall_ns: f64,
    cpu_ns: f64,
    sum: u64,
}

pub(crate) fn time(iterations: usize, mut operation: impl FnMut(usize) -> u64) -> Sample {
    let mut check = 0u64;
    // The timer adapter has no inputs and reads only this calling thread’s clock.
    let cpu = unsafe { benchmark_thread_cpu_ns() };
    let clock = Instant::now();
    for i in 0..iterations {
        check = check.wrapping_add(operation(i));
    }
    let nanos = clock.elapsed().as_secs_f64() * 1e9;
    let cpu_nanos = unsafe { benchmark_thread_cpu_ns() } - cpu;
    Sample {
        wall_ns: nanos / iterations as f64,
        cpu_ns: cpu_nanos as f64 / iterations as f64,
        sum: check,
    }
}

fn median(mut values: Vec<f64>) -> f64 {
    values.sort_by(f64::total_cmp);
    let mid = values.len() / 2;
    if values.len() % 2 == 1 {
        values[mid]
    } else {
        (values[mid - 1] + values[mid]) / 2.0
    }
}

// Keep each alternating pair together. On a busy host the difference
// between two independent medians can hide how often either writer won.
fn paired_savings(rust: &[f64], makoto: &[f64]) -> (usize, f64) {
    assert_eq!(rust.len(), makoto.len());
    let differences: Vec<_> = rust.iter().zip(makoto).map(|(r, m)| r - m).collect();
    let wins = differences.iter().filter(|&&ns| ns > 0.0).count();
    (wins, median(differences))
}

pub(crate) fn compare_crc<const N: usize>(
    samples: usize,
    mib: usize,
    rust: impl Fn(&[u8]) -> u64,
    makoto: impl Fn(&[u8]) -> u64,
) {
    fn sample_crc<const N: usize>(count: usize, crc: impl Fn(&[u8]) -> u64) -> Sample {
        let mut data = [0x5au8; N];
        time(count, |i| {
            data[..8].copy_from_slice(&(i as u64).to_le_bytes());
            black_box(crc(black_box(&data)))
        })
    }
    compare::<N>(
        samples,
        mib,
        |count| sample_crc::<N>(count, &rust),
        |count| sample_crc::<N>(count, &makoto),
    );
}

pub(crate) fn compare<const N: usize>(
    samples: usize,
    mib: usize,
    rust: impl Fn(usize) -> Sample,
    makoto: impl Fn(usize) -> Sample,
) {
    compare_size(N, samples, mib, rust, makoto);
}

pub(crate) fn compare_size(
    bytes: usize,
    samples: usize,
    mib: usize,
    rust: impl Fn(usize) -> Sample,
    makoto: impl Fn(usize) -> Sample,
) {
    // Empty text still produces a complete frame. Use the same operation
    // count as one-byte text so that the sample has a defined duration.
    let count = mib * 1024 * 1024 / bytes.max(1);
    let warm = count.min(1024);
    assert_eq!(rust(warm).sum, makoto(warm).sum);
    let mut rust_ns = Vec::with_capacity(samples);
    let mut makoto_ns = Vec::with_capacity(samples);
    let mut rust_cpu = Vec::with_capacity(samples);
    let mut makoto_cpu = Vec::with_capacity(samples);
    let mut sum = 0;
    for i in 0..samples {
        let (r, m) = if i % 2 == 0 {
            (rust(count), makoto(count))
        } else {
            let m = makoto(count);
            (rust(count), m)
        };
        assert_eq!(r.sum, m.sum);
        sum = r.sum;
        rust_ns.push(r.wall_ns);
        makoto_ns.push(m.wall_ns);
        rust_cpu.push(r.cpu_ns);
        makoto_cpu.push(m.cpu_ns);
    }
    for (clock, rust, makoto) in [
        ("elapsed", rust_ns, makoto_ns),
        ("thread", rust_cpu, makoto_cpu),
    ] {
        let (wins, saved) = paired_savings(&rust, &makoto);
        let (r, m) = (median(rust), median(makoto));
        let per_byte = |ns: f64| {
            if bytes == 0 {
                String::from("n/a")
            } else {
                format!("{:.4}", ns / bytes as f64)
            }
        };
        println!(
            "{bytes:6} {count:10} {clock:>7} {m:13.2} {r:13.2} {:>12} {:>12} {:8.2} {wins}/{samples} {saved:+.2} {sum}",
            per_byte(m),
            per_byte(r),
            m / r
        );
    }
}

#[cfg(test)]
mod tests {
    use super::paired_savings;

    #[test]
    fn pairs_stay_together_even_when_independent_medians_disagree() {
        assert_eq!(paired_savings(&[100., 2., 3.], &[101., 1., 2.]), (2, 1.));
        assert_eq!(paired_savings(&[10., 100., 11.], &[20., 99., 10.]), (2, 1.));
    }

    #[test]
    fn ties_are_not_wins_and_even_samples_use_both_middle_values() {
        assert_eq!(paired_savings(&[2., 7.], &[2., 11.]), (0, -2.));
    }
}
