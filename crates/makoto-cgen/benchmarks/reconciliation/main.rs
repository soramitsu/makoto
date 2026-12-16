// Reuse the reference implementations and the FFI bindings supplied with the
// package. The driver stages those files beside this one in a temporary tree.
#[allow(dead_code)]
mod corpus {
    include!("selfcheck.rs");

    use std::hint::black_box;
    use std::io::Write;
    use std::time::Instant;

    const ROWS: usize = 1_000_000;
    const CHUNK: usize = 65_535;
    const NAMES: [&str; 3] = ["Makoto", "Rust columns", "Rust receipts"];

    fn median(mut values: Vec<f64>) -> f64 {
        values.sort_unstable_by(f64::total_cmp);
        (values[(values.len() - 1) / 2] + values[values.len() / 2]) * 0.5
    }

    type Times = [Vec<f64>; 3];

    pub fn run(samples: usize) -> bool {
        check(600, 200_000);

        let mut rng = Rng(0x0123_4567_89ab_cdef);
        let rows: Vec<_> = (0..ROWS).map(|_| rng.retail_receipt()).collect();
        let cols = columns(&rows);
        let expected = prefix_sums(&rows);
        let makoto = || {
            let mut totals = ffi::Totals::default();
            let input = black_box(&cols);
            for lo in (0..ROWS).step_by(CHUNK) {
                let hi = (lo + CHUNK).min(ROWS);
                let outcome = ffi::record_batch(&mut totals, input, lo, hi);
                assert_eq!((outcome.accepted, outcome.code), ((hi - lo) as u64, 0));
            }
            mk_sums(&totals)
        };
        let rust_columns = || {
            let mut sums = Sums::default();
            let input = black_box(&cols);
            for lo in (0..ROWS).step_by(CHUNK) {
                let hi = (lo + CHUNK).min(ROWS);
                assert_eq!(ref_record(&mut sums, input, lo, hi), (hi - lo, 0));
            }
            sums
        };
        let rust_rows = || {
            let mut totals = PeriodTotals::default();
            for block in black_box(&rows).chunks(CHUNK) {
                assert_eq!(port_record_batch(&mut totals, block), (block.len(), 0));
            }
            rust_sums(&totals)
        };
        let arms: [&dyn Fn() -> Sums; 3] = [&makoto, &rust_columns, &rust_rows];
        let init = || std::array::from_fn(|_| Vec::with_capacity(samples));
        let mut times: Times = init();
        #[cfg(thread_cpu)]
        let mut cpu: Times = init();
        // Each block of six trials uses every permutation, balancing both
        // position in the trial and the preceding implementation.
        let orders = [
            [0, 1, 2],
            [1, 2, 0],
            [2, 0, 1],
            [0, 2, 1],
            [2, 1, 0],
            [1, 0, 2],
        ];
        for i in 0..samples + orders.len() {
            for arm in orders[i % orders.len()] {
                #[cfg(thread_cpu)]
                let before = timing::thread_ns();
                let start = Instant::now();
                let result = black_box(arms[arm]());
                let ns = start.elapsed().as_nanos() as f64;
                #[cfg(thread_cpu)]
                let elapsed_cpu = {
                    let after = timing::thread_ns();
                    assert!(before > 0 && after > before, "thread CPU clock failed");
                    after - before
                };
                assert_eq!(result, expected, "{}", NAMES[arm]);
                if i >= orders.len() {
                    assert!(ns > 0.0, "clock did not advance");
                    times[arm].push(ns);
                    #[cfg(thread_cpu)]
                    cpu[arm].push(elapsed_cpu as f64);
                }
            }
        }
        // Keep file I/O outside the timed trials. The first measured trial
        // follows one complete cycle of warm-ups and starts at orders[0].
        if let Some(path) = std::env::args_os().nth(2) {
            let mut out = std::io::BufWriter::new(std::fs::File::create_new(path).unwrap());
            write!(
                out,
                "trial,order,receipts,makoto_ns,rust_columns_ns,rust_receipts_ns"
            )
            .unwrap();
            #[cfg(thread_cpu)]
            write!(
                out,
                ",makoto_cpu_ns,rust_columns_cpu_ns,rust_receipts_cpu_ns"
            )
            .unwrap();
            writeln!(out).unwrap();
            for i in 0..samples {
                let order = orders[i % orders.len()]
                    .map(|j| ["M", "C", "R"][j])
                    .concat();
                write!(
                    out,
                    "{},{order},{ROWS},{},{},{}",
                    i + 1,
                    times[0][i],
                    times[1][i],
                    times[2][i]
                )
                .unwrap();
                #[cfg(thread_cpu)]
                write!(out, ",{},{},{}", cpu[0][i], cpu[1][i], cpu[2][i]).unwrap();
                writeln!(out).unwrap();
            }
            out.flush().unwrap();
        }
        println!("{samples} samples x {ROWS} receipts, {CHUNK} rows per full chunk");
        println!("all seven totals agree: {expected:?}");
        let faster = summarize("wall", &times, orders.len());
        #[cfg(thread_cpu)]
        {
            println!("Thread CPU time (diagnostic only)");
            summarize("thread CPU", &cpu, orders.len());
        }
        faster
    }

    fn summarize(clock: &str, times: &Times, cycle_len: usize) -> bool {
        let samples = times[0].len();
        for (name, values) in NAMES.iter().zip(times) {
            println!(
                "{name}: median {:.3} {clock} ns/receipt",
                median(values.clone()) / ROWS as f64
            );
        }
        let mut faster = false;
        for arm in 1..times.len() {
            let ratios: Vec<_> = times[arm]
                .iter()
                .zip(&times[0])
                .map(|(r, m)| r / m)
                .collect();
            let wins = ratios.iter().filter(|ratio| **ratio > 1.0).count();
            let cycles = ratios.chunks_exact(cycle_len);
            let cycle_count = cycles.len();
            let cycle_wins = cycles.filter(|cycle| median(cycle.to_vec()) > 1.0).count();
            let speedup = median(ratios);
            if arm == 1 {
                faster = speedup > 1.0 && wins > samples / 2;
            }
            println!(
                "Makoto vs {}: median paired speedup {speedup:.6}x, faster {wins}/{samples}",
                NAMES[arm]
            );
            println!("  median above 1.0 in {cycle_wins}/{cycle_count} balanced cycles");
        }
        faster
    }
}

fn main() {
    if !corpus::run(std::env::args().nth(1).unwrap().parse().unwrap()) {
        std::process::exit(2);
    }
}
