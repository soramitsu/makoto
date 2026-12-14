// The same ffi::record_batch and ref_record used by the three-arm benchmark.
// This comparison measures two column implementations on independent batches.
#[allow(dead_code)]
mod corpus {
    include!("selfcheck.rs");

    use std::hint::black_box;
    use std::io::{BufWriter, Write};
    use std::time::Instant;

    const ROWS: usize = 1_000_000;
    const CHUNK: usize = 65_535;
    const BLOCKS: usize = ROWS.div_ceil(CHUNK);
    const ORDERS: [&str; 4] = ["MR", "RM", "RM", "MR"];

    #[derive(Clone, Copy)]
    enum Mix {
        Retail,
        Balanced,
        Payment95,
        Maintenance95,
        Carry,
        Mismatch,
        Overflow,
    }

    impl Mix {
        fn receipt(self, rng: &mut Rng) -> Receipt {
            let maintenance = match self {
                Mix::Retail | Mix::Mismatch | Mix::Overflow => return rng.retail_receipt(),
                Mix::Balanced | Mix::Carry => rng.next() % 2 == 0,
                Mix::Payment95 => rng.next() % 20 == 0,
                Mix::Maintenance95 => rng.next() % 20 != 0,
            };
            if matches!(self, Mix::Carry) {
                let s = rng.next();
                let n = rng.next();
                return if maintenance {
                    // Divide by s+1 in u128 to include both endpoints even at u64::MAX.
                    rng.maintenance(s, (u128::from(n) % (u128::from(s) + 1)) as u64)
                } else {
                    rng.payment(s, n.max(1))
                };
            }
            // Only the kind probability differs from the fixture's retail distribution.
            if maintenance {
                let s = [100, 200, 300, 500, 1000][(rng.next() % 5) as usize];
                let c = if rng.next() % 10 == 0 {
                    rng.next() % s
                } else {
                    s
                };
                rng.maintenance(s, c)
            } else {
                let n = 1 + rng.next() % 3;
                let c = if rng.next() % 3 == 0 { 0 } else { n * 10 };
                rng.payment(c, n)
            }
        }
    }

    // Each trace preserves both outcome fields and every post-call accumulator.
    type Trace = (usize, u8, Sums);
    type Seeds = [Sums; BLOCKS];

    #[inline(always)]
    fn apply<const MAKOTO: bool>(c: &ffi::Columns, lo: usize, hi: usize, seed: Sums) -> Trace {
        if MAKOTO {
            let mut t = mk_totals(&seed);
            let out = ffi::record_batch(&mut t, c, lo, hi);
            (out.accepted as usize, out.code, mk_sums(&t))
        } else {
            let mut t = seed;
            let (accepted, code) = ref_record(&mut t, c, lo, hi);
            (accepted, code, t)
        }
    }

    #[inline(never)]
    fn batch<const MAKOTO: bool>(c: &ffi::Columns, seeds: &Seeds) -> [Trace; BLOCKS] {
        std::array::from_fn(|block| {
            let lo = block * CHUNK;
            apply::<MAKOTO>(c, lo, (lo + CHUNK).min(ROWS), seeds[block])
        })
    }

    fn exercise(
        name: &str,
        mix: Mix,
        samples: usize,
        proofs: &mut impl Write,
        times: &mut impl Write,
    ) {
        let mut rng = Rng(0x0123_4567_89ab_cdef);
        let mut cols = ffi::Columns::default();
        let mut seeds = Seeds::default();
        let expected: [Trace; BLOCKS] = std::array::from_fn(|block| {
            let lo = block * CHUNK;
            let hi = (lo + CHUNK).min(ROWS);
            let mut receipts: Vec<_> = (lo..hi).map(|_| mix.receipt(&mut rng)).collect();
            let code = match mix {
                Mix::Mismatch => {
                    let mut row = rng.payment(10, 1);
                    row.assessment.as_mut().unwrap().fee_minor = 11;
                    *receipts.last_mut().unwrap() = row;
                    3
                }
                Mix::Overflow => {
                    *receipts.last_mut().unwrap() = rng.payment(1, 1);
                    5
                }
                _ => 0,
            };
            let count = receipts.len() - usize::from(code != 0);
            let mut sums = prefix_sums(&receipts[..count]);
            if code == 5 {
                // The last payment fails only on the final wide addition. Its
                // counter and qualifying count must also remain uncommitted.
                seeds[block].6 = u128::MAX - sums.6;
                sums.6 = sums.6.checked_add(seeds[block].6).unwrap();
            }
            for r in &receipts {
                push_row(&mut cols, r);
            }
            if code != 0 {
                for arm in [apply::<true>, apply::<false>] {
                    assert_eq!(arm(&cols, lo, hi - 1, seeds[block]), (count, 0, sums));
                    assert_eq!(arm(&cols, hi - 1, hi, sums), (0, code, sums));
                }
            }
            writeln!(
                proofs,
                "{name},{lo},{hi},{count},{code},{},{},{},{},{},{},{},{}",
                seeds[block].6, sums.0, sums.1, sums.2, sums.3, sums.4, sums.5, sums.6
            )
            .unwrap();
            (count, code, sums)
        });

        let arms = [batch::<true>, batch::<false>];
        for arm in arms {
            assert_eq!(arm(&cols, &seeds), expected, "prefix mismatch for {name}");
        }
        // Each arm sees both positions twice per cycle. Preserve timings
        // without printing, writing files or comparing snapshots on the clock.
        let mut measured = Vec::with_capacity(samples);
        for i in 0..samples + ORDERS.len() {
            let order = ORDERS[i % ORDERS.len()];
            let mut clock = [(0, 0); 2];
            for who in order.bytes() {
                let index = usize::from(who == b'R');
                let arm = arms[index];
                let before = timing::thread_ns();
                let start = Instant::now();
                let trace = black_box(arm(black_box(&cols), black_box(&seeds)));
                let wall = start.elapsed().as_nanos();
                let after = timing::thread_ns();
                assert_eq!(trace, expected, "changed snapshot for {name}");
                assert!(before > 0 && after > before && wall > 0);
                clock[index] = (wall, after - before);
            }
            if i >= ORDERS.len() {
                measured.push((order, clock));
            }
        }
        for (i, (order, [(mw, mc), (rw, rc)])) in measured.into_iter().enumerate() {
            writeln!(times, "{name},{},{order},{mw},{rw},{mc},{rc}", i + 1).unwrap();
        }
    }

    fn output(name: &str) -> impl Write {
        BufWriter::new(std::fs::File::create_new(name).unwrap())
    }

    pub fn run(samples: usize) {
        assert!(samples > 0 && samples % ORDERS.len() == 0);
        let mut sums = output("prefixes.csv");
        let mut times = output("trials.csv");
        writeln!(sums, "mix,lo,hi,accepted,code,initial_fees,maintenance,scheduled,collected,waived,payments,qualifying,fees").unwrap();
        writeln!(
            times,
            "mix,trial,order,makoto_ns,rust_ns,makoto_cpu_ns,rust_cpu_ns"
        )
        .unwrap();
        for (name, mix) in [
            ("retail", Mix::Retail),
            ("balanced", Mix::Balanced),
            ("payment95", Mix::Payment95),
            ("maintenance95", Mix::Maintenance95),
            ("carry", Mix::Carry),
            ("mismatch", Mix::Mismatch),
            ("overflow", Mix::Overflow),
        ] {
            exercise(name, mix, samples, &mut sums, &mut times);
            sums.flush().unwrap();
            times.flush().unwrap();
            println!("{name} {samples} pairs, {BLOCKS} batches per arm, all snapshots agree");
        }
    }
}

fn main() {
    corpus::run(std::env::args().nth(1).unwrap().parse().unwrap());
}
