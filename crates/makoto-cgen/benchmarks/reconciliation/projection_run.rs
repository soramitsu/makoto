//! Exercise the same bounded caller against the emitted Makoto object
//! and the matched Rust implementation. The baseline materializes both
//! the original typed input and every column before calling either kernel.
#[allow(dead_code)]
#[path = "."]
mod corpus {
    include!("selfcheck.rs");
    include!("checked.rs");
    mod projection;

    use projection::LIMIT;
    use std::hint::black_box;
    use std::io::{self, Write};
    use std::time::Instant;

    const SEED: u64 = 0x0123_4567_89ab_cdef;
    const ROWS: usize = 1_000_000;
    const EXPECTED: Sums = (
        199782, 83800600, 79651843, 4148757, 800218, 1599865, 10690050,
    );

    fn original<const MAKOTO: bool>(seed: u64, len: usize) -> Sums {
        let mut rng = Rng(seed);
        let rows: Vec<_> = (0..len).map(|_| rng.retail_receipt()).collect();
        let cols = columns(&rows);
        if MAKOTO {
            let mut t = ffi::Totals::default();
            assert_eq!(ffi::record_all(&mut t, &cols, LIMIT), (len, 0));
            mk_sums(&t)
        } else {
            let mut t = Sums::default();
            for lo in (0..len).step_by(LIMIT) {
                let hi = (lo + LIMIT).min(len);
                assert_eq!(ref_record(&mut t, &cols, lo, hi), (hi - lo, 0));
            }
            t
        }
    }

    fn bounded<const MAKOTO: bool>(seed: u64, len: usize) -> Sums {
        let mut rng = Rng(seed);
        let get = |_| rng.retail_receipt();
        if MAKOTO {
            let mut t = ffi::Totals::default();
            let result = projection::record(&mut t, len, LIMIT, get).unwrap();
            assert_eq!(result, (len, 0));
            mk_sums(&t)
        } else {
            let mut t = Sums::default();
            let result =
                projection::batches(len, LIMIT, get, |c| ref_record(&mut t, c, 0, c.kind.len()))
                    .unwrap();
            assert_eq!(result, (len, 0));
            t
        }
    }

    fn measure(pairs: usize) {
        assert!((8..=120).contains(&pairs) && pairs % 4 == 0);
        let arms = [
            original::<true>,
            original::<false>,
            bounded::<true>,
            bounded::<false>,
        ];
        let names = ["old-makoto", "old-rust", "stream-makoto", "stream-rust"];
        let orders = [[0, 1, 3, 2], [1, 2, 0, 3], [2, 3, 1, 0], [3, 0, 2, 1]];
        let mut results = Vec::with_capacity(4 * pairs);
        for i in 0..pairs + 4 {
            for (pos, arm) in orders[i % 4].into_iter().enumerate() {
                let run: fn(u64, usize) -> Sums = arms[arm];
                let before = timing::thread_ns();
                let start = Instant::now();
                let sums = black_box(run(black_box(SEED), black_box(ROWS)));
                let ns = start.elapsed().as_nanos();
                let after = timing::thread_ns();
                assert!(before > 0 && after > before);
                assert_eq!(sums, EXPECTED);
                if i >= 4 {
                    results.push((i - 4, pos, arm, ns, after - before, sums));
                }
            }
        }
        let header = "pair,case,order,arm,ns,rows,m,scheduled,collected,waived,p,qualifying,fees";
        println!("{header}");
        eprintln!("{header}");
        for (i, pos, arm, ns, cpu, (m, s, c, w, p, q, f)) in results {
            println!(
                "{i},retail,{pos},{},{ns},{ROWS},{m},{s},{c},{w},{p},{q},{f}",
                names[arm]
            );
            eprintln!(
                "{i},retail,{pos},{},{cpu},{ROWS},{m},{s},{c},{w},{p},{q},{f}",
                names[arm]
            );
        }
    }

    // Export initialized prefixes only. The reader reconstructs the input
    // independently and checks the length, order and contents of every one.
    fn observe() {
        let mut out = io::BufWriter::new(io::stdout().lock());
        let mut rng = Rng(SEED);
        let mut pointers = None;
        let mut t = ffi::Totals::default();
        let mut calls = 0usize;
        let result = projection::batches(
            ROWS,
            LIMIT,
            |_| rng.retail_receipt(),
            |c| {
                let n = c.kind.len();
                let word = [
                    &c.scheduled,
                    &c.collected,
                    &c.waived,
                    &c.count,
                    &c.assessed_count,
                    &c.assessed_fee,
                ];
                assert_eq!(n, (ROWS - calls * LIMIT).min(LIMIT));
                assert_eq!(c.flags.len(), n);
                let addr = (c.kind.as_ptr(), word.map(|v| v.as_ptr()), c.flags.as_ptr());
                if let Some(last) = pointers {
                    assert_eq!(addr, last);
                }
                pointers = Some(addr);
                calls += 1;
                out.write_all(&n.to_le_bytes()).unwrap();
                out.write_all(&c.kind.capacity().to_le_bytes()).unwrap();
                for v in word {
                    out.write_all(&v.capacity().to_le_bytes()).unwrap();
                }
                out.write_all(&c.flags.capacity().to_le_bytes()).unwrap();
                out.write_all(&c.kind).unwrap();
                for v in word {
                    assert_eq!(v.len(), n);
                    for x in v {
                        out.write_all(&x.to_le_bytes()).unwrap();
                    }
                }
                out.write_all(&c.flags).unwrap();
                let o = ffi::record_batch(&mut t, c, 0, n);
                (o.accepted as usize, o.code)
            },
        )
        .unwrap();
        assert_eq!(result, (ROWS, 0));
        assert_eq!(mk_sums(&t), EXPECTED);
        assert_eq!(calls, 16);
        out.flush().unwrap();
    }

    fn check_case(rows: &[Receipt], width: usize, opening: Sums, counts: &mut [usize; 8]) {
        let mut expected = opening;
        let n = rows.len();
        let cols = columns(rows);
        let target = if (1..=LIMIT).contains(&width) {
            checked_record(&mut expected, &cols, 0, n)
        } else {
            (0, 7)
        };
        let mut t = mk_totals(&opening);
        let mut read = 0;
        let result = projection::record(&mut t, n, width, |i| {
            assert_eq!(i, read);
            read += 1;
            &rows[i]
        })
        .unwrap();
        assert_eq!(result, target);
        assert_eq!(mk_sums(&t), expected);
        let end = match target {
            (_, 7) => 0,
            (_, 0) => n,
            (k, _) => n.min((k / width + 1) * width),
        };
        assert_eq!(read, end);
        let mut rust = opening;
        let comparison = projection::batches(
            n,
            width,
            |i| &rows[i],
            |c| ref_record(&mut rust, c, 0, c.kind.len()),
        )
        .unwrap();
        assert_eq!((comparison, rust), (target, expected));
        let (k, code) = target;
        if code != 0 && code != 7 {
            let before = t;
            let retry = projection::record(&mut t, n - k, width, |i| &rows[k + i]).unwrap();
            assert_eq!(retry, (0, code));
            assert_eq!(before, t);
        }
        counts[code as usize] += 1;
    }

    fn exercise() {
        let mut counts = [0; 8];
        let zero = Sums::default();
        let mut rng = Rng(SEED);
        let mut total_bytes = 0;
        for n in [
            0,
            1,
            LIMIT - 1,
            LIMIT,
            LIMIT + 1,
            LIMIT * 2 - 1,
            LIMIT * 2,
            LIMIT * 2 + 1,
            ROWS,
        ] {
            let mut r = Rng(SEED);
            let rows: Vec<_> = (0..n).map(|_| r.retail_receipt()).collect();
            let cols = columns(&rows);
            if n == ROWS {
                assert_eq!(std::mem::size_of::<Receipt>(), 160);
                assert_eq!(rows.capacity(), n);
                let words = [
                    &cols.scheduled,
                    &cols.collected,
                    &cols.waived,
                    &cols.count,
                    &cols.assessed_count,
                    &cols.assessed_fee,
                ];
                total_bytes = rows.capacity() * 160
                    + cols.kind.capacity()
                    + cols.flags.capacity()
                    + 8 * words.iter().map(|v| v.capacity()).sum::<usize>();
                assert_eq!(total_bytes, 212428800);
            }
            check_case(&rows, LIMIT, zero, &mut counts);
            assert_eq!(bounded::<true>(SEED, n), prefix_sums(&rows));
        }
        for width in [
            0,
            1,
            2,
            3,
            7,
            31,
            255,
            256,
            4096,
            LIMIT,
            LIMIT + 1,
            usize::MAX,
        ] {
            check_case(&[], width, zero, &mut counts);
            let rows: Vec<_> = (0..513).map(|_| rng.receipt()).collect();
            check_case(&rows, width, zero, &mut counts);
        }
        for stop in [
            0,
            1,
            LIMIT - 1,
            LIMIT,
            LIMIT + 1,
            LIMIT * 2 - 1,
            LIMIT * 2,
            ROWS - 1,
        ] {
            let n = if stop == ROWS - 1 {
                ROWS
            } else {
                LIMIT * 2 + 3
            };
            let mut r = Rng(SEED);
            let mut rows: Vec<_> = (0..n).map(|_| r.retail_receipt()).collect();
            for kind in 0..2 {
                for defect in 0..DEFECTS {
                    let mut bad = if kind == 0 {
                        rng.maintenance(10, 7)
                    } else {
                        rng.payment(10, 1)
                    };
                    corrupt(&mut bad, defect);
                    rows[stop] = bad;
                    let before = counts;
                    check_case(&rows, LIMIT, zero, &mut counts);
                    assert_eq!(counts[0], before[0]);
                }
            }
        }
        // Exercise every counter and wide amount at the first row
        // of the second batch, after an actual preceding commit.
        for width in [1, 31, LIMIT] {
            for field in 0..7 {
                let m = field < 4;
                let mut rows: Vec<_> = (0..width)
                    .map(|_| {
                        if m {
                            rng.payment(10, 1)
                        } else {
                            rng.maintenance(10, 7)
                        }
                    })
                    .collect();
                rows.push(if m {
                    rng.maintenance(10, 7)
                } else {
                    rng.payment(10, 1)
                });
                let mut opening = zero;
                match field {
                    0 => opening.0 = u64::MAX,
                    1 => opening.1 = u128::MAX,
                    2 => opening.2 = u128::MAX,
                    3 => opening.3 = u128::MAX,
                    4 => opening.4 = u64::MAX,
                    5 => opening.5 = u128::MAX,
                    _ => opening.6 = u128::MAX,
                }
                check_case(&rows, width, opening, &mut counts);
            }
        }
        // Exercise an extreme caller length without touching a huge
        // allocation. Refusal on the very first row bounds read-ahead.
        let mut t = ffi::Totals::default();
        let mut seen = 0;
        let mut bad = rng.payment(10, 1);
        bad.payment_count = 0;
        let huge = projection::record(&mut t, usize::MAX, 7, |_| {
            seen += 1;
            &bad
        })
        .unwrap();
        assert_eq!((huge, seen, mk_sums(&t)), ((0, 3), 7, zero));
        println!("{total_bytes} {:?}", counts);
    }

    pub fn run() {
        match std::env::args().nth(1).as_deref() {
            Some("check") => exercise(),
            Some("columns") => observe(),
            Some("time") => measure(std::env::args().nth(2).unwrap().parse().unwrap()),
            _ => panic!("choose check, columns or time"),
        }
    }
}

fn main() {
    corpus::run();
}
