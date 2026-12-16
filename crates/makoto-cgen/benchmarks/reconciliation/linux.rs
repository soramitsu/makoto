// A correctness check only. Never use guest timings for the speed comparison.
#[allow(dead_code)]
mod corpus {
    include!("selfcheck.rs");

    pub fn run() {
        // The fixture's broken_oracle changes both Rust references. The
        // deterministic boundary corpus alone must detect those changes.
        if cfg!(broken_oracle) {
            check(0, 0);
            panic!("the broken oracle passed");
        }
        #[cfg(not(million_only))]
        check(600, 200_000);

        const ROWS: usize = 1_000_000;
        const CHUNK: usize = 65_535;
        let mut rng = Rng(0x0123_4567_89ab_cdef);
        let rows: Vec<_> = (0..ROWS).map(|_| rng.retail_receipt()).collect();
        let cols = columns(&rows);
        let mut totals = ffi::Totals::default();
        let mut sums = Sums::default();
        let mut port = PeriodTotals::default();
        for lo in (0..ROWS).step_by(CHUNK) {
            let hi = ROWS.min(lo + CHUNK);
            let result = ffi::record_batch(&mut totals, &cols, lo, hi);
            assert_eq!((result.accepted, result.code), ((hi - lo) as u64, 0));
            assert_eq!(ref_record(&mut sums, &cols, lo, hi), (hi - lo, 0));
            assert_eq!(port_record_batch(&mut port, &rows[lo..hi]), (hi - lo, 0));
            assert_eq!(mk_sums(&totals), sums, "Rust columns at {hi}");
            assert_eq!(mk_sums(&totals), rust_sums(&port), "Rust receipts at {hi}");
        }
        let expected = prefix_sums(&rows);
        assert_eq!(mk_sums(&totals), expected);
        println!("record_batch {ROWS} rows {expected:?}");
    }
}

fn main() {
    corpus::run();
}
