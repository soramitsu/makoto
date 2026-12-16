//! Local Darwin ARM64 observation of the pinned receipt driver.
//! The Python runner checks all source bytes before this file is compiled.
#[allow(dead_code)]
mod corpus {
    include!("selfcheck.rs");

    use ffi::Columns;
    use std::arch::asm;
    use std::hint::black_box;
    use std::io::{self, Write};
    use std::mem::{offset_of, size_of, size_of_val};

    // Observe the words consumed by the measured code. Never reinterpret
    // a Vec as a different Rust type or serialize inactive payloads or padding.
    fn word<T>(object: &T, i: usize) -> usize {
        assert!(i + 8 <= size_of::<T>());
        let value: usize;
        // SAFETY: the call sites select initialized aligned words inside the
        // live object on the pinned build. The load does not follow the pointer.
        unsafe {
            asm!("ldr {out}, [{p}, {off}]", p = in(reg) object, off = in(reg) i,
                 out = out(reg) value, options(nostack, readonly));
        }
        value
    }

    fn check_tags(r: &Receipt) {
        let kind: u32;
        let hash: u32;
        let assessed: u32;
        let effective: u32;
        // SAFETY: layout() checks the object extent and offsets before this
        // call. Only initialized discriminants and the kind byte are loaded.
        unsafe {
            asm!(
                "ldrb {kind:w}, [{p}, #120]",
                "ldrb {hash:w}, [{p}, #121]",
                "ldr {assessed:w}, [{p}, #16]",
                "ldrb {effective:w}, [{p}]",
                p = in(reg) r, kind = out(reg) kind, hash = out(reg) hash,
                assessed = out(reg) assessed, effective = out(reg) effective,
                options(nostack, readonly),
            );
        }
        assert_eq!(kind, (r.kind == Kind::Payment) as u32);
        assert_eq!(hash, r.source_transaction_hash.is_some() as u32);
        assert_eq!(assessed, r.assessment.is_some() as u32);
        assert_eq!(effective, r.effective_at_ms.is_some() as u32);
        if let Some(ref a) = r.assessment {
            assert_eq!((a as *const _ as usize) - (r as *const _ as usize), 24);
        }
    }

    fn layout(out: &mut impl Write) -> io::Result<()> {
        let offsets = [
            offset_of!(Receipt, effective_at_ms),
            offset_of!(Receipt, assessment),
            offset_of!(Receipt, account_id),
            offset_of!(Receipt, billing_month_start_ms),
            offset_of!(Receipt, policy_revision),
            offset_of!(Receipt, scheduled_minor),
            offset_of!(Receipt, collected_minor),
            offset_of!(Receipt, waived_minor),
            offset_of!(Receipt, payment_count),
            offset_of!(Receipt, kind),
            offset_of!(Receipt, source_transaction_hash),
        ];
        assert_eq!(size_of::<Receipt>(), 160);
        assert_eq!(offsets, [0, 16, 64, 72, 80, 88, 96, 104, 112, 120, 121]);
        assert_eq!(size_of::<Columns>(), 192);
        let fields = [
            offset_of!(Columns, kind),
            offset_of!(Columns, scheduled),
            offset_of!(Columns, collected),
            offset_of!(Columns, waived),
            offset_of!(Columns, count),
            offset_of!(Columns, assessed_count),
            offset_of!(Columns, assessed_fee),
            offset_of!(Columns, flags),
        ];
        let assessment = [
            offset_of!(RetailFeeAssessmentV1, account_id),
            offset_of!(RetailFeeAssessmentV1, billing_month_start_ms),
            offset_of!(RetailFeeAssessmentV1, policy_revision),
            offset_of!(RetailFeeAssessmentV1, qualifying_payments),
            offset_of!(RetailFeeAssessmentV1, fee_minor),
        ];
        writeln!(out, "{:?}", offsets)?;
        writeln!(out, "{:?}", fields)?;
        writeln!(out, "{:?}", assessment)
    }

    fn header(c: &Columns, n: usize) -> [usize; 8] {
        fn inspect<T>(c: &Columns, j: usize, n: usize, v: &Vec<T>) -> usize {
            assert_eq!(v.len(), n);
            assert_eq!(word(c, 24 * j), v.capacity());
            assert_eq!(word(c, 24 * j + 8), v.as_ptr().addr());
            assert_eq!(word(c, 24 * j + 16), n);
            assert!(v.as_ptr().is_aligned());
            v.capacity()
        }
        [
            inspect(c, 0, n, &c.kind),
            inspect(c, 1, n, &c.scheduled),
            inspect(c, 2, n, &c.collected),
            inspect(c, 3, n, &c.waived),
            inspect(c, 4, n, &c.count),
            inspect(c, 5, n, &c.assessed_count),
            inspect(c, 6, n, &c.assessed_fee),
            inspect(c, 7, n, &c.flags),
        ]
    }

    fn dump(out: &mut impl Write, c: &Columns, n: usize) -> io::Result<()> {
        writeln!(out, "{:?}", header(c, n))?;
        out.write_all(&c.kind)?;
        for v in [
            &c.scheduled,
            &c.collected,
            &c.waived,
            &c.count,
            &c.assessed_count,
            &c.assessed_fee,
        ] {
            // SAFETY: each live u64 has eight initialized bytes and no padding.
            // The slice covers only the initialized prefix, never spare capacity.
            out.write_all(unsafe {
                std::slice::from_raw_parts(v.as_ptr().cast::<u8>(), size_of_val(v.as_slice()))
            })?;
        }
        out.write_all(&c.flags)
    }

    fn edges(out: &mut impl Write) -> io::Result<()> {
        let mut rows = Vec::new();
        let max = u64::MAX;
        let hi = 1 << 63;
        for kind in [Kind::Maintenance, Kind::Payment] {
            for flags in 0..8 {
                for mismatch in 0..if flags & 2 == 0 { 1 } else { 8 } {
                    for (s, c, w, n, ac, af) in [
                        (0, 0, 0, 0, 0, 0),
                        (max, max, 0, max, max, max),
                        (max, 0, max, 0, hi, max),
                        (max, hi, hi - 1, 0, max, hi),
                        (0, max, 1, max, max, 0),
                        (1, 1, 0, max, max - 1, 1),
                        (hi, hi, 0, 1, 1, hi + 1),
                        (0, 0, 0, 1, 1, 0),
                    ] {
                        let row = Receipt {
                            account_id: 7,
                            kind,
                            billing_month_start_ms: MONTH,
                            policy_revision: 1,
                            scheduled_minor: s,
                            collected_minor: c,
                            waived_minor: w,
                            payment_count: n,
                            source_transaction_hash: (flags & 1 != 0).then_some([9; 32]),
                            effective_at_ms: (flags & 4 != 0).then_some(MONTH + 1),
                            assessment: (flags & 2 != 0).then_some(RetailFeeAssessmentV1 {
                                account_id: if mismatch & 1 == 0 { 7 } else { max },
                                billing_month_start_ms: if mismatch & 2 == 0 {
                                    MONTH
                                } else {
                                    MONTH + 1
                                },
                                policy_revision: if mismatch & 4 == 0 { 1 } else { hi + 1 },
                                qualifying_payments: ac,
                                fee_minor: af,
                            }),
                        };
                        rows.push(row);
                    }
                }
            }
        }
        let cols = columns(black_box(&rows));
        dump(out, &cols, rows.len())?;
        for (i, r) in rows.iter().enumerate() {
            check_tags(r);
            let mut port = PeriodTotals::default();
            let result = port_record_batch(&mut port, std::slice::from_ref(r));
            let mut actual = ffi::Totals::default();
            let given = ffi::record_batch(&mut actual, &cols, i, i + 1);
            assert_eq!((given.accepted as usize, given.code), result);
            assert_eq!(mk_sums(&actual), rust_sums(&port));
            let code = ref_code(
                cols.kind[i],
                cols.scheduled[i],
                cols.collected[i],
                cols.waived[i],
                cols.count[i],
                cols.assessed_count[i],
                cols.assessed_fee[i],
                cols.flags[i],
            );
            assert_eq!(result, (usize::from(code == 0), code));
            out.write_all(&[code])?;
        }
        Ok(())
    }

    // Use both the original receipt oracle and the independent column rule
    // to check each call. The starting ledger need not be empty.
    fn verified_batch(totals: &mut ffi::Totals, rows: &[Receipt], cols: &Columns) -> ffi::Outcome {
        let mut sums = mk_sums(totals);
        let mut port = rust_totals(&sums);
        let actual = ffi::record_batch(totals, cols, 0, rows.len());
        let result = (actual.accepted as usize, actual.code);
        assert_eq!(result, port_record_batch(&mut port, rows));
        assert_eq!(result, ref_record(&mut sums, cols, 0, rows.len()));
        assert_eq!(mk_sums(totals), sums);
        assert_eq!(rust_sums(&port), sums);
        actual
    }

    fn defects(out: &mut impl Write, rows: &[Receipt]) -> io::Result<()> {
        assert_eq!(DEFECTS, 13);
        assert_eq!(rows[48].kind, Kind::Maintenance);
        assert_eq!(rows[0].kind, Kind::Payment);
        // This pair raises all seven totals, including waived maintenance.
        let pair = [rows[48].clone(), rows[0].clone()];
        let mut opening = ffi::Totals::default();
        let ok = verified_batch(&mut opening, &pair, &columns(&pair));
        assert_eq!((ok.accepted, ok.code), (2, 0));
        let ledger = |t: &ffi::Totals| {
            let (m, s, c, w, p, q, fees) = mk_sums(t);
            [m as u128, s, c, w, p as u128, q, fees]
        };
        writeln!(out, "{:?}", ledger(&opening))?;

        for index in [48, 0] {
            for defect in 0..DEFECTS {
                let mut changed = rows[index].clone();
                corrupt(&mut changed, defect);
                check_tags(&changed);
                // The valid second receipt must never be reached on either call.
                let batch = [changed, rows[2].clone()];
                let c = columns(black_box(&batch));
                let first = [
                    u64::from(c.kind[0]),
                    c.scheduled[0],
                    c.collected[0],
                    c.waived[0],
                    c.count[0],
                    c.assessed_count[0],
                    c.assessed_fee[0],
                    u64::from(c.flags[0]),
                ];
                let mut totals = opening;
                let refused = verified_batch(&mut totals, &batch, &c);
                assert_eq!(refused.accepted, 0);
                assert!((1..=3).contains(&refused.code));
                assert_eq!(totals, opening);
                let before = ledger(&totals);
                let retry = verified_batch(&mut totals, &batch, &c);
                assert_eq!((retry.accepted, retry.code), (0, refused.code));
                assert_eq!(totals, opening);
                writeln!(
                    out,
                    "[{index}, {defect}, {:?}, {}, {}, {:?}, {}, {}, {:?}]",
                    first,
                    refused.accepted,
                    refused.code,
                    before,
                    retry.accepted,
                    retry.code,
                    ledger(&totals)
                )?;
            }
        }

        // The account and revision assignments only guarantee rejection
        // when they actually change the matching assessment. Compare every
        // typed field, without observing padding or absent payload bytes.
        let fields = |r: &Receipt| {
            let a = r.assessment.as_ref().unwrap();
            (
                r.account_id,
                r.kind,
                r.billing_month_start_ms,
                r.policy_revision,
                r.scheduled_minor,
                r.collected_minor,
                r.waived_minor,
                r.payment_count,
                r.source_transaction_hash,
                r.effective_at_ms,
                (
                    a.account_id,
                    a.billing_month_start_ms,
                    a.policy_revision,
                    a.qualifying_payments,
                    a.fee_minor,
                ),
            )
        };
        for (defect, account, revision) in [(9, 8, 1), (10, 7, 2)] {
            let mut payment = rows[0].clone();
            payment.account_id = account;
            payment.policy_revision = revision;
            let a = payment.assessment.as_mut().unwrap();
            a.account_id = account;
            a.policy_revision = revision;
            let before = fields(&payment);
            let one = std::slice::from_ref(&payment);
            let mut agreed = opening;
            let ok = verified_batch(&mut agreed, one, &columns(one));
            assert_eq!((ok.accepted, ok.code), (1, 0));
            corrupt(&mut payment, defect);
            assert_eq!(fields(&payment), before);
            let one = std::slice::from_ref(&payment);
            let mut totals = opening;
            let actual = verified_batch(&mut totals, one, &columns(one));
            assert_eq!((actual.accepted, actual.code), (1, 0));
            assert_eq!(totals, agreed);
            writeln!(
                out,
                "[{defect}, {account}, {revision}, {}, {}, {:?}]",
                actual.accepted,
                actual.code,
                ledger(&totals)
            )?;
        }
        Ok(())
    }

    fn refusals(
        out: &mut impl Write,
        rows: &[Receipt],
        full: &Columns,
        scratch: &mut Columns,
    ) -> io::Result<()> {
        let mut rng = Rng(1);
        let mut invalid = [rng.payment(1, 1), rng.maintenance(1, 1), rng.payment(1, 1)];
        // Wrong amount, forbidden maintenance hash, mismatched assessment month.
        for (r, defect) in invalid.iter_mut().zip([0, 3, 12]) {
            corrupt(r, defect);
        }
        for pos in [65_534, 65_535, 65_536, 999_999] {
            let prefix = prefix_sums(&rows[..pos]);
            for (r, code) in invalid.iter().zip(1u8..=3) {
                assert_eq!(
                    port_record_batch(&mut PeriodTotals::default(), std::slice::from_ref(r)),
                    (0, code)
                );
                let bad = columns(std::slice::from_ref(r));
                macro_rules! patch {
                    ($src:ident, $j:expr; $($field:ident),*) => {
                        $(scratch.$field[pos] = $src.$field[$j];)*
                    };
                }
                patch!(bad, 0; kind, scheduled, collected, waived, count, assessed_count, assessed_fee, flags);
                let mut totals = ffi::Totals::default();
                let lo = pos / 65_535 * 65_535;
                for first in (0..lo).step_by(65_535) {
                    let ok = ffi::record_batch(&mut totals, scratch, first, first + 65_535);
                    assert_eq!((ok.accepted, ok.code), (65_535, 0));
                }
                let hi = (lo + 65_535).min(rows.len());
                let refused = ffi::record_batch(&mut totals, scratch, lo, hi);
                assert_eq!((refused.accepted as usize, refused.code), (pos - lo, code));
                assert_eq!(mk_sums(&totals), prefix);
                let before = totals;
                let retry = ffi::record_batch(&mut totals, scratch, pos, hi);
                assert_eq!((retry.accepted, retry.code), (0, code));
                assert_eq!(totals, before);
                let mut again = ffi::Totals::default();
                let (index, status) = ffi::record_all(&mut again, scratch, 65_535);
                assert_eq!((index, status), (pos, code));
                assert_eq!(again, before);
                let (m, s, c, w, p, q, fees) = mk_sums(&totals);
                writeln!(
                    out,
                    "[{index}, {lo}, {}, {status}, {}, {}, {m}, {s}, {c}, {w}, {p}, {q}, {fees}]",
                    refused.accepted, retry.accepted, retry.code
                )?;
                patch!(full, pos; kind, scheduled, collected, waived, count, assessed_count, assessed_fee, flags);
            }
        }
        Ok(())
    }

    pub fn probe() -> io::Result<()> {
        let mut out = io::BufWriter::new(io::stdout().lock());
        layout(&mut out)?;
        edges(&mut out)?;
        let mut rng = Rng(0x0123_4567_89ab_cdef);
        let rows: Vec<_> = (0..1_000_000).map(|_| rng.retail_receipt()).collect();
        let cols = columns(&rows);
        // The timing driver captures an owned local by shared reference.
        let capture = || black_box(&cols);
        assert_eq!(size_of_val(&capture), 8);
        assert_eq!(word(black_box(&capture), 0), &cols as *const _ as usize);
        let full = capture();
        assert!(std::ptr::eq(full, &cols));
        let mut sampled = Vec::new();
        for p in 0..20 {
            sampled.extend([(1 << p) - 1, 1 << p, (1 << p) + 1]);
        }
        sampled.extend([65_534, 131_070, 999_999, 1_000_000]);
        sampled.sort_unstable();
        sampled.dedup();
        let mut partial = Columns::default();
        let mut expected = PeriodTotals::default();
        let mut lo = 0;
        for n in sampled {
            for r in &rows[lo..n] {
                push_row(&mut partial, r);
                expected.record(r).expect("valid retail receipt");
            }
            lo = n;
            let mut actual = ffi::Totals::default();
            assert_eq!(ffi::record_all(&mut actual, &partial, 65_535), (n, 0));
            assert_eq!(mk_sums(&actual), rust_sums(&expected));
            writeln!(out, "{n} {:?}", header(&partial, n))?;
            macro_rules! same {
                ($($field:ident),*) => {
                    $(assert_eq!(partial.$field, full.$field[..n]);)*
                };
            }
            same!(
                kind,
                scheduled,
                collected,
                waived,
                count,
                assessed_count,
                assessed_fee,
                flags
            );
        }
        // Repeat the original closure's exact range loop over the captured input.
        let mut totals = ffi::Totals::default();
        for lo in (0..rows.len()).step_by(65_535) {
            let hi = (lo + 65_535).min(rows.len());
            let outcome = ffi::record_batch(&mut totals, full, lo, hi);
            assert_eq!((outcome.accepted as usize, outcome.code), (hi - lo, 0));
        }
        assert_eq!(mk_sums(&totals), rust_sums(&expected));
        assert_eq!(mk_sums(&totals), prefix_sums(&rows));
        dump(&mut out, full, rows.len())?;
        let (m, s, c, w, p, q, fees) = prefix_sums(&rows);
        writeln!(out, "[{m}, {s}, {c}, {w}, {p}, {q}, {fees}]")?;
        refusals(&mut out, &rows, full, &mut partial)?;
        defects(&mut out, &rows)?;
        out.flush()
    }
}

fn main() -> std::io::Result<()> {
    corpus::probe()
}
