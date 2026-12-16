    // A u64 contribution can carry at most once. Even a batch entirely of
    // one kind can grow a counter or high limb by at most len.
    let limit = u64::MAX - len as u64;
    if t.0 <= limit && (t.1 >> 64) as u64 <= limit
        && (t.2 >> 64) as u64 <= limit && (t.3 >> 64) as u64 <= limit
        && t.4 <= limit && (t.5 >> 64) as u64 <= limit && (t.6 >> 64) as u64 <= limit
    {
        for i in 0..len {
            let code = ref_code(kind[i], sched[i], coll[i], waiv[i], cnt[i], ac[i], af[i], fl[i]);
            if code != 0 {
                return (i, code);
            }
            if kind[i] == 0 {
                let credited = if cfg!(broken_oracle) { sched[i] } else { coll[i] };
                t.0 += 1;
                t.1 += u128::from(sched[i]);
                t.2 += u128::from(credited);
                t.3 += u128::from(waiv[i]);
            } else {
                t.4 += 1;
                t.5 += u128::from(cnt[i]);
                t.6 += u128::from(coll[i]);
            }
        }
        return (len, 0);
    }
