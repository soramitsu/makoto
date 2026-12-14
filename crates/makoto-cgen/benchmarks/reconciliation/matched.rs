fn ref_code(k: u8, s: u64, c: u64, w: u64, n: u64, ac: u64, af: u64, f: u8) -> u8 {
    let (hash, assessed, effective, same) = (f & 1 != 0, f & 2 != 0, f & 4 != 0, f & 8 != 0);
    match k {
        0 => {
            if u128::from(c) + u128::from(w) != u128::from(s) {
                return 1;
            }
            if !hash && !assessed && effective && n == 0 { 0 } else { 2 }
        }
        1 => {
            if w != 0 {
                if u128::from(c) + u128::from(w) != u128::from(s) {
                    return 1;
                }
                return 3;
            }
            if s != c {
                return 1;
            }
            if assessed && hash && !effective && same && n > 0 && ac == n && af == c { 0 } else { 3 }
        }
        _ => if u128::from(c) + u128::from(w) != u128::from(s) { 1 } else { 6 },
    }
}
