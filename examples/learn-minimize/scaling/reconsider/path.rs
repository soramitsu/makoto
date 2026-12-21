//! Replay each measured cost on the old path and stop at the first different input.
//! A divergence needs a fresh live pair. A cost is never assigned to a different point.
#![allow(dead_code)]
mod previous {
    pub mod minimize;
}
mod current {
    pub mod minimize;
}

use std::io::{self, Read};

fn main() -> io::Result<()> {
    const SCALE: u128 = 1 << 48;
    let mut input = io::stdin().lock();
    let mut word = [0u8; 8];
    loop {
        input.read_exact(&mut word)?;
        let d = u64::from_le_bytes(word) as usize;
        if d == 0 {
            return Ok(());
        }
        assert!(matches!(d, 320 | 640));
        let bounds = vec![SCALE - 1; d];
        let budget = d * 16 / 5;
        let mut costs = Vec::with_capacity(budget);
        for _ in 0..budget {
            input.read_exact(&mut word)?;
            let value = f64::from_le_bytes(word);
            assert!(value.is_finite() && value > -1024.);
            let delta = (value * SCALE as f64).round_ties_even() as i128;
            costs.push((1024 * SCALE).checked_add_signed(delta).unwrap());
        }
        let mut iter = costs.iter();
        let old =
            previous::minimize::minimize(&bounds, budget, None, |_| Ok(*iter.next().unwrap()))
                .expect("previous path");
        assert_eq!(old.evaluations, budget);
        let rows = old.model.observations();
        let mut matched = 0;
        let new = current::minimize::minimize(&bounds, budget, None, |x| {
            if x != rows[matched].input {
                return Err("changed".into());
            }
            let cost = rows[matched].value;
            matched += 1;
            Ok(cost)
        });
        match new {
            Ok(run) => {
                assert_eq!((matched, run.evaluations), (budget, budget));
                println!("0");
            }
            Err(reason) => {
                assert_eq!(reason, "changed");
                println!("{}", matched + 1);
            }
        }
    }
}
