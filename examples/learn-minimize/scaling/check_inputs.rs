//! Untimed comparison on recorded costs across integer and cache boundaries.
//! The two strategies agree on these cost streams. A different proposal,
//! extra call or early exit on either side fails this control. An argument
//! skips boxes with fewer movable axes.
#![allow(dead_code)]
mod current {
    pub mod minimize;
}
mod previous {
    pub mod minimize;
}

fn check(spans: &[u128], costs: &[u128]) -> usize {
    let mut stream = costs.iter().copied().cycle();
    let old =
        previous::minimize::minimize(spans, 512, None, |_| Ok(stream.next().unwrap())).unwrap();
    let mut reference = old.model.observations().iter();
    let new = current::minimize::minimize(spans, 512, None, |x| {
        let expected = reference.next().expect("additional proposal");
        assert_eq!(x, expected.input);
        Ok(expected.value)
    })
    .unwrap();
    assert_eq!(old.evaluations, new.evaluations);
    assert!(reference.next().is_none());
    new.evaluations
}

fn main() {
    let data = std::fs::read("costs.bin").unwrap();
    assert_eq!(data.len(), 10 * 256 * 16);
    let costs: Vec<_> = data
        .chunks_exact(16)
        .map(|x| u128::from_le_bytes(x.try_into().unwrap()))
        .collect();
    let least: usize = std::env::args().nth(1).map_or(1, |n| n.parse().unwrap());
    let mut count = 0;
    let word = u128::from(u64::MAX);
    let grid = 1u128 << 48;
    for d in [
        7, 8, 9, 288, 289, 320, 511, 512, 513, 639, 640, 641, 879, 967, 968, 1025, 2047, 2048, 2049,
    ] {
        let mixed: Vec<_> = (0..d)
            .map(|j| match j {
                _ if j % 7 == 0 => 0,
                _ if j % 2 == 0 => u128::MAX,
                _ => 13,
            })
            .collect();
        for row in costs.chunks_exact(256) {
            if mixed.iter().filter(|&&m| m != 0).count() >= least {
                count += check(&mixed, row);
            }
            if d < least {
                continue;
            }
            for span in [1, 15, grid - 1, grid, grid + 1, word, word + 1, u128::MAX] {
                count += check(&vec![span; d], row);
            }
        }
    }
    assert!(count > 0);
    println!("{count} identical proposals");
}
