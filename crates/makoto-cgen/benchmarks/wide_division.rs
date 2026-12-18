// Compiled by wide_division.py. Each implementation crosses the same C ABI
// once per pair. Check the exact pair before timing and both sums afterwards.
use std::hint::black_box;
use std::time::Instant;

#[repr(C)]
#[derive(Debug, PartialEq, Eq)]
struct Pair {
    quotient: u128,
    remainder: u128,
}

extern "C" {
    fn previous(a: u128, b: u128) -> Pair;
    fn current(a: u128, b: u128) -> Pair;
    fn thread_ns() -> u64;
}

#[inline(never)]
extern "C" fn rust(a: u128, b: u128) -> Pair {
    if b == 0 {
        Pair {
            quotient: 0,
            remainder: 0,
        }
    } else {
        Pair {
            quotient: a / b,
            remainder: a % b,
        }
    }
}

fn random(x: &mut u128) -> u128 {
    *x ^= *x << 31;
    *x ^= *x >> 43;
    *x ^= *x << 37;
    *x
}

fn main() {
    type Kernel = unsafe extern "C" fn(u128, u128) -> Pair;
    let kernels: [(&str, Kernel); 3] =
        [("previous", previous), ("current", current), ("rust", rust)];
    let mut seed = 0xa1497c534109554de197a8cd825723bf;
    for mode in [
        "unit-quotient",
        "128/32",
        "128/128",
        "128/64",
        "64/64",
        "96/64",
        "mixed",
    ] {
        let inputs: Vec<_> = (0..4096)
            .map(|_| {
                let (a, b) = (random(&mut seed), random(&mut seed));
                let (n, d) = match mode {
                    "unit-quotient" => {
                        let (a, b) = (a | (1 << 127), b | (1 << 127));
                        (a.max(b), a.min(b))
                    }
                    "128/32" => (a, b >> 96),
                    "128/128" => (a, b),
                    "128/64" => (a, b >> 64),
                    "64/64" => (a >> 64, b >> 64),
                    "96/64" => (a >> 32, b >> 64),
                    _ => (a, b >> (a & 127)),
                };
                (n, d.max(1))
            })
            .collect();
        let mut expected = [0u128; 2];
        for &(a, b) in &inputs {
            let pair = rust(a, b);
            for (name, kernel) in kernels {
                // SAFETY: the two generated C objects take words by value and return
                // exactly the two fields in Pair. No memory is shared across calls.
                assert_eq!(unsafe { kernel(a, b) }, pair, "{name}: {a} / {b}");
            }
            expected[0] = expected[0].wrapping_add(pair.quotient);
            expected[1] = expected[1].wrapping_add(pair.remainder);
        }
        const REPEATS: usize = 16;
        let expected = expected.map(|v| v.wrapping_mul(REPEATS as u128));
        // One warmup followed by three cycles through all six orders.
        for round in 0..=18 {
            for i in 0..3 {
                let index = if round % 2 == 0 { i } else { 2 - i };
                let (name, kernel) = kernels[(round + index) % 3];
                let kernel = black_box(kernel);
                let mut sum = [0u128; 2];
                let start = Instant::now();
                let cpu = unsafe { thread_ns() };
                for _ in 0..REPEATS {
                    for &(a, b) in black_box(&inputs) {
                        let pair = unsafe { kernel(a, b) };
                        sum[0] = sum[0].wrapping_add(pair.quotient);
                        sum[1] = sum[1].wrapping_add(pair.remainder);
                    }
                }
                let used = unsafe { thread_ns() } - cpu;
                let elapsed = start.elapsed().as_nanos();
                assert_eq!(sum, expected);
                if round > 0 {
                    println!(
                        "{mode} {round} {name} {} {used} {elapsed}",
                        inputs.len() * REPEATS
                    );
                }
            }
        }
    }
}
