//! Paired time to return for two solver versions on a cheap rippled bowl.
//! Compile next to the folders previous and current, each holding a solver.
//! The versions alternate order. Thread CPU time excludes other processes.
#![allow(dead_code)]
use std::hint::black_box;
use std::time::Instant;

mod current {
    pub mod minimize;
}
mod previous {
    pub mod minimize;
}

#[repr(C)]
struct Timespec {
    seconds: i64,
    nanos: i64,
}

extern "C" {
    fn clock_gettime(clock: i32, time: *mut Timespec) -> i32;
}

#[cfg(target_os = "macos")]
const THREAD_CLOCK: i32 = 16;
#[cfg(not(target_os = "macos"))]
const THREAD_CLOCK: i32 = 3;

fn cpu() -> u64 {
    let mut t = Timespec {
        seconds: 0,
        nanos: 0,
    };
    assert_eq!(unsafe { clock_gettime(THREAD_CLOCK, &mut t) }, 0);
    t.seconds as u64 * 1_000_000_000 + t.nanos as u64
}

fn timed<T>(run: impl FnOnce() -> T) -> (T, u64, u64) {
    let (start, before) = (Instant::now(), cpu());
    let value = black_box(run());
    let used = cpu() - before;
    (value, start.elapsed().as_nanos() as u64, used)
}

// Every solver call pays for one pass over the axes.
fn cost(x: &[u128], center: &[u128]) -> u128 {
    let mut sum = 1u128;
    for (&x, &c) in x.iter().zip(center) {
        let d = (x.abs_diff(c) >> 32) as u64;
        let ripple = d % 0x0800_0000;
        sum += u128::from(d >> 8) * u128::from(d >> 8) + (u128::from(ripple) << 16);
    }
    sum
}

fn main() {
    let repeats: usize = std::env::args().nth(1).map_or(9, |n| n.parse().unwrap());
    println!("axes,budget,instance,repeat,version,calls,wall_ns,cpu_ns,objective_cpu_ns");
    let mut state = 42u64;
    let mut next = || {
        state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    };
    for d in [2usize, 4, 8, 16, 32, 64, 128, 256, 320] {
        let bounds = vec![u64::MAX as u128; d];
        for budget in [64, 256, 1024] {
            for instance in 1..=3 {
                let center: Vec<_> = (0..d).map(|_| u128::from(next())).collect();
                for repeat in 0..=repeats {
                    let mut order = ["previous", "current"];
                    if repeat % 2 == 1 {
                        order.reverse();
                    }
                    for version in order {
                        let measure = |x: &[u128]| Ok(cost(black_box(x), &center));
                        let (points, wall, used) = if version == "previous" {
                            let (run, wall, used) = timed(|| {
                                previous::minimize::minimize(&bounds, budget, None, measure)
                            });
                            let log = run.unwrap().model;
                            let points: Vec<_> =
                                log.observations().iter().map(|p| p.input.clone()).collect();
                            (points, wall, used)
                        } else {
                            let (run, wall, used) = timed(|| {
                                current::minimize::minimize(&bounds, budget, None, measure)
                            });
                            let log = run.unwrap().model;
                            let points: Vec<_> =
                                log.observations().iter().map(|p| p.input.clone()).collect();
                            (points, wall, used)
                        };
                        // Charge the same inputs to the objective alone.
                        let (_, _, objective) = timed(|| {
                            points
                                .iter()
                                .map(|x| cost(black_box(x), &center))
                                .fold(0, u128::wrapping_add)
                        });
                        if repeat > 0 {
                            println!(
                                "{d},{budget},{instance},{repeat},{version},{},{wall},{used},{objective}",
                                points.len()
                            );
                        }
                    }
                }
            }
        }
    }
}
