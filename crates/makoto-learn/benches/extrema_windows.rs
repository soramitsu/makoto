//! Compare rolling extrema with a fresh scan of each complete window.
use makoto_learn::extrema::{windows, Observation, WindowExtrema};
use std::hint::black_box;
use std::time::{Duration, Instant};

#[path = "../examples/extrema/recordings.rs"]
mod recordings;

fn rescan(counts: &[u16], width: usize) -> impl Iterator<Item = WindowExtrema> + '_ {
    counts.windows(width).enumerate().map(|(start, slice)| {
        let mut min = Observation {
            time: start,
            count: slice[0],
        };
        let mut max = min;
        for (offset, &count) in slice.iter().enumerate().skip(1) {
            let time = start + offset;
            if count < min.count {
                min = Observation { time, count };
            }
            if count > max.count {
                max = Observation { time, count };
            }
        }
        WindowExtrema { start, min, max }
    })
}

fn consume(window: WindowExtrema) {
    black_box(window);
}

fn median_ns(outputs: usize, run: impl Fn()) -> f64 {
    let mut elapsed: [Duration; 5] = std::array::from_fn(|_| {
        let start = Instant::now();
        run();
        start.elapsed()
    });
    elapsed.sort_unstable();
    elapsed[2].as_nanos() as f64 / outputs as f64
}

fn main() {
    let len = if cfg!(debug_assertions) { 1024 } else { 65_536 };
    println!("recording,len,width,rolling_ns_per_window,rescan_ns_per_window");
    for recording in recordings::suite(len, 42) {
        let counts = recording.counts.as_slice();
        for width in [16, 256] {
            let mut expected = rescan(counts, width);
            windows(
                len,
                width,
                |t| Ok(counts[t]),
                |w| {
                    assert_eq!(Some(w), expected.next());
                },
            )
            .unwrap();
            assert_eq!(expected.next(), None);

            let outputs = len - width + 1;
            let rolling = median_ns(outputs, || {
                let row = black_box(counts);
                windows(len, width, |t| Ok(row[t]), consume).unwrap();
            });
            let naive = median_ns(outputs, || {
                rescan(black_box(counts), width).for_each(consume);
            });
            println!("{},{len},{width},{rolling:.2},{naive:.2}", recording.name);
        }
    }
}
