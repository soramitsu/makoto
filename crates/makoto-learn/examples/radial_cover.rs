//! Train an ordered cover on synthetic hidden bands. No teacher or saved
//! measurements are inputs. One unit is four ticks in radius coordinates.
//! Run `cargo run --release -p makoto-learn --example radial_cover`
//! to print the Rust plan. --csv adds the nine shared probes and records
//! the per-step gains. --static orders the remaining points by their initial
//! gains without conditioning on misses, for the comparison experiment.
//! --subunit trains a longer plan on quarter- and half-unit bands.
//! Add --csv for the training counts instead of the Rust array.
use std::env;
const N: usize = 256;
const MAX_R: usize = 127 * 4;
type Point = [usize; 2];

struct Rng(u64);
impl Rng {
    fn draw(&mut self, upper: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (((self.0 >> 32) * upper as u64) >> 32) as usize
    }
}

// At each vertical offset, the ball occupies [-half,half]. Negative
// half-width means this row misses the ball. A ring is two balls' difference.
struct Balls(Vec<[i32; 128]>);
impl Balls {
    fn new() -> Self {
        let mut table = Vec::new();
        for p in [2, 4, 6] {
            for r in 0..=MAX_R {
                let power = |v: usize| (4 * v as i64).pow(p);
                let mut half = [-1; 128];
                let mut x = r / 4;
                for (y, m) in half.iter_mut().enumerate().take(x + 1) {
                    while power(x) + power(y) > (r as i64).pow(p) {
                        x -= 1;
                    }
                    *m = x as i32;
                }
                table.push(half);
            }
        }
        Self(table)
    }
}

struct Ring {
    center: Point,
    inner: usize,
    outer: usize,
}

impl Ring {
    // Mix whole and fractional radii, centered and unrestricted boxes.
    // The width depends on the selected prior. All centers, powers
    // and radii are independent of the functions used to score the policy.
    fn sample(rng: &mut Rng, subunit: bool) -> Self {
        let degree = rng.draw(3);
        let r = 16 + rng.draw(112);
        let phase = if !subunit && rng.draw(2) == 0 {
            0
        } else {
            rng.draw(4)
        };
        let outer = degree * (MAX_R + 1) + (r * 4 + phase).min(MAX_R);
        let width = if subunit {
            1 + rng.draw(2)
        } else {
            4 * (1 + rng.draw(3))
        };
        let margin = if rng.draw(2) == 0 { r } else { 0 };
        let center = [0, 1].map(|_| margin + rng.draw(N - 2 * margin));
        Self {
            center,
            inner: outer - width,
            outer,
        }
    }
    fn contains(&self, balls: &Balls, [x, y]: Point) -> bool {
        let dy = y.abs_diff(self.center[1]);
        if dy >= 128 {
            return false;
        }
        let dx = x.abs_diff(self.center[0]) as i32;
        dx > balls.0[self.inner][dy] && dx <= balls.0[self.outer][dy]
    }
    fn change(&self, balls: &Balls, diff: &mut [[i32; N + 1]], delta: i32) {
        let [cx, cy] = self.center;
        let outer = &balls.0[self.outer];
        let inner = &balls.0[self.inner];
        let size = outer[0] as usize;
        for (y, row) in diff
            .iter_mut()
            .enumerate()
            .take((cy + size + 1).min(N))
            .skip(cy.saturating_sub(size))
        {
            let dy = y.abs_diff(cy);
            if outer[dy] == inner[dy] {
                continue;
            }
            let mut update = |half: i32, by| {
                if half >= 0 {
                    row[cx.saturating_sub(half as usize)] += by;
                    row[(cx + half as usize + 1).min(N)] -= by;
                }
            };
            update(outer[dy], delta);
            update(inner[dy], -delta);
        }
    }
}

fn main() {
    let args: Vec<_> = env::args().skip(1).collect();
    let subunit = args == ["--subunit"] || args == ["--subunit", "--csv"];
    let fixed = args == ["--static"];
    let csv = fixed || args == ["--csv"] || args == ["--subunit", "--csv"];
    assert!(
        args.is_empty() || csv || subunit,
        "expected --static, [--subunit] [--csv]"
    );
    let n = 1 << 19;

    let mut rng = Rng(1);
    let balls = Balls::new();
    let mut training: Vec<_> = (0..n).map(|_| Ring::sample(&mut rng, subunit)).collect();
    // The initial midpoint, coarse chord and opposite points are shared
    // with radial::probe. Keep worlds with either constant response.
    let chord: &[usize] = if subunit {
        &[127]
    } else {
        &[127, 255, 0, 191, 63, 159, 95, 223, 31]
    };
    let length = if subunit { 4096 } else { N };
    let mut seen = [false; N * N];
    let prefix = chord.len();
    training.retain(|ring| {
        let first = ring.contains(&balls, [127, 127]);
        chord[1..prefix]
            .iter()
            .all(|&x| ring.contains(&balls, [x, 127]) == first)
    });
    for &x in &chord[..prefix] {
        seen[127 * N + x] = true;
    }
    let mut diff = vec![[0; N + 1]; N];
    // The minority label could be the first one seen. For rings that
    // contain the initial probes, score the exterior via a constant
    // offset minus the band. Summed row differences give marginal gains.
    let mut inverted = 0;
    for ring in &training {
        let inside = ring.contains(&balls, [127, 127]);
        inverted += i32::from(inside);
        ring.change(&balls, &mut diff, if inside { -1 } else { 1 });
    }
    if csv {
        println!("query,x,y,before,found,remaining");
        for (i, x) in chord.iter().enumerate() {
            println!("{},{x},127,,,", i + 1);
        }
    } else if subunit {
        println!("// Generated by the radial_cover example with --subunit. Values are x + 256*y.");
        println!("#[rustfmt::skip]");
        println!("pub(super) const ORDER: [u16; {length}] = [");
    } else {
        println!("// Generated by the radial_cover example. Each row gives x, y and");
        println!("// the number of synthetic rings still consistent before the probe.");
        println!(
            "pub(super) const PLAN: [(u8, u8, usize); {}] = [",
            N - prefix
        );
    }
    let mut order = vec![127 + 127 * N];
    for q in prefix + 1..=length {
        // Scan all distinct grid points, breaking ties in row-major order.
        let mut peak = -1;
        let mut best = 0;
        for (y, row) in diff.iter().enumerate() {
            let mut sum = inverted;
            for (x, &d) in row[..N].iter().enumerate() {
                sum += d;
                if sum > peak && !seen[y * N + x] {
                    peak = sum;
                    best = y * N + x;
                }
            }
        }
        seen[best] = true;
        let (x, y) = (best % N, best / N);
        let before = training.len();
        // For a static ordering, report the actual gain but leave
        // every score at its initial value.
        training.retain(|ring| {
            let inside = ring.contains(&balls, [127, 127]);
            if ring.contains(&balls, [x, y]) == inside {
                return true;
            }
            if !fixed {
                ring.change(&balls, &mut diff, if inside { 1 } else { -1 });
                inverted -= i32::from(inside);
            }
            false
        });
        let gain = before - training.len();
        if !fixed {
            assert_eq!(gain, peak as usize);
        }
        if csv {
            println!("{q},{x},{y},{before},{gain},{}", training.len());
        } else if subunit {
            order.push(best);
        } else {
            println!("    ({x}, {y}, {before}),");
        }
    }
    if !csv {
        if subunit {
            for items in order.chunks(12) {
                println!(
                    "    {},",
                    items
                        .iter()
                        .map(usize::to_string)
                        .collect::<Vec<_>>()
                        .join(", ")
                );
            }
        }
        println!("];");
    }
}

#[test]
fn row_differences_match_direct_power_comparisons() {
    let mut rng = Rng(42);
    let balls = Balls::new();
    for i in 0..48 {
        let ring = Ring::sample(&mut rng, i % 2 == 0);
        let p = 2 + 2 * (ring.outer / (MAX_R + 1)) as u32;
        let threshold = |r: usize| ((r % (MAX_R + 1)) as i64).pow(p);
        let mut diff = vec![[0; N + 1]; N];
        ring.change(&balls, &mut diff, 1);
        for (y, row) in diff.iter().enumerate() {
            let mut count = 0;
            for (x, &delta) in row.iter().take(N).enumerate() {
                count += delta;
                let z = (4 * x.abs_diff(ring.center[0]) as i64).pow(p)
                    + (4 * y.abs_diff(ring.center[1]) as i64).pow(p);
                let inside = threshold(ring.inner) < z && z <= threshold(ring.outer);
                assert_eq!(inside, ring.contains(&balls, [x, y]));
                assert_eq!(count, i32::from(inside));
            }
        }
        ring.change(&balls, &mut diff, -1);
        assert!(diff.iter().flatten().all(|&d| d == 0));
    }
}
