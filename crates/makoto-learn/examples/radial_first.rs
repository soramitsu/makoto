//! Learn 4,096 discovery coordinates from synthetic bands. No input tables.
//! train N SEED POWER CLIPPED_PERCENT [csv|rust] [refresh]
use std::env;
const SIDE: usize = 256;
const AREA: usize = SIDE * SIDE;
const LENGTH: usize = 4096;
const PHASES: [usize; 12] = [0, 4, 8, 12, 1, 3, 5, 7, 9, 11, 13, 15];

struct Rng(u64);
impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (((self.0 >> 32) * n as u64) >> 32) as usize
    }
}

struct Shape {
    lo: i64,
    hi: i64,
    p: usize,
    offsets: Vec<(i16, i16)>,
}
type Powers = [[i64; 256]; 3];
fn powers() -> Powers {
    std::array::from_fn(|j| std::array::from_fn(|i| (i as i64).pow(2 + 2 * j as u32)))
}
fn shape_index(p: usize, w: usize, r: usize, phase: usize) -> usize {
    (((p * 2 + w) * 88 + (r - 32)) * PHASES.len()) + phase
}
fn shapes(pow: &Powers) -> Vec<Shape> {
    let mut bank = Vec::new();
    for (p, axis) in pow.iter().enumerate() {
        for w in 0..2 {
            for r in 32..120 {
                for (f, &phase) in PHASES.iter().enumerate() {
                    assert_eq!(bank.len(), shape_index(p, w, r, f));
                    let t = (r * 16 + phase) as i128;
                    let deg = 2 + 2 * p as u32;
                    let score = |n: i128| (n.pow(deg) / 16i128.pow(deg)) as i64;
                    let lo = score(t - 4 * (1 + w as i128));
                    let hi = score(t);
                    let mut offsets = vec![];
                    for y in -(r as i16)..=r as i16 {
                        let v = axis[y.unsigned_abs() as usize];
                        let a = axis.partition_point(|&u| u + v <= lo);
                        let b = axis.partition_point(|&u| u + v <= hi);
                        for x in a..b {
                            offsets.push((x as i16, y));
                            if x != 0 {
                                offsets.push((-(x as i16), y));
                            }
                        }
                    }
                    bank.push(Shape { lo, hi, p, offsets });
                }
            }
        }
    }
    bank
}

#[derive(Clone, Copy)]
struct World {
    idx: u16,
    x: i16,
    y: i16,
    weight: i32,
}
impl World {
    fn draw(rng: &mut Rng, bank: &[Shape], percent: usize) -> Self {
        loop {
            let r = 32 + rng.below(88);
            let phase = if rng.below(4) < 3 {
                rng.below(4)
            } else {
                4 + rng.below(8)
            };
            let idx = shape_index(rng.below(3), rng.below(2), r, phase);
            if bank[idx].offsets.is_empty() {
                continue;
            }
            let mut center = [0, 1].map(|_| (r + 1 + rng.below(254 - 2 * r)) as i16);
            if rng.below(100) < percent {
                let d = (4 + rng.below(r - 6)) as i16;
                center[rng.below(2)] = if rng.below(2) == 0 { d } else { 255 - d };
            }
            return Self {
                idx: idx as u16,
                x: center[0],
                y: center[1],
                weight: 1,
            };
        }
    }
    fn contains(&self, b: &Shape, pow: &Powers, point: usize) -> bool {
        let table = &pow[b.p];
        let z = table[self.x.abs_diff((point % 256) as i16) as usize]
            + table[self.y.abs_diff((point / 256) as i16) as usize];
        z > b.lo && z <= b.hi
    }
    fn visit(&self, b: &Shape, mut add: impl FnMut(usize)) {
        for &(dx, dy) in &b.offsets {
            let x = (self.x + dx) as usize;
            let y = (self.y + dy) as usize;
            if x < SIDE && y < SIDE {
                add(x + y * SIDE);
            }
        }
    }
}

fn main() {
    let args: Vec<_> = env::args().skip(1).collect();
    assert!((4..=6).contains(&args.len()));
    let refresh = args.get(5).is_some_and(|s| s == "refresh");
    assert!(args.len() < 6 || refresh);
    assert!(args.get(4).is_none_or(|s| s == "csv" || s == "rust"));
    let n: usize = args[0].parse().unwrap();
    let mut rng = Rng(args[1].parse().unwrap());
    let alpha: usize = args[2].parse().unwrap();
    let percent: usize = args[3].parse().unwrap();
    let rust = args.get(4).is_some_and(|s| s == "rust");
    assert!(percent <= 100 && alpha <= 2 && n <= 2_000_000 && n > 0);
    assert!(!refresh || alpha == 0);
    let pow = powers();
    let bank = shapes(&pow);
    let mut votes = vec![0i32; AREA];
    let mut seen = vec![false; AREA];
    let mut live = Vec::with_capacity(n);
    let mut inverted = 0i32;
    let start = 127 * 257;
    let mut order = vec![start];
    seen[start] = true;
    for _ in 0..n {
        let mut w = World::draw(&mut rng, &bank, percent);
        let b = &bank[w.idx as usize];
        let mut count = 0usize;
        w.visit(b, |_| count += 1);
        assert!(count > 0);
        // Integer weights proportional to 1, 1/sqrt(visible size), or 1/visible size.
        let score = match alpha {
            0 => 1,
            1 => (65536 / count).isqrt(),
            _ => (4096 / count).min(512),
        } as i32;
        if w.contains(b, &pow, start) {
            inverted += score;
            w.weight = -score;
        } else {
            w.weight = score;
        }
        w.visit(b, |i| votes[i] += w.weight);
        live.push(w);
    }
    if !rust {
        println!("query,x,y,before,found,remaining,gain");
        println!("1,127,127,,,{n},");
    }
    for q in 2..=LENGTH {
        // Top up the training population at powers of two in sample count.
        // Only fresh examples predicting the whole constant prefix can vote.
        if refresh && (q - 1) % 1024 == 0 {
            let draws = n << ((q - 1) / 1024 - 1);
            for _ in 0..draws {
                let mut w = World::draw(&mut rng, &bank, percent);
                let b = &bank[w.idx as usize];
                if w.contains(b, &pow, start) {
                    if order.iter().any(|&i| !w.contains(b, &pow, i)) {
                        continue;
                    }
                    inverted += 1;
                    w.weight = -1;
                } else if b.offsets.iter().any(|&(dx, dy)| {
                    let x = (w.x + dx) as usize;
                    let y = (w.y + dy) as usize;
                    x < SIDE && y < SIDE && seen[x + SIDE * y]
                }) {
                    continue;
                }
                w.visit(b, |i| votes[i] += w.weight);
                live.push(w);
            }
        }
        let mut peak = -1;
        let mut best = 0;
        for (i, &score) in votes.iter().enumerate() {
            if score + inverted > peak && !seen[i] {
                peak = score + inverted;
                best = i;
            }
        }
        assert!(!std::mem::replace(&mut seen[best], true));
        let before = live.len();
        let mut gain = 0;
        live.retain(|w| {
            let b = &bank[w.idx as usize];
            if w.contains(b, &pow, best) == (w.weight < 0) {
                return true;
            }
            if w.weight < 0 {
                inverted += w.weight;
            }
            gain += w.weight.abs();
            w.visit(b, |i| votes[i] -= w.weight);
            false
        });
        assert_eq!(gain, peak);
        order.push(best);
        if !rust {
            println!(
                "{q},{},{},{before},{},{},{gain}",
                best % SIDE,
                best / SIDE,
                before - live.len(),
                live.len()
            );
        }
    }
    if rust {
        println!("// Generated by the radial_first example. Each entry is x + 256*y.");
        println!("#[rustfmt::skip]");
        println!("pub(super) const ORDER: [u16; {LENGTH}] = [");
        for chunk in order.chunks(12) {
            println!(
                "    {},",
                chunk
                    .iter()
                    .map(usize::to_string)
                    .collect::<Vec<_>>()
                    .join(", ")
            );
        }
        println!("];");
    }
}
