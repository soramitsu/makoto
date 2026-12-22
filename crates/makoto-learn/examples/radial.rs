//! F125. Replay F124's missed rings and fourth-power curves, then change the
//! fitter and acquisition policy separately. --holdout runs the extra byte
//! cases. --models appends the selected degree, cut count and center.
//! --paths scores each prefix on the four generated examples. The
//! remaining column counts the sampler's live parameter choices, including
//! all tied center-degree pairs for radial acquisition.
//! F126 adds --fresh for a separate byte panel, --cap=N for a single
//! hard acquisition limit and --trace for a probe history on stderr.
//!
//! A cap is scored on the corresponding prefix of a frozen trace. This
//! assumes the next query does not depend on the budget left. An exact
//! prefix is a retrospective result, invisible to the stopping rule.
use makoto_learn::{conic, radial, search, Architecture, Bounds, Config, Model, Objective, Sample};

#[path = "radial/fresh.rs"]
mod fresh;

const CAPS: [usize; 11] = [8, 12, 16, 20, 24, 32, 40, 48, 64, 72, 96];

struct Grid {
    pool: Vec<Vec<i64>>,
    side: i64,
    models: bool,
    caps: Vec<usize>,
    trace: bool,
}

impl Grid {
    fn new(side: i64, models: bool, trace: bool) -> Self {
        // Preserve F124 order on small grids and Kamotsu order for bytes.
        let pool = (0..side * side)
            .map(|i| {
                if side == 256 {
                    vec![i % side, i / side]
                } else {
                    vec![i / side, i % side]
                }
            })
            .collect();
        Self {
            pool,
            side,
            models,
            caps: CAPS.to_vec(),
            trace,
        }
    }

    fn log_trace(&self, family: &str, id: usize, t: &radial::Trace) {
        for (j, &index) in t.samples.indices.iter().enumerate() {
            let (kind, predicted, alternatives) = t
                .checks
                .iter()
                .find(|c| c.query == j + 1)
                .map(|c| (c.kind, c.predicted.to_string(), c.alternatives))
                .unwrap_or(("fit", String::new(), 0));
            let p = &self.pool[index];
            eprintln!(
                "{family},{id},{},{index},{},{},{},{},{},{kind},{predicted},{alternatives}",
                j + 1,
                p[0],
                p[1],
                t.samples.labels[j][0],
                t.cuts[j],
                t.remaining[j]
            );
        }
    }

    fn check(&self, family: &str, id: usize, label: impl Fn(i64, i64) -> bool) {
        let side = self.side;
        let bounds = [Bounds {
            min: 0,
            max: side - 1,
        }; 2];
        let output = Bounds {
            min: 0,
            max: if side == 256 { 255 } else { 1 },
        };
        let truth = |p: &[i64]| i64::from(label(p[0], p[1]));
        for active in [true, false] {
            if side == 256 && !active {
                continue;
            }
            let mut data = Vec::new();
            let mut seen = vec![false; self.pool.len()];
            let mut query = |i: usize| {
                assert!(!seen[i], "repeated query at index {i}");
                seen[i] = true;
                let x = self.pool[i].clone();
                let y = truth(&x);
                data.push(Sample { x, y });
                Ok(vec![y])
            };
            let budget = *self.caps.last().unwrap();
            let trace = if active {
                radial::probe(&self.pool, &bounds, budget, &mut query).map(|t| {
                    if self.trace {
                        self.log_trace(family, id, &t);
                    }
                    (t.stop, t.remaining)
                })
            } else {
                conic::probe(&self.pool, &bounds, budget, &mut query).map(|t| (t.stop, t.remaining))
            };
            let (stop, counts) = trace.unwrap_or_else(|e| {
                assert!(!data.is_empty(), "{e}");
                eprintln!(
                    "{family} {id} active={active} after {} queries. {e}",
                    data.len()
                );
                ("infeasible", Vec::new())
            });
            for architecture in [Architecture::Radial, Architecture::Conic] {
                if active && architecture == Architecture::Conic {
                    continue;
                }
                let policy = if active {
                    "active"
                } else if architecture == Architecture::Radial {
                    "fit_only"
                } else {
                    "previous"
                };
                let config = Config {
                    architecture,
                    objective: if side == 256 {
                        Objective::Latency
                    } else {
                        Objective::Accuracy
                    },
                    max_error: 0,
                };
                let mut last = 0;
                let mut wrong = String::new();
                let mut details = String::new();
                for &cap in &self.caps {
                    let n = cap.min(data.len());
                    let status = if n == data.len() { stop } else { "budget" };
                    if last != n {
                        last = n;
                        // The fit-only control may still use the observed rows
                        // even if the conic sampler found a contradiction.
                        let fit = search(&data[..n], &bounds, output, config).unwrap();
                        let chosen = fit
                            .ranked
                            .first()
                            .filter(|_| status != "infeasible" || policy == "fit_only")
                            .map(|f| &f.model);
                        wrong = chosen
                            .map(|model| {
                                self.pool
                                    .iter()
                                    .filter(|x| model.predict(x, output) != Some(truth(x)))
                                    .count()
                                    .to_string()
                            })
                            .unwrap_or_default();
                        if self.models {
                            details = match chosen {
                                Some(Model::Radial(c)) => format!(
                                    ",{},{},{},{}",
                                    c.degree,
                                    c.thresholds.len(),
                                    c.center[0],
                                    c.center[1]
                                ),
                                Some(Model::Conic(c)) => {
                                    format!(",2,1,{},{}", c.center[0], c.center[1])
                                }
                                Some(Model::Constant(_)) => ",0,0,,".into(),
                                _ => ",,,,".into(),
                            };
                        }
                    }
                    let centers = counts
                        .get(n - 1)
                        .map(ToString::to_string)
                        .unwrap_or_default();
                    println!("{family},{id},{side},{policy},{cap},{n},{status},{centers},{wrong}{details}");
                }
            }
        }
    }
}

fn main() {
    let mut models = false;
    let mut holdout = false;
    let mut paths = false;
    let mut fresh = false;
    let mut trace = false;
    let mut cap = None;
    for arg in std::env::args().skip(1) {
        match arg.as_str() {
            "--models" => models = true,
            "--holdout" => holdout = true,
            "--paths" => paths = true,
            "--trace" => trace = true,
            "--fresh" => fresh = true,
            x if x.starts_with("--cap=") && cap.is_none() => {
                let n = x[6..].parse::<usize>().expect("integer probe cap");
                assert!((2..=256).contains(&n), "choose a cap from 2 to 256");
                cap = Some(n);
            }
            _ => panic!("unknown option {arg}"),
        }
    }
    assert!(
        usize::from(paths) + usize::from(fresh) + usize::from(holdout) <= 1,
        "choose one panel"
    );
    assert!(!paths || cap.is_none(), "--paths needs prefix scores");
    if trace {
        eprintln!("family,id,query,index,x,y,label,cuts,remaining,kind,predicted,alternatives");
    }
    let extra = if models { ",degree,thresholds,h,k" } else { "" };
    println!("family,id,side,policy,cap,queries,stop,remaining,errors{extra}");
    let mut grid = Grid::new(
        if holdout || fresh || paths { 256 } else { 32 },
        models,
        trace,
    );
    if let Some(n) = cap {
        grid.caps = vec![n];
    }
    if fresh {
        fresh::run(&grid);
        return;
    }
    if paths {
        grid.caps = (2..=48).collect();
        for (name, h, k, degree, radii) in [
            ("ring", 113, 131, 2, vec![34i64, 83]),
            ("quartic", 142, 117, 4, vec![69]),
            ("frame", 104, 142, 4, vec![42, 88]),
            ("shells", 136, 122, 2, vec![28, 62, 97]),
        ] {
            grid.check(name, 0, |x, y| {
                let s = (x - h).pow(degree) + (y - k).pow(degree);
                radii.iter().filter(|r| s > r.pow(degree)).count() % 2 == 1
            });
        }
        return;
    }
    if !holdout {
        // Exactly F124's two negative panels and isolated positive.
        for i in 0..6 {
            let r = i as i64 + 6;
            grid.check("ring", i, |x, y| {
                ((r - 2).pow(2)..=r * r).contains(&((x - 15).pow(2) + (y - 15).pow(2)))
            });
            grid.check("power4", i, |x, y| {
                (x - 15).pow(4) + (y - 15).pow(4) > r.pow(4)
            });
        }
        grid.check("spike", 0, |x, y| x == 7 && y == 17);
    }
    for i in 0..if holdout { 4 } else { 6 } {
        let j = i as i64;
        let (h, k, r, w) = if holdout {
            (
                55 + (71 * j + 17) % 143,
                55 + (97 * j + 32) % 143,
                55 + (31 * j + 3) % 47,
                16 + j,
            )
        } else {
            (
                7 + (5 * j + 2) % 18,
                7 + (7 * j + 3) % 18,
                8 + (5 * j + 1) % 6,
                2 + j % 2,
            )
        };
        let flipped = i % 2 == 1;
        let q = |x: i64, y: i64, p: u32| (x - h).pow(p) + (y - k).pow(p);
        if !holdout {
            grid.check("disk", i, |x, y| (q(x, y, 2) > r * r) ^ flipped);
            // A tilted ellipse cannot generally be described by concentric
            // boundaries of a single sum of like powers.
            grid.check("tilted", i, |x, y| {
                let (u, v) = (x - h, y - k);
                (u * u + u * v + 2 * v * v > r * r) ^ flipped
            });
        }
        grid.check("quartic", i, |x, y| (q(x, y, 4) > r.pow(4)) ^ flipped);
        if holdout {
            // The sampler favors integer radii. Give it cutoffs that
            // pass through off-axis points instead. Also test degree 6.
            for (p, family, bands) in [(2, "offset2", 2), (4, "offset4", 1), (6, "offset6", 3)] {
                let cuts: Vec<i64> = (0..bands)
                    .map(|m| (r - m * w).pow(p) + (11 + 3 * m + j).pow(p))
                    .collect();
                assert!(cuts.iter().all(|&z| (0i64..=256).all(|a| a.pow(p) != z)));
                grid.check(family, i, |x, y| {
                    let s = q(x, y, p);
                    (cuts.iter().filter(|&&z| s > z).count() % 2 == 1) ^ flipped
                });
            }
        }
        for (power, band, shells) in [(2, "shifted_ring", "shells2"), (4, "frame", "shells4")] {
            let interval = (r - w).pow(power)..=r.pow(power);
            grid.check(band, i, |x, y| interval.contains(&q(x, y, power)) ^ flipped);
            grid.check(shells, i, |x, y| {
                let s = q(x, y, power);
                (s <= (r - 2 * w).pow(power) || interval.contains(&s)) ^ flipped
            });
        }
    }
}
