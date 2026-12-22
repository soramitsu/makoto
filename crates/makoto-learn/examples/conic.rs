//! F124. Acquire a trace before scoring its prefixes. No scorer feedback
//! reaches the sampler, which sees a single binary label per requested row.
use makoto_learn::{conic, oblique, search, Architecture, Bounds, Config, Objective, Sample};

fn check(name: &str, id: usize, side: i64, label: impl Fn(i64, i64) -> bool) {
    // Preserve F123 order on small grids, Kamotsu order on byte pairs.
    let pool: Vec<_> = (0..side * side)
        .map(|i| {
            if side == 256 {
                vec![i % side, i / side]
            } else {
                vec![i / side, i % side]
            }
        })
        .collect();
    let bounds = [Bounds {
        min: 0,
        max: side - 1,
    }; 2];
    let output = Bounds {
        min: 0,
        max: if side == 256 { 255 } else { 1 },
    };
    let truth = |x: &[i64]| i64::from(label(x[0], x[1]));
    for active in [true, false] {
        if !active && side == 256 {
            continue;
        }
        let mut data = Vec::new();
        let mut query = |i: usize| {
            let x = pool[i].clone();
            let y = truth(&x);
            data.push(Sample { x, y });
            Ok(vec![y])
        };
        let (stop, remaining) = if active {
            match conic::probe(&pool, &bounds, 64, &mut query) {
                Ok(t) => (t.stop, t.remaining),
                Err(reason) => {
                    assert!(reason.starts_with("no separating conic"), "{reason}");
                    ("infeasible", Vec::new())
                }
            }
        } else {
            (
                oblique::probe(&pool, 64, &mut query).unwrap().stop,
                Vec::new(),
            )
        };
        let paths = std::env::args().nth(1).as_deref() == Some("--paths");
        let prefixes: Vec<_> = (2..=data.len()).collect();
        let caps: &[usize] = if paths {
            &prefixes
        } else if side == 256 {
            &[16, 20, 24, 28, 32, 36, 40, 48, 64]
        } else {
            &[8, 9, 10, 11, 12, 16, 20, 24, 32, 48, 64]
        };
        for &cap in caps {
            let n = cap.min(data.len());
            let status = if n == data.len() { stop } else { "budget" };
            for architecture in [Architecture::Conic, Architecture::Geometry] {
                if active && architecture == Architecture::Geometry {
                    continue;
                }
                let config = Config {
                    architecture,
                    objective: if side == 256 {
                        Objective::Latency
                    } else {
                        Objective::Accuracy
                    },
                    max_error: 0,
                };
                let fit = search(&data[..n], &bounds, output, config).unwrap();
                let errors = fit.ranked.first().map(|f| {
                    pool.iter()
                        .filter(|x| f.model.predict(x, output) != Some(truth(x)))
                        .count()
                });
                if status == "agreement"
                    && active
                    && name != "ring"
                    && name != "power4"
                    && name != "spike"
                {
                    assert_eq!(errors, Some(0), "{name} {id}");
                }
                let policy = if active {
                    "active"
                } else if architecture == Architecture::Conic {
                    "fit_only"
                } else {
                    "previous"
                };
                let wrong = errors.map(|e| e.to_string()).unwrap_or_default();
                let left = remaining
                    .get(n - 1)
                    .map(ToString::to_string)
                    .unwrap_or_default();
                if paths {
                    let point = &data[n - 1];
                    let x = point.x[0];
                    let y = point.x[1];
                    let makoto_learn::Model::Conic(cut) = &fit.ranked[0].model else {
                        panic!("expected two classes")
                    };
                    let [h, k] = cut.center;
                    let [a, b, c] = cut.weights;
                    println!(
                        "{name},{n},{x},{y},{h},{k},{a},{b},{c},{},{},{},{wrong}",
                        cut.threshold, cut.below, cut.above
                    );
                } else {
                    println!("{name},{id},{side},{policy},{cap},{n},{status},{left},{wrong}");
                }
            }
        }
    }
}

fn main() {
    let paths = std::env::args().nth(1).as_deref() == Some("--paths");
    if paths {
        println!("family,queries,last_x,last_y,h,k,a,b,c,threshold,below,above,errors");
    } else {
        println!("family,id,side,policy,cap,queries,stop,centers,errors");
    }
    // Additional byte cases after freezing the policy. Vary both the
    // signs of the outputs and the geometry, including clipped shapes.
    if std::env::args().nth(1).as_deref() == Some("--holdout") {
        for i in 0..8 {
            let j = i as i64;
            let h = 33 + (61 * j + 14) % 189;
            let k = 33 + (107 * j + 96) % 189;
            let r = 27 + (43 * j + 21) % 67;
            for (name, [a, b, c], t) in [
                ("circle", [1, 0, 1], r * r),
                ("oval", [2, 0, 3], r * r),
                ("cross", [3, -2, 1], r * r),
                ("indefinite", [2, 1, -2], r * (j - 3) * 11),
            ] {
                check(name, i, 256, |x, y| {
                    let u = x - h;
                    let v = y - k;
                    (a * u * u + b * u * v + c * v * v > t) ^ (i % 2 == 1)
                });
            }
        }
        return;
    }
    check("disk", 0, 256, |x, y| {
        (x - 113).pow(2) + (y - 137).pow(2) > 4489
    });
    check("ellipse", 0, 256, |x, y| {
        (x - 144).pow(2) + 3 * (y - 99).pow(2) > 6889
    });
    check("rotated", 0, 256, |x, y| {
        2 * (x - 101).pow(2) + (x - 101) * (y - 146) + (y - 146).pow(2) > 6241
    });
    check("saddle", 0, 256, |x, y| (x - 117) * (y - 131) > 2304);
    if paths {
        return;
    }
    for i in 0..15 {
        check("centered", i, 32, |x, y| {
            (x - 15).pow(2) + (y - 15).pow(2) > (i as i64 + 1).pow(2)
        });
    }
    for i in 0..16 {
        let j = i as i64;
        let h = 5 + 7 * j % 22;
        let k = 5 + 13 * j % 22;
        let r = 4 + 7 * j % 10;
        check("shifted", i, 32, |x, y| {
            (x - h).pow(2) + (y - k).pow(2) > r * r
        });
        check("axis_ellipse", i, 32, |x, y| {
            (x - h).pow(2) + (2 + j % 3) * (y - k).pow(2) <= r * r
        });
        check("tilted", i, 32, |x, y| {
            (2 + j % 2) * (x - h).pow(2)
                + (1 - 2 * (j % 2)) * (x - h) * (y - k)
                + 2 * (y - k).pow(2)
                > r * r
        });
        check("hyperbola", i, 32, |x, y| (x - h) * (y - k) > 3 * j - 20);
    }
    for i in 0..6 {
        let r = i as i64 + 6;
        check("ring", i, 32, |x, y| {
            ((r - 2).pow(2)..=r * r).contains(&((x - 15).pow(2) + (y - 15).pow(2)))
        });
        check("power4", i, 32, |x, y| {
            (x - 15).pow(4) + (y - 15).pow(4) > r.pow(4)
        });
    }
    check("spike", 0, 32, |x, y| x == 7 && y == 17);
}
