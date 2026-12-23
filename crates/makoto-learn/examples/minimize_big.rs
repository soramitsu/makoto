//! Compare searches over arbitrary-precision integers at equal call budgets.
//!
//!     cargo run --release --locked --offline -p makoto-learn --example minimize_big
//!
//! prints one table per family. Add `-- --csv` for every run, or `--set tune`
//! for the instances used while choosing the search policies. The default set
//! was only used for the published tables. `--help` lists the other options.
use makoto_learn::minimize::big;
use num_bigint::BigInt;
use num_traits::Signed;
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::{Duration, Instant};

#[path = "minimize_big/families.rs"]
mod families;
#[path = "minimize_big/legacy.rs"]
mod legacy;

use families::{Bound, Instance, Random, FAMILIES};

// The last three give the current search a guide: the objective with every
// input displaced by up to 1/64 of its magnitude, another random instance of
// the family, and the negated objective.
const METHODS: [&str; 6] = [
    "random",
    "lines",
    "model",
    "guided",
    "unrelated",
    "opposite",
];
const LEVELS: [&str; 3] = ["1%", "1e-6", "exact"];

/// What one search achieved. Levels close all but 1/100, all but 1/10^6 or all
/// of the gap between the first conventional start and the exact minimum.
struct Row {
    family: usize,
    bits: usize,
    dimensions: usize,
    case: usize,
    method: usize,
    calls: usize,
    hits: [Option<usize>; 3],
    // log2 of the remaining fraction of the initial gap.
    gap: f64,
    // For an objective without a minimum, the bits of its best negative value.
    depth: i64,
    escaped: bool,
    search: Duration,
}

struct Trial<'a> {
    instance: &'a Instance,
    trace: bool,
    limits: Option<[BigInt; 3]>,
    hits: [Option<usize>; 3],
    best: Option<BigInt>,
    calls: usize,
    objective: Duration,
    center: Vec<BigInt>,
}

impl Trial<'_> {
    // Stop at the minimum. No search learns its value in advance.
    fn measure(&mut self, x: &[BigInt]) -> Result<BigInt, String> {
        let start = Instant::now();
        for (x, (lo, hi)) in x.iter().zip(&self.instance.bounds) {
            assert!(lo.as_ref().is_none_or(|l| l <= x) && hi.as_ref().is_none_or(|h| x <= h));
        }
        let y = (self.instance.objective)(x);
        self.calls += 1;
        if self.trace {
            // Print the distance from the best input so far as signed bit counts.
            let moves: Vec<_> = x
                .iter()
                .zip(&self.center)
                .map(|(x, c)| {
                    let d = x - c;
                    format!("{}{:.1}", if d.is_negative() { "-" } else { "+" }, log2(&d))
                })
                .collect();
            let gap = match &self.limits {
                Some(l) => log2(&(&y - &l[2])),
                None => log2(&y),
            };
            let better = self.best.as_ref().is_none_or(|b| y < *b);
            println!(
                "{:4} {} {gap:9.2}  [{}]",
                self.calls,
                if better { "*" } else { " " },
                moves.join(" ")
            );
            if better {
                self.center = x.to_vec();
            }
        }
        if self.best.as_ref().is_none_or(|b| y < *b) {
            if let Some(limits) = &self.limits {
                for (hit, limit) in self.hits.iter_mut().zip(limits) {
                    if hit.is_none() && y <= *limit {
                        *hit = Some(self.calls);
                    }
                }
                assert!(y >= limits[2], "the stated optimum is wrong");
            }
            self.best = Some(y.clone());
        }
        self.objective += start.elapsed();
        if self.hits[2].is_some() {
            return Err("done".into());
        }
        Ok(y)
    }
}

// Conventional start: zero, the finite endpoint or the midpoint of a side.
fn origin(bounds: &[Bound]) -> Vec<BigInt> {
    bounds
        .iter()
        .map(|b| match b {
            (Some(l), Some(h)) => (l + h + 1u8) >> 1,
            (None, None) => BigInt::ZERO,
            (Some(x), None) | (None, Some(x)) => x.clone(),
        })
        .collect()
}

// Uniform on bounded axes. An open side has no uniform distribution, so
// draw a scale first: up to 2^e bits with e uniform on 0..=15.
fn random(bounds: &[Bound], rng: &mut Random) -> Vec<BigInt> {
    let mut draw = |b: &Bound| {
        if let (Some(l), Some(h)) = b {
            return rng.uniform(l, h);
        }
        let cap = 1i64 << rng.within(0, 15);
        let bits = rng.within(0, cap);
        let x = rng.below(bits as usize);
        match b {
            (Some(l), _) => l + x,
            (_, Some(h)) => h - x,
            _ => rng.sign(x),
        }
    };
    bounds.iter().map(&mut draw).collect()
}

fn log2(x: &BigInt) -> f64 {
    let shift = x.bits().saturating_sub(60);
    let top: BigInt = x.abs() >> shift;
    (u64::try_from(top).unwrap() as f64).log2() + shift as f64
}

struct Setup {
    set: u64,
    budget: usize,
    trace: bool,
    // The number of random candidates that replace the domain.
    pool: Option<usize>,
}

// Candidates within twice the magnitude of the minimizer, or the whole box.
fn candidates(instance: &Instance, bits: usize, n: usize, rng: &mut Random) -> Vec<Vec<BigInt>> {
    let reach = BigInt::from(1u8) << (bits + 1);
    let draw = |rng: &mut Random, (lo, hi): &Bound| {
        let low = lo
            .clone()
            .unwrap_or_else(|| hi.as_ref().map_or(-&reach, |h| h - &reach));
        let high = hi
            .clone()
            .unwrap_or_else(|| lo.as_ref().map_or(reach.clone(), |l| l + &reach));
        rng.uniform(&low, &high)
    };
    let row = |rng: &mut Random| instance.bounds.iter().map(|b| draw(rng, b)).collect();
    (0..n).map(|_| row(rng)).collect()
}

fn run(method: usize, key: (usize, usize, usize, usize), setup: &Setup) -> Row {
    let (family, bits, dimensions, case) = key;
    let Setup {
        set, budget, trace, ..
    } = *setup;
    let name = FAMILIES[family];
    let mut instance = families::instance(set, name, bits, dimensions, case);
    let mut rng = Random(families::seed(!set, name, bits, dimensions, case));
    let pool = setup.pool.map(|n| candidates(&instance, bits, n, &mut rng));
    let mut first = (instance.objective)(&origin(&instance.bounds));
    if let Some(rows) = &pool {
        // The best candidate replaces the minimum. Every search starts with
        // the first one.
        first = (instance.objective)(&rows[0]);
        instance.optimum = rows.iter().map(|x| (instance.objective)(x)).min();
    }
    let limits = instance.optimum.as_ref().map(|low| {
        let gap = &first - low;
        [low + &gap / 100u8, low + &gap / 1_000_000u32, low.clone()]
    });
    let mut trial = Trial {
        instance: &instance,
        limits,
        hits: [None; 3],
        best: None,
        calls: 0,
        objective: Duration::ZERO,
        trace,
        center: origin(&instance.bounds),
    };
    if trace {
        println!(
            "{name} {bits} bits, {dimensions} coordinates, case {case}, {}",
            METHODS[method]
        );
    }
    let mut escaped = false;
    let start = Instant::now();
    match (method, &pool) {
        (0, Some(rows)) => {
            // Rows are already in random order.
            let _ = rows
                .iter()
                .take(budget)
                .try_for_each(|x| trial.measure(x).map(drop));
        }
        (1, Some(rows)) => {
            let _ = legacy::minimize_pool(rows, budget, None, None, |i| trial.measure(&rows[i]));
        }
        (_, Some(rows)) => {
            let _ = big::minimize_pool(rows, budget, None, None, |i| trial.measure(&rows[i]));
        }
        (0, None) => {
            while trial.calls < budget && trial.measure(&random(&instance.bounds, &mut rng)).is_ok()
            {
            }
        }
        (1, None) => {
            let _ = legacy::minimize(&instance.bounds, budget, None, None, |x| trial.measure(x));
        }
        (_, None) => {
            let shift: Vec<BigInt> = (0..dimensions)
                .map(|_| {
                    let x = rng.below(bits.saturating_sub(6).max(1));
                    rng.sign(x)
                })
                .collect();
            let objective = &instance.objective;
            let other = families::instance(!set, name, bits, dimensions, case);
            let guide: Option<big::Guide> = match METHODS[method] {
                "guided" => Some(Box::new(|x| {
                    let x: Vec<_> = x.iter().zip(&shift).map(|(x, s)| x + s).collect();
                    Some(objective(&x))
                })),
                "unrelated" => Some(Box::new(|x| Some((other.objective)(x)))),
                "opposite" => Some(Box::new(|x| Some(-objective(x)))),
                _ => None,
            };
            let search = big::Search {
                bounds: &instance.bounds,
                budget,
                guide,
                ..Default::default()
            };
            if let Ok(run) = search.run(|x| trial.measure(x)) {
                assert_eq!(run.observations.len(), trial.calls);
                escaped = run.descent.is_some();
            }
        }
    }
    let search = start.elapsed().saturating_sub(trial.objective);
    let best = trial.best.unwrap();
    let gap = instance.optimum.as_ref().map_or(f64::NAN, |low| {
        let left = &best - low;
        if left.is_positive() {
            log2(&left) - log2(&(&first - low))
        } else {
            f64::NEG_INFINITY
        }
    });
    Row {
        family,
        bits,
        dimensions,
        case,
        method,
        calls: trial.calls,
        hits: trial.hits,
        gap,
        depth: if best.is_negative() {
            best.bits() as i64
        } else {
            -1
        },
        escaped,
        search,
    }
}

// Misses count as the budget plus one, and print as a lower bound.
fn quantile(calls: &mut [usize], q: f64, budget: usize) -> String {
    calls.sort_unstable();
    let i = ((calls.len() as f64 * q).ceil() as usize).clamp(1, calls.len()) - 1;
    if calls[i] > budget {
        format!(">{budget}")
    } else {
        calls[i].to_string()
    }
}

fn summary(rows: &[&Row], budget: usize) -> String {
    let n = rows.len();
    let mut out = String::new();
    if rows[0].depth != 0 && rows[0].gap.is_nan() {
        let mut depth: Vec<_> = rows.iter().map(|r| r.depth).collect();
        depth.sort_unstable();
        let flagged = rows.iter().filter(|r| r.escaped).count();
        out += &format!(
            "best has {} bits (median), flagged {flagged}/{n} |||",
            depth[n / 2]
        );
    } else {
        for level in 0..LEVELS.len() {
            let mut calls: Vec<_> = rows
                .iter()
                .map(|r| r.hits[level].unwrap_or(budget + 1))
                .collect();
            let hits = calls.iter().filter(|&&c| c <= budget).count();
            out += &format!(
                " {:.0}%, {}, {} |",
                100. * hits as f64 / n as f64,
                quantile(&mut calls, 0.5, budget),
                quantile(&mut calls, 0.9, budget)
            );
        }
        let mut gaps: Vec<_> = rows.iter().map(|r| r.gap).collect();
        gaps.sort_by(f64::total_cmp);
        let middle = gaps[n / 2];
        out += &if middle == f64::NEG_INFINITY {
            " 0 |".to_owned()
        } else {
            format!(" 2^{middle:.0} |")
        };
    }
    let mut times: Vec<_> = rows.iter().map(|r| r.search).collect();
    times.sort_unstable();
    out + &format!(" {:.2} |", times[n / 2].as_secs_f64() * 1e3)
}

const HELP: &str = "options:
  --set tune|seen|seen-too|holdout
                        choose the random instances (default holdout)
  --families A,B        default all
  --bits A,B            default 8,64,128,256,1024,4096,16384
  --dims A,B            default 1,2,3,5,8
  --methods A,B         random, lines (the previous search) and model (the current one),
                        or model with a guide: guided, unrelated, opposite
  --pool N              search N random candidates instead of the whole domain
  --budget N            calls per search (default 256)
  --cases N             instances per family, width and dimension (default 12)
  --case N              only this instance
  --by family,bits,dims columns that split the table (default family)
  --jobs N              parallel searches (default 8)
  --csv                 print every search instead
  --trace               also print every call: improvement, log2 of the gap and
                        log2 of the move from the best input. Use --jobs 1";

fn main() {
    let mut options: BTreeMap<String, String> = BTreeMap::new();
    let mut args = std::env::args().skip(1);
    while let Some(flag) = args.next() {
        let value = match flag.as_str() {
            "--csv" | "--trace" => String::new(),
            "--set" | "--families" | "--bits" | "--dims" | "--methods" | "--budget" | "--cases"
            | "--case" | "--by" | "--jobs" | "--pool" => args.next().unwrap_or_default(),
            _ => {
                eprintln!("{HELP}");
                std::process::exit(2);
            }
        };
        options.insert(flag, value);
    }
    let text =
        |flag: &str, default: &str| options.get(flag).map_or(default, String::as_str).to_owned();
    let numbers = |flag: &str, default: &str| -> Vec<usize> {
        text(flag, default)
            .split(',')
            .map(|s| s.parse().expect("a number"))
            .collect()
    };
    let choose = |flag: &str, names: &[&str], default: usize| -> Vec<usize> {
        text(flag, &names[..default].join(","))
            .split(',')
            .map(|s| names.iter().position(|n| *n == s).expect("a known name"))
            .collect()
    };
    let set = match text("--set", "holdout").as_str() {
        "tune" => 1,
        // Both were held out and scored once. Defects found elsewhere then led
        // to changes, so the tables use new instances: first a one-sided corner
        // test passed for independence, then rounding hid the curvature.
        "seen" => 2,
        "seen-too" => 3,
        "holdout" => 4,
        _ => panic!("--set takes tune, seen, seen-too or holdout"),
    };
    let budget = numbers("--budget", "256")[0];
    let cases = numbers("--cases", "12")[0];
    let only = options
        .get("--case")
        .map(|c| c.parse::<usize>().expect("a number"));
    let setup = Setup {
        set,
        budget,
        trace: options.contains_key("--trace"),
        pool: options.get("--pool").map(|n| n.parse().expect("a number")),
    };
    let mut work = Vec::new();
    for family in choose("--families", &FAMILIES, FAMILIES.len()) {
        for &bits in &numbers("--bits", "8,64,128,256,1024,4096,16384") {
            for &d in &numbers("--dims", "1,2,3,5,8") {
                // These families need at least two interacting coordinates.
                if d == 1
                    && matches!(
                        FAMILIES[family],
                        "rotated" | "rounded" | "ripples" | "crossed" | "valley" | "parabola"
                    )
                {
                    continue;
                }
                for case in only.map_or(0..cases, |c| c..c + 1) {
                    for method in choose("--methods", &METHODS, 3) {
                        work.push((method, (family, bits, d, case)));
                    }
                }
            }
        }
    }
    // Start with the widest instances, but report in a fixed order.
    let mut order: Vec<usize> = (0..work.len()).collect();
    order.sort_by_key(|&i| std::cmp::Reverse(work[i].1 .1 * work[i].1 .2));
    let next = AtomicUsize::new(0);
    let rows = Mutex::new(BTreeMap::new());
    std::thread::scope(|s| {
        for _ in 0..numbers("--jobs", "8")[0] {
            s.spawn(|| {
                while let Some(&i) = order.get(next.fetch_add(1, Ordering::Relaxed)) {
                    let (method, key) = work[i];
                    let row = run(method, key, &setup);
                    rows.lock().unwrap().insert(i, row);
                }
            });
        }
    });
    let rows: Vec<Row> = rows.into_inner().unwrap().into_values().collect();

    if options.contains_key("--csv") {
        println!("family,bits,dimensions,case,method,calls,hit_1pct,hit_1e6,hit_exact,log2_gap,depth,escaped,search_us");
        for r in &rows {
            let hit = |i: usize| r.hits[i].map(|n| n.to_string()).unwrap_or_default();
            println!(
                "{},{},{},{},{},{},{},{},{},{:.1},{},{},{}",
                FAMILIES[r.family],
                r.bits,
                r.dimensions,
                r.case,
                METHODS[r.method],
                r.calls,
                hit(0),
                hit(1),
                hit(2),
                r.gap,
                r.depth,
                r.escaped,
                r.search.as_micros()
            );
        }
        return;
    }
    println!("Hits, median calls and 90th percentile calls within {budget} calls.\n");
    let by = text("--by", "family");
    let mut groups: BTreeMap<Vec<usize>, (String, Vec<&Row>)> = BTreeMap::new();
    for r in &rows {
        let (mut key, mut label) = (Vec::new(), String::new());
        for column in by.split(',') {
            let (rank, name) = match column {
                "family" => (r.family, FAMILIES[r.family].to_owned()),
                "bits" => (r.bits, r.bits.to_string()),
                "dims" => (r.dimensions, r.dimensions.to_string()),
                _ => panic!("--by takes family, bits or dims"),
            };
            key.push(rank);
            label += &format!("| {name} ");
        }
        // Pooling families would mix objectives with and without a minimum.
        if !by.contains("family") && r.gap.is_nan() {
            continue;
        }
        key.push(r.method);
        groups
            .entry(key)
            .or_insert_with(|| (format!("{label}| {} |", METHODS[r.method]), Vec::new()))
            .1
            .push(r);
    }
    let columns = by.split(',').count();
    println!(
        "{}| search | {} | median gap left | search ms |",
        by.split(',').map(|c| format!("| {c} ")).collect::<String>(),
        LEVELS.join(" | ")
    );
    println!("|{}", " --- |".repeat(columns + 1 + LEVELS.len() + 2));
    for (label, rows) in groups.values() {
        println!("{label}{}", summary(rows, budget));
    }
}
