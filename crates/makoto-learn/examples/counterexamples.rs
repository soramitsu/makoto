//! Every mode queries a checked Makoto teacher. Only guided probes can
//! inspect its Core. Feedback receives runtime comparison orderings in
//! addition to labels. The independent Rust reference checks each label and
//! scores the same targeted panels as before. Probes can overlap a panel.
//! Pass `--multiple` to measure several isolated exceptions per teacher
//! without supplying a vocabulary, using the same training and base panels.
//! `--audit-labels` compares the label-only transcripts on paired versions
//! of those teachers, then spends any unused calls on fresh blind probes.
//! Add `--bit` to the default or `--multiple` suite to include parity.
//! `--fresh` compares parity and full orderings on the 512 additional
//! teachers. `--parity-case` runs all multiple-exception controls on the
//! one teacher missed by the original parity search.
//! `--paired` places two pairs of guards in two bins. `--held` uses
//! 1,024 further teachers. `--cancellations` runs all controls on the
//! 14 misses from these two sets in build ec014a29.
//! `--stress` and `--stress-held` repeat these layouts on 128 and
//! 1,024 new teachers. `--close-pairs` runs all controls on the two
//! misses in build 40e3dc12. `--two` tests one guard per bin on 64 teachers.
//! `--tight-stress` and `--tight-held` replay another 128 and 1,024
//! teachers. `--tight` runs all controls on the two misses in build
//! 84bde429. `--random-two` gives 256 teachers two independent guards.
//! `--extra` and `--blind` each replay 1,408 teachers across these three
//! layouts. `--three` runs all controls on the three misses in build 1ceebfc9.
use makoto_core::{FnId, IntTy, Program};
use makoto_front::{check_package, Options};
use makoto_interp::{Interpreter, Outcome, Run, Value};
use makoto_learn::induction::{
    comparison_bit, learn_checked_with_core, learn_opaque, learn_with_bit, learn_with_feedback,
    Costs, Counterexamples, Ranking, Stats, MAX_OPAQUE_QUERIES, QUERY_LIMIT, WORK_LIMIT,
};
use std::cmp::Ordering;

#[path = "counterexamples/labels.rs"]
mod labels;

fn draw(state: &mut u64, max: u64) -> u64 {
    *state ^= *state << 13;
    *state ^= *state >> 7;
    *state ^= *state << 17;
    *state & max
}

// A simulated roster of possible IDs. Only the assisted arms receive
// the pooled, sorted scalar values. There are no pairs, field names or
// answers in it. The unrelated control replaces the eight relevant IDs.
struct Roster {
    values: Vec<u64>,
    unrelated: Vec<u64>,
}

impl Roster {
    fn new(width: u32, pairs: &[([u64; 2], [u64; 2]); 4]) -> Self {
        let mask = u64::MAX >> (64 - width);
        let mut state = 0x243f_6a88_85a3_08d3 ^ u64::from(width);
        let mut values: Vec<_> = pairs.iter().flat_map(|(_, ids)| *ids).collect();
        let mut unrelated = vec![];
        while unrelated.len() < 64 {
            let x = draw(&mut state, mask);
            if x != 0 && !values.contains(&x) && !unrelated.contains(&x) {
                unrelated.push(x);
            }
        }
        values.extend_from_slice(&unrelated[..56]);
        values.sort_unstable();
        unrelated.sort_unstable();
        Self { values, unrelated }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Suite {
    Wide,
    Multiple,
    AuditLabels,
    Fresh,
    ParityCase,
    Paired,
    Held,
    Cancellations,
    Stress,
    StressHeld,
    ClosePairs,
    Two,
    Tight,
    TightStress,
    TightHeld,
    RandomTwo,
    Extra,
    Blind,
    Three,
}

impl Suite {
    fn comparisons_only(self) -> bool {
        matches!(
            self,
            Self::Fresh
                | Self::Paired
                | Self::Held
                | Self::Stress
                | Self::StressHeld
                | Self::TightStress
                | Self::TightHeld
                | Self::RandomTwo
                | Self::Extra
                | Self::Blind
        )
    }
}

struct Trial<'a> {
    suite: Suite,
    bit: bool,
    roster: &'a Roster,
    costs: &'a Costs,
    rows: &'a [Vec<u64>],
    w: u32,
    seed: u64,
}

impl Trial<'_> {
    fn run(
        &self,
        case: &str,
        panel: &[[u64; 2]],
        body: &str,
        reference: impl Fn(u64, u64) -> u64 + Sync,
    ) {
        let ty = match self.w {
            32 => IntTy::U32,
            64 => IntTy::U64,
            _ => unreachable!(),
        };
        let source = format!("fn teacher(x: {ty}, y: {ty}) -> {ty} {{ {body} }}\nfn main() {{}}\n");
        let opts = Options {
            package: "widebench".into(),
            ..Default::default()
        };
        let program = check_package(&[("src/main.mkt", source.as_bytes())], &opts)
            .unwrap_or_else(|e| panic!("{source}\n{e:?}"))
            .program;
        let id = FnId(
            program
                .fns
                .iter()
                .position(|f| f.name.name == "teacher")
                .unwrap() as u32,
        );
        let args = |r: &[u64]| [Value::Int(r[0].into(), ty), Value::Int(r[1].into(), ty)];
        let label = |r: &[u64], run: Run| {
            assert!(
                run.contracts_ok()
                    && run.unknown.is_empty()
                    && run.conformance.is_empty()
                    && run.dropped_records == 0
            );
            let Outcome::Returned(Value::Int(value, actual)) = run.outcome else {
                panic!("{case}: teacher did not return a word");
            };
            assert_eq!(actual, ty);
            assert_eq!(value, i128::from(reference(r[0], r[1])), "{case} {r:?}");
            value as u64
        };
        let interpreter = Interpreter::new(&program)
            .unwrap()
            .with_contract_checking(false);
        interpreter
            .with_function_runner(id, |call| {
                let teacher = |r: &[u64]| (label(r, call(&args(r)).unwrap()), Vec::new());
                if self.suite == Suite::AuditLabels {
                    labels::compare(self, case, panel, |r| teacher(r).0, &reference);
                } else if !self.suite.comparisons_only() {
                    self.compare(case, panel, Some((&program, id)), teacher, &reference);
                }
                // Check the reference even at panel points never queried during fitting.
                for row in panel {
                    teacher(row);
                }
            })
            .unwrap();
        if self.suite == Suite::AuditLabels {
            return;
        }
        // This separate runner gives the learner orderings, no Core or vocabulary.
        interpreter
            .with_comparison_runner(id, |call| {
                let teacher = |r: &[u64]| {
                    let (run, comparisons) = call(&args(r)).unwrap();
                    (label(r, run), comparisons)
                };
                self.compare(case, panel, None, teacher, &reference);
            })
            .unwrap();
    }

    fn compare(
        &self,
        case: &str,
        panel: &[[u64; 2]],
        core: Option<(&Program, FnId)>,
        teacher: impl Fn(&[u64]) -> (u64, Vec<Ordering>),
        reference: impl Fn(u64, u64) -> u64,
    ) {
        let Self {
            roster,
            costs,
            rows,
            w,
            seed,
            ..
        } = *self;
        let multiple = self.suite != Suite::Wide;
        let labels: Vec<_> = rows.iter().map(|r| teacher(r).0).collect();
        let opaque = Counterexamples::Opaque;
        let blind: &[u64] = &[];
        for (mode, name, values, limit) in [
            (Counterexamples::Off, "off", blind, QUERY_LIMIT),
            (Counterexamples::Boundary, "boundary", blind, QUERY_LIMIT),
            (Counterexamples::Auto, "auto", blind, QUERY_LIMIT),
            (Counterexamples::Guided, "guided", blind, QUERY_LIMIT),
            (opaque, "opaque", blind, QUERY_LIMIT),
            (opaque, "opaque2x", blind, MAX_OPAQUE_QUERIES),
            (opaque, "unrelated", &roster.unrelated, QUERY_LIMIT),
            (opaque, "values", &roster.values, QUERY_LIMIT),
            (opaque, "values2x", &roster.values, MAX_OPAQUE_QUERIES),
            (Counterexamples::Feedback, "feedback", blind, QUERY_LIMIT),
            (Counterexamples::Bit, "constant", blind, QUERY_LIMIT),
            (Counterexamples::Bit, "any_equal", blind, QUERY_LIMIT),
            (Counterexamples::Bit, "first_less", blind, QUERY_LIMIT),
            (Counterexamples::Bit, "bit", blind, QUERY_LIMIT),
        ] {
            if self.suite.comparisons_only() && !matches!(name, "feedback" | "bit") {
                continue;
            }
            let bit = mode == Counterexamples::Bit;
            if bit && (!self.bit || (!multiple && name != "bit")) {
                continue;
            }
            let feedback = mode == Counterexamples::Feedback || bit;
            if feedback != core.is_none() || (multiple && !values.is_empty()) {
                continue;
            }
            let mut stats = Stats::default();
            let mut calls = 0;
            let mut bits = 0;
            let mut orders = 0;
            let guided = mode == Counterexamples::Guided;
            let mut query = |r: &[u64]| {
                calls += 1;
                teacher(r)
            };
            let ask = |r: &[u64]| Ok(query(r).0);
            let ranking = Ranking::Adaptive(costs);
            let fit = if bit {
                learn_with_bit(
                    rows,
                    &[w, w],
                    &labels,
                    w,
                    |r, request| {
                        let (y, trace) = query(r);
                        let flag = request.then(|| {
                            bits += 1;
                            match name {
                                "constant" => false,
                                "any_equal" => trace.contains(&Ordering::Equal),
                                "first_less" => trace.first() == Some(&Ordering::Less),
                                "bit" => comparison_bit(&trace),
                                _ => unreachable!(),
                            }
                        });
                        Ok((y, flag))
                    },
                    ranking,
                    WORK_LIMIT,
                    &[],
                    limit,
                    &mut stats,
                )
            } else if feedback {
                learn_with_feedback(
                    rows,
                    &[w, w],
                    &labels,
                    w,
                    |r| {
                        let (y, trace) = query(r);
                        orders += trace.len();
                        Ok((y, trace))
                    },
                    ranking,
                    WORK_LIMIT,
                    &[],
                    limit,
                    &mut stats,
                )
            } else if mode == opaque {
                learn_opaque(
                    rows,
                    &[w, w],
                    &labels,
                    w,
                    ask,
                    ranking,
                    WORK_LIMIT,
                    &[],
                    values,
                    limit,
                    &mut stats,
                )
            } else {
                learn_checked_with_core(
                    rows,
                    &[w, w],
                    &labels,
                    w,
                    ask,
                    ranking,
                    WORK_LIMIT,
                    mode,
                    &[],
                    if guided { core } else { None },
                    &mut stats,
                )
            };
            let c = stats.coverage;
            assert_eq!(bits, c.feedback_bits);
            if bit {
                assert_eq!(bits, c.feedback_queries);
                assert_eq!(orders, 0);
            }
            assert_eq!(calls, stats.queries);
            assert!(calls <= limit && stats.work <= WORK_LIMIT && !c.exhaustive);
            assert!(c.guided_queries <= c.queries && c.queries <= calls);
            assert!(c.guided_found <= c.found);
            assert!(c.opaque_queries + c.value_queries + c.feedback_queries <= c.queries);
            assert!(c.feedback_found <= c.feedback_queries && c.feedback_found <= c.found);
            if !feedback {
                assert_eq!((c.feedback_queries, c.feedback_found), (0, 0));
            }
            assert_eq!(c.probe_values, values.len());
            assert!(c.value_found <= c.value_queries && c.value_found <= c.found);
            if !guided {
                assert_eq!(
                    (c.guidance_values, c.guided_queries, c.guided_found),
                    (0, 0, 0)
                );
            }
            let (status, misses) = match fit {
                Ok(model) => {
                    let wrong = panel
                        .iter()
                        .filter(|r| model.predict(*r) != Some(reference(r[0], r[1])))
                        .count();
                    (
                        if wrong == 0 { "exact" } else { "mismatch" },
                        wrong.to_string(),
                    )
                }
                Err(e) if e.contains("budget") => ("exhausted", String::new()),
                Err(e) => panic!("{case}: {e}"),
            };
            print!(
                "{case},{w},{seed},{},{status},{},{misses},{calls},{},{},{},{},{},{},{},{},{},{},{},{},{},{limit},{},{},{},{},{}",
                name,
                panel.len(),
                c.found,
                c.refits,
                stats.work,
                c.corrections,
                c.checked,
                c.grid_side,
                c.guidance_values,
                c.guided_queries,
                c.guided_found,
                c.opaque_queries,
                c.opaque_found,
                c.range_guards,
                c.shift_guards,
                c.probe_values,
                c.value_queries,
                c.value_found,
                c.feedback_queries,
                c.feedback_found,
            );
            if self.bit {
                print!(",{bits},{orders}");
            }
            println!();
            if multiple {
                assert_eq!((c.probe_values, c.value_queries, c.value_found), (0, 0, 0));
                continue;
            }
            if feedback {
                assert_eq!((c.probe_values, c.value_queries, c.value_found), (0, 0, 0));
                assert_eq!(status, "exact", "{name} {case} {w} {seed}");
                if case == "wide_pair" {
                    assert_eq!((c.feedback_found, c.found, c.corrections), (1, 1, 1));
                }
                continue;
            }
            if mode == Counterexamples::Opaque {
                assert!(c.opaque_found <= c.found);
                if name == "values2x" || (name == "opaque2x" && case != "wide_pair") {
                    assert_eq!(status, "exact", "{name} {case} {w} {seed}");
                }
                if case == "wide_pair" {
                    if matches!(name, "values" | "values2x") {
                        assert_eq!(status, "exact");
                        assert_eq!((c.value_found, c.corrections), (1, 1));
                    } else {
                        assert_eq!(status, "mismatch");
                        assert_eq!((c.found, c.corrections), (0, 0));
                    }
                }
                if matches!(
                    case,
                    "shift" | "power_pair" | "max_pair" | "threshold" | "band"
                ) {
                    assert_eq!(status, "exact", "{case} {w} {seed}");
                    assert!(c.found > 0);
                    assert_eq!(
                        c.range_guards,
                        usize::from(matches!(case, "threshold" | "band"))
                    );
                    assert_eq!(c.shift_guards, usize::from(case == "shift"));
                }
                continue;
            }
            assert_eq!(
                (
                    c.opaque_queries,
                    c.opaque_found,
                    c.range_guards,
                    c.shift_guards
                ),
                (0, 0, 0, 0)
            );
            if !matches!(
                case,
                "equal" | "one" | "max" | "interior" | "small_pair" | "wide_pair" | "quarter"
            ) {
                continue;
            }
            let expected = match mode {
                Counterexamples::Off => "mismatch",
                Counterexamples::Boundary if !matches!(case, "equal" | "one" | "max") => "mismatch",
                Counterexamples::Auto if case == "wide_pair" => "mismatch",
                _ => "exact",
            };
            assert_eq!(status, expected, "{case} {w} {seed} {mode:?}");
            if mode == Counterexamples::Auto && case == "quarter" {
                assert_eq!(c.refits, 1);
                assert_eq!(c.grid_side, 0);
            }
            if mode == Counterexamples::Auto && matches!(case, "interior" | "small_pair") {
                assert_eq!(c.corrections, 1);
                assert!(c.grid_side.pow(2) <= c.checked);
            }
            if guided && case == "wide_pair" {
                assert!(c.guidance_values > 0 && c.guided_queries > 0);
                assert_eq!(c.guided_found, 1);
                assert_eq!(c.corrections, 1);
            }
        }
    }
}

// Preserve the bin draws even for the independent two-guard stream.
// Alternate which field is tested first without changing the draw order.
fn binned_points(
    state: &mut u64,
    w: u32,
    y_first: bool,
    per_bin: usize,
    independent: bool,
) -> Vec<[u64; 2]> {
    let max = u64::MAX >> (64 - w);
    let span = 1u64 << (w - 7);
    let mut bin = || 1 + draw(state, u64::MAX) % 126;
    let a = bin();
    let mut b = bin();
    while a == b {
        b = bin();
    }
    let mut used = Vec::<u64>::new();
    [a, b]
        .into_iter()
        .flat_map(|n| std::iter::repeat_n(n, per_bin))
        .map(|n| {
            let first = if independent {
                draw(state, max)
            } else {
                n * span + draw(state, span - 1)
            };
            let mut row = [first, draw(state, max)];
            for x in row {
                assert!(x > 3 && x < max - 3 && used.iter().all(|&v| v.abs_diff(x) > 2));
                used.push(x);
            }
            if y_first {
                row.reverse();
            }
            row
        })
        .collect()
}

// Draw independent coordinate lists for the new teachers. Separate the
// coordinates so no target is a neighbor of another or its reversal.
fn multiple_cases(trial: &Trial<'_>, panel: &[[u64; 2]], streams: &mut [u64; 4], fixtures: Suite) {
    let w = trial.w;
    let max = u64::MAX >> (64 - w);
    let per_bin = match fixtures {
        Suite::Paired | Suite::Stress | Suite::ClosePairs | Suite::TightStress | Suite::Tight => {
            Some(2)
        }
        Suite::Two | Suite::RandomTwo => Some(1),
        _ => None,
    };
    for (case, state) in ["multi_wide", "shared", "mixed", "multi_tail"]
        .into_iter()
        .zip(streams)
    {
        if per_bin.is_some() && case != "multi_wide" {
            continue;
        }
        let y_first = per_bin.is_some() && trial.seed % 2 == 1;
        let mut used = Vec::<u64>::new();
        let mut coordinate = || {
            let value = (0..1024)
                .map(|_| {
                    if case == "multi_tail" {
                        max - (2 + draw(state, u64::MAX) % 63)
                    } else {
                        draw(state, max)
                    }
                })
                .find(|&v| {
                    (case == "multi_tail" || (v > 3 && v < max - 3))
                        && used.iter().all(|&other| v.abs_diff(other) > 2)
                })
                .expect("could not separate exception coordinates");
            used.push(value);
            value
        };
        let points: Vec<_> = match (case, per_bin) {
            (_, Some(n)) => binned_points(state, w, y_first, n, fixtures == Suite::RandomTwo),
            ("shared", _) => {
                let x = coordinate();
                (0..3).map(|_| [x, coordinate()]).collect()
            }
            // This pair occurs in the boundary pass and has all eight neighbors.
            ("mixed", _) => vec![
                [1, max - 1],
                [coordinate(), coordinate()],
                [coordinate(), coordinate()],
            ],
            _ => (0..if case == "multi_wide" { 4 } else { 3 })
                .map(|_| [coordinate(), coordinate()])
                .collect(),
        };
        // Select by panel ID only after advancing the fixture streams.
        if trial.suite == Suite::Three
            && !matches!(
                (case, w, trial.seed),
                ("multi_wide", 32, 13033 | 16059) | ("shared", 32, 14052)
            )
        {
            continue;
        }
        if trial.suite == Suite::Tight && !matches!((w, trial.seed), (32, 10028 | 10031)) {
            continue;
        }
        if trial.suite == Suite::ClosePairs && !matches!((w, trial.seed), (64, 6005 | 6025)) {
            continue;
        }
        if trial.suite == Suite::ParityCase && (case, w, trial.seed) != ("multi_wide", 32, 2049) {
            continue;
        }
        if trial.suite == Suite::Cancellations
            && !matches!(
                (case, w, trial.seed),
                ("multi_wide", 32, 5009 | 5017 | 5021 | 5027)
                    | (
                        "multi_wide",
                        64,
                        3072 | 5003 | 5007 | 5010 | 5021 | 5022 | 5024 | 5026 | 5027 | 5028
                    )
            )
        {
            continue;
        }
        assert!(trial.rows.iter().all(|r| !points.contains(&[r[0], r[1]])));

        let mut targeted = panel.to_vec();
        let mut body = String::from("x ^ y");
        for (i, &[x, y]) in points.iter().enumerate().rev() {
            for a in x - 1..=x + 1 {
                for b in y - 1..=y + 1 {
                    targeted.push([a, b]);
                }
            }
            targeted.push([y, x]);
            for &[a, b] in &points {
                if a != x {
                    targeted.push([a, y]);
                } else if b != y {
                    // Shared x makes every (x, b) positive. Cross two
                    // different y values instead to get a negative row.
                    targeted.push([b, y]);
                }
            }
            let guard = if case == "shared" {
                format!("y == {y}u{w}")
            } else if y_first {
                format!("y == {y}u{w} && x == {x}u{w}")
            } else {
                format!("x == {x}u{w} && y == {y}u{w}")
            };
            let mask = 1u64 << i;
            body = format!("if {guard} {{ (x ^ y) ^ {mask}u{w} }} else {{ {body} }}");
        }
        if case == "shared" {
            body = format!("if x == {}u{w} {{ {body} }} else {{ x ^ y }}", points[0][0]);
        }
        trial.run(case, &targeted, &body, |x, y| {
            let mask = points
                .iter()
                .position(|p| *p == [x, y])
                .map_or(0, |i| 1u64 << i);
            x ^ y ^ mask
        });
    }
}

// Separate streams for the five new teachers and the additional test rows.
// None advances the original training, panel or exception generators.
struct Stress {
    shifts: u64,
    powers: u64,
    offsets: u64,
    thresholds: u64,
    bands: u64,
    checks: u64,
}

impl Stress {
    fn run(&mut self, trial: &Trial<'_>, panel: &[[u64; 2]]) {
        let w = trial.w;
        let max = u64::MAX >> (64 - w);
        let shifts: Vec<_> = (9..=w - 4).filter(|k| !k.is_power_of_two()).collect();
        let shift = shifts[(draw(&mut self.shifts, u64::MAX) % shifts.len() as u64) as usize];
        let mut shifted = panel.to_vec();
        for _ in 0..512 {
            let first = 1u64 << shift;
            let x = first + draw(&mut self.checks, u64::MAX) % (max - first + 1);
            let y = x >> shift;
            shifted.extend([[x, y], [x, y - 1], [x, y + 1]]);
        }
        trial.run(
            "shift",
            &shifted,
            &format!("if y == (x >> {shift}u32) {{ y }} else {{ 0u{w} }}"),
            |x, y| if y == x >> shift { y } else { 0 },
        );

        let powers = [(); 2].map(|_| {
            let bit = 9 + draw(&mut self.powers, u64::MAX) % u64::from(w - 11);
            (1u64 << bit) - 1 + draw(&mut self.powers, u64::MAX) % 3
        });
        let near_max = [(); 2].map(|_| max - (2 + draw(&mut self.offsets, u64::MAX) % 63));
        for (case, [a, b]) in [("power_pair", powers), ("max_pair", near_max)] {
            let mut targeted = panel.to_vec();
            for x in a - 1..=a + 1 {
                for y in b - 1..=b + 1 {
                    targeted.push([x, y]);
                }
            }
            let body =
                format!("if x == {a}u{w} && y == {b}u{w} {{ (x ^ y) ^ 1u{w} }} else {{ x ^ y }}");
            trial.run(case, &targeted, &body, |x, y| {
                x ^ y ^ u64::from(x == a && y == b)
            });
        }

        // Condition on the event being absent from training. Never filter
        // proposals by the probes, learned predictions or panel results.
        let threshold = (0..1024)
            .map(|_| max - (2 + draw(&mut self.thresholds, u64::MAX) % 999_999))
            .find(|&lo| trial.rows.iter().all(|r| r[0] < lo))
            .expect("unable to hide a threshold from training");
        let width = 1u64 << (w - 10);
        let start = (0..1024)
            .map(|_| 1 + draw(&mut self.bands, u64::MAX) % (max - width))
            .find(|&lo| trial.rows.iter().all(|r| !(lo..lo + width).contains(&r[0])))
            .expect("unable to hide a band from training");
        for (case, lo, hi) in [
            ("threshold", threshold, max),
            ("band", start, start + width - 1),
        ] {
            let mut targeted = panel.to_vec();
            for _ in 0..256 {
                let x = lo + draw(&mut self.checks, u64::MAX) % (hi - lo + 1);
                let y = draw(&mut self.checks, max);
                targeted.extend([[x, y], [lo, y], [lo - 1, y], [hi, y]]);
                if hi < max {
                    targeted.push([hi + 1, y]);
                }
            }
            let mut guard = format!("x >= {lo}u{w}");
            if hi < max {
                guard.push_str(&format!(" && x <= {hi}u{w}"));
            }
            trial.run(
                case,
                &targeted,
                &format!("if {guard} {{ 1u{w} }} else {{ 0u{w} }}"),
                |x, _| u64::from((lo..=hi).contains(&x)),
            );
        }
    }
}

fn main() {
    let mut args = std::env::args_os().skip(1);
    let (suite, bit) = match (args.next(), args.next(), args.next()) {
        (None, None, None) => (Suite::Wide, false),
        (Some(flag), None, None) if flag == "--multiple" => (Suite::Multiple, false),
        (Some(flag), None, None) if flag == "--audit-labels" => (Suite::AuditLabels, false),
        (Some(flag), None, None) if flag == "--bit" => (Suite::Wide, true),
        (Some(a), Some(b), None) if a == "--multiple" && b == "--bit" => (Suite::Multiple, true),
        (Some(flag), None, None) if flag == "--fresh" => (Suite::Fresh, true),
        (Some(flag), None, None) if flag == "--parity-case" => (Suite::ParityCase, true),
        (Some(flag), None, None) if flag == "--paired" => (Suite::Paired, true),
        (Some(flag), None, None) if flag == "--held" => (Suite::Held, true),
        (Some(flag), None, None) if flag == "--cancellations" => (Suite::Cancellations, true),
        (Some(flag), None, None) if flag == "--stress" => (Suite::Stress, true),
        (Some(flag), None, None) if flag == "--stress-held" => (Suite::StressHeld, true),
        (Some(flag), None, None) if flag == "--close-pairs" => (Suite::ClosePairs, true),
        (Some(flag), None, None) if flag == "--two" => (Suite::Two, true),
        (Some(flag), None, None) if flag == "--tight" => (Suite::Tight, true),
        (Some(flag), None, None) if flag == "--tight-stress" => (Suite::TightStress, true),
        (Some(flag), None, None) if flag == "--tight-held" => (Suite::TightHeld, true),
        (Some(flag), None, None) if flag == "--random-two" => (Suite::RandomTwo, true),
        (Some(flag), None, None) if flag == "--extra" => (Suite::Extra, true),
        (Some(flag), None, None) if flag == "--blind" => (Suite::Blind, true),
        (Some(flag), None, None) if flag == "--three" => (Suite::Three, true),
        _ => panic!("usage: counterexamples [--multiple] [--bit] | --audit-labels | --fresh | --parity-case | --paired | --held | --cancellations | --stress | --stress-held | --close-pairs | --two | --tight | --tight-stress | --tight-held | --random-two | --extra | --blind | --three"),
    };
    if suite == Suite::AuditLabels {
        println!("{}", labels::HEADER);
    } else {
        let extra = if bit { ",feedback_bits,orderings" } else { "" };
        println!("case,width,seed,mode,status,checks,mismatches,queries,found,refits,work,corrections,checked,grid_side,guidance_values,guided_queries,guided_found,opaque_queries,opaque_found,range_guards,shift_guards,query_limit,probe_values,value_queries,value_found,feedback_queries,feedback_found{extra}");
    }
    match suite {
        Suite::Cancellations => {
            run_suite(suite, bit, Suite::Paired);
            run_suite(suite, bit, Suite::Held);
        }
        Suite::Extra | Suite::Blind | Suite::Three => replay(suite),
        _ => run_suite(suite, bit, suite),
    }
}

// Each archived run started new coordinate streams for each layout,
// then continued the same streams across both widths.
fn replay(suite: Suite) {
    for (batch, layout, streams, seeds) in [
        (
            Suite::Extra,
            Suite::RandomTwo,
            [0xab57_b214_2de9_0897, 0, 0, 0],
            12001..=12128,
        ),
        (
            Suite::Extra,
            Suite::TightStress,
            [0x5b18_365b_4790_a5a8, 0, 0, 0],
            13001..=13064,
        ),
        (
            Suite::Extra,
            Suite::TightHeld,
            [
                0x728a_c120_04bf_d3ef,
                0xb812_43f0_fd21_8f0d,
                0x3a9f_efa9_4bc8_7431,
                0x07d9_a34f_eeba_f061,
            ],
            14001..=14128,
        ),
        (
            Suite::Blind,
            Suite::RandomTwo,
            [0x609f_d3ba_ef6c_78a2, 0, 0, 0],
            15001..=15128,
        ),
        (
            Suite::Blind,
            Suite::TightStress,
            [0x4291_4eab_d300_7131, 0, 0, 0],
            16001..=16064,
        ),
        (
            Suite::Blind,
            Suite::TightHeld,
            [
                0xdf27_8177_8681_5e39,
                0xb432_9846_2ba4_54ad,
                0xea00_50ac_41d4_3acc,
                0xccf7_bafb_45a0_80c7,
            ],
            17001..=17128,
        ),
    ] {
        if suite == batch || suite == Suite::Three {
            run_stream(suite, true, layout, streams, &seeds.collect::<Vec<_>>());
        }
    }
}

fn run_suite(suite: Suite, bit: bool, fixtures: Suite) {
    let (streams, seeds) = match fixtures {
        Suite::Paired => ([0x6a09_e667_f3bc_c909, 0, 0, 0], (5001..=5032).collect()),
        Suite::Stress | Suite::ClosePairs => {
            ([0xe613_728b_496c_ac77, 0, 0, 0], (6001..=6064).collect())
        }
        Suite::Two => ([0xb12e_c35d_f019_b744, 0, 0, 0], (8001..=8032).collect()),
        Suite::RandomTwo => ([0x745c_00fc_5d72_d259, 0, 0, 0], (9001..=9128).collect()),
        Suite::TightStress | Suite::Tight => {
            ([0xbc82_f7c9_3521_316a, 0, 0, 0], (10001..=10064).collect())
        }
        Suite::TightHeld => (
            [
                0x8210_afd4_b69f_7280,
                0xe020_78c8_5734_515a,
                0x1359_a817_691b_8523,
                0x104c_0bcc_199a_2084,
            ],
            (11001..=11128).collect(),
        ),
        Suite::StressHeld => (
            [
                0x117b_6aa1_8717_e8b2,
                0x8953_130e_d19f_f017,
                0xc9b7_42f0_eebe_9ff8,
                0x28e0_dc98_41c8_23da,
            ],
            (7001..=7128).collect(),
        ),
        Suite::Held => (
            [
                0x3c6e_f372_fe94_f82b,
                0xa54f_f53a_5f1d_36f1,
                0x510e_527f_ade6_82d1,
                0x9b05_688c_2b3e_6c1f,
            ],
            (3001..=3128).collect(),
        ),
        Suite::Fresh | Suite::ParityCase => (
            [
                0xd131_0ba6_98df_b5ac,
                0x2ffd_0a4f_c633_dcb0,
                0x4b7a_70e9_b5b3_2944,
                0xbe54_6cf3_4e90_c6cc,
            ],
            (2001..=2064).collect::<Vec<_>>(),
        ),
        _ => (
            [
                0x0d95_748f_728e_b658,
                0x718b_cd58_8215_4aee,
                0x2ffd_72db_d01a_dfb7,
                0xb8e1_afed_6a26_7e96,
            ],
            vec![73, 937, 5197, 8279],
        ),
    };
    run_stream(suite, bit, fixtures, streams, &seeds);
}

fn run_stream(suite: Suite, bit: bool, fixtures: Suite, mut streams: [u64; 4], seeds: &[u64]) {
    let costs = Costs::builtin();
    // A separate stream selects exceptions independently of training and panel generation.
    let mut exceptions = 0x9e37_79b9_7f4a_7c15;
    let mut stress = Stress {
        shifts: 0x4528_21e6_38d0_1377,
        powers: 0xbe54_66cf_34e9_0c6c,
        offsets: 0xc0ac_29b7_c97c_50dd,
        thresholds: 0x3f84_d5b5_b547_0917,
        bands: 0x9216_d5d9_8979_fb1b,
        checks: 0xd131_0ba6_98df_b5ac,
    };
    for w in [32, 64] {
        let max = u64::MAX >> (64 - w);
        let mut state = 0x1234_5678_9abc_def0;
        let mut panel = vec![[137, 91], [0, 0], [max, max]];
        let mut quarters = vec![];
        for _ in 0..1024 {
            let x = draw(&mut state, max);
            let y = draw(&mut state, max);
            panel.extend([
                [x, y],
                [x, x],
                [x, 1],
                [max, y],
                [x, x.wrapping_add(1) & max],
            ]);
            quarters.extend([[x, x >> 2], [x, (x >> 2) + 1]]);
        }
        quarters.extend_from_slice(&panel);
        // Preserve the original streams and case order. The same roster
        // is shared by all forty-eight cases at a given width.
        let pairs = [(); 4].map(|_| {
            let small = [(); 2].map(|_| 1 + draw(&mut exceptions, u64::MAX) % 255);
            let wide = [(); 2].map(|_| draw(&mut exceptions, max));
            (small, wide)
        });
        let roster = Roster::new(w, &pairs);
        for (&seed, (small, wide)) in seeds.iter().zip(pairs.into_iter().cycle()) {
            let mut state = seed;
            let rows: Vec<_> = (0..64)
                .map(|_| vec![draw(&mut state, max), draw(&mut state, max)])
                .collect();
            let trial = Trial {
                suite,
                bit,
                roster: &roster,
                costs: &costs,
                rows: &rows,
                w,
                seed,
            };
            if suite != Suite::Wide {
                multiple_cases(&trial, &panel, &mut streams, fixtures);
                continue;
            }
            trial.run(
                "equal",
                &panel,
                &format!("if x == y {{ 0u{w} }} else {{ x }}"),
                |x, y| if x == y { 0 } else { x },
            );
            trial.run(
                "one",
                &panel,
                &format!("if y == 1u{w} {{ 1u{w} }} else {{ 0u{w} }}"),
                |_, y| u64::from(y == 1),
            );
            trial.run(
                "max",
                &panel,
                &format!("if x == {max}u{w} {{ 0u{w} }} else {{ x }}"),
                |x, _| if x == max { 0 } else { x },
            );
            trial.run(
                "interior",
                &panel,
                &format!("if x == 137u{w} && y == 91u{w} {{ x +% y }} else {{ x ^ y }}"),
                |x, y| if x == 137 && y == 91 { 228 } else { x ^ y },
            );
            for (case, point) in [("small_pair", small), ("wide_pair", wide)] {
                let mut targeted = panel.clone();
                targeted.push(point);
                let [a, b] = point;
                let body = format!(
                    "if x == {a}u{w} && y == {b}u{w} {{ (x ^ y) ^ 1u{w} }} else {{ x ^ y }}"
                );
                trial.run(case, &targeted, &body, |x, y| {
                    x ^ y ^ u64::from([x, y] == point)
                });
            }
            // Matches at y=0 give no hint about the nonzero part of the relation.
            trial.run(
                "quarter",
                &quarters,
                &format!("if y == (x >> 2u32) {{ y }} else {{ 0u{w} }}"),
                |x, y| if y == x >> 2 { y } else { 0 },
            );
            stress.run(&trial, &panel);
        }
    }
}
