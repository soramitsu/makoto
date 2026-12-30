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
//! `--follow` and `--holdout` replay two more sets of 1,408 teachers.
//! `--new-three` runs all controls on their three misses in build 0a28d13c.
//! `--extended` and `--unseen` each draw another 1,408 teachers from separate streams.
//! `--holdout-three` runs all controls on the three `--unseen` misses in build 02decfe1.
//! `--validation` compares parity and full orderings on two sets of 1,408 teachers.
//! `--reserve` repeats that comparison on 1,408 independent teachers.
//! `--shared-case` runs all controls on the shared guard missed in `--reserve`
//! by build 42800e84. `--guard-holdout` and `--guard-test` each compare
//! parity and full orderings on 1,408 further teachers from independent streams.
//! `--guard-three` runs all controls on the three misses from these two sets
//! in build e834f261. `--trio-holdout` compares parity and full orderings on
//! 1,408 new teachers from six independent streams.
//! `--trio-six` runs all controls on the six `--trio-holdout` misses in
//! build 574f1db6. `--six-holdout` compares parity and full orderings on
//! 1,408 further teachers from six new streams.
//! `--six-three` runs all controls on the three `--six-holdout` misses
//! in build db2ac048. `--next-holdout` compares parity and full orderings
//! on 1,408 more teachers from six independent streams.
//! `--next-validation` runs another 1,408 after the inner sweep adjustment.
//! `--next-seven` runs all controls on the seven misses from these two
//! sets in build f899bc6d. `--seven-holdout` and `--seven-validation`
//! each compare parity and full orderings on 1,408 more teachers.
//! `--seven-eight` runs all controls on the eight misses from these two
//! sets in build 76e4b7ee. `--eight-holdout` and `--eight-validation`
//! each compare parity and full orderings on 1,408 independent teachers.
//! `--eight-one` runs all controls on the shared guard missed in
//! `--eight-holdout` by build b66fd234. `--nine-holdout` and `--nine-validation`
//! each compare parity and full orderings on 1,408 more teachers.
//! `--nine-six` runs all controls on the six misses from those two sets
//! in build aa546156. `--ten-holdout` and `--ten-validation` each compare
//! parity and full orderings on another 1,408 teachers.
//! `--ten-eight` runs all controls on the eight misses from those sets
//! in build b69e8a33. `--eleven-holdout` and `--eleven-validation` each
//! compare parity and full orderings on 1,408 more teachers.
//! `--eleven-five` runs all controls on the five misses from
//! `--eleven-holdout` in build b84408d7. `--twelve-holdout` and
//! `--twelve-validation` each compare the two searches on 1,408 more teachers.
//! `--twelve-five` runs all controls on the five misses from
//! `--twelve-holdout` in build b84408d7. `--thirteen-holdout` and
//! `--thirteen-validation` each compare the two searches on 1,408 more teachers.
//! `--thirteen-three` runs all controls on the three misses from those sets
//! in build e7979053. `--fourteen-holdout` and `--fourteen-validation` each
//! compare parity and full orderings on 1,408 more teachers.
//! `--fourteen-five` runs all controls on the five misses from those sets
//! in build dab38c77. `--fifteen-holdout` and `--fifteen-validation` each
//! compare parity and full orderings on 1,408 more teachers.
//! `--fifteen-two` runs all controls on the two misses from those sets
//! in build e2031a00. `--sixteen-holdout` and `--sixteen-validation` each
//! compare parity and full orderings on 1,408 more teachers.
//! `--sixteen-five` runs all controls on the five misses from those sets
//! in build 583ac54c. `--seventeen-holdout` and `--seventeen-validation` each
//! compare parity and full orderings on 1,408 more teachers.
//! `--seventeen-five` runs all controls on the five misses from those sets
//! in build ecfebf23. `--eighteen-holdout` and `--eighteen-validation` each
//! compare parity and full orderings on 1,408 more teachers.
//! `--eighteen-eleven` runs all controls on the eleven misses from those sets
//! in build 8081edca. `--nineteen-holdout` and `--nineteen-validation` each
//! compare parity and full orderings on 1,408 more teachers.
//! `--nineteen-three` runs all controls on the three misses from
//! `--nineteen-holdout` in build 14fb2769. `--twenty-holdout` and
//! `--twenty-validation` each compare parity and full orderings on 1,408 more teachers.
//! `--twenty-three` runs all controls on the three misses from those
//! two suites in build 40f83d47. `--twenty-one-holdout` and
//! `--twenty-one-validation` each compare parity and full orderings on 1,408 new teachers.
//! `--twenty-one-six` runs all controls on the six misses from those
//! two suites in build a4e4f17a. `--twenty-two-holdout` and
//! `--twenty-two-validation` each compare parity and full orderings on 1,408 new teachers.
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
    Follow,
    Holdout,
    NewThree,
    Extended,
    Unseen,
    HoldoutThree,
    Validation,
    Reserve,
    SharedCase,
    GuardHoldout,
    GuardTest,
    GuardThree,
    TrioHoldout,
    TrioSix,
    SixHoldout,
    SixThree,
    NextHoldout,
    NextValidation,
    NextSeven,
    SevenHoldout,
    SevenValidation,
    SevenEight,
    EightHoldout,
    EightValidation,
    EightOne,
    NineHoldout,
    NineValidation,
    NineSix,
    TenHoldout,
    TenValidation,
    TenEight,
    ElevenHoldout,
    ElevenValidation,
    ElevenFive,
    TwelveHoldout,
    TwelveValidation,
    TwelveFive,
    ThirteenHoldout,
    ThirteenValidation,
    ThirteenThree,
    FourteenHoldout,
    FourteenValidation,
    FourteenFive,
    FifteenHoldout,
    FifteenValidation,
    FifteenTwo,
    SixteenHoldout,
    SixteenValidation,
    SixteenFive,
    SeventeenHoldout,
    SeventeenValidation,
    SeventeenFive,
    EighteenHoldout,
    EighteenValidation,
    EighteenEleven,
    NineteenHoldout,
    NineteenValidation,
    NineteenThree,
    TwentyHoldout,
    TwentyValidation,
    TwentyThree,
    TwentyOneHoldout,
    TwentyOneValidation,
    TwentyOneSix,
    TwentyTwoHoldout,
    TwentyTwoValidation,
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
                | Self::Follow
                | Self::Holdout
                | Self::Extended
                | Self::Unseen
                | Self::Validation
                | Self::Reserve
                | Self::GuardHoldout
                | Self::GuardTest
                | Self::TrioHoldout
                | Self::SixHoldout
                | Self::NextHoldout
                | Self::NextValidation
                | Self::SevenHoldout
                | Self::SevenValidation
                | Self::EightHoldout
                | Self::EightValidation
                | Self::NineHoldout
                | Self::NineValidation
                | Self::TenHoldout
                | Self::TenValidation
                | Self::ElevenHoldout
                | Self::ElevenValidation
                | Self::TwelveHoldout
                | Self::TwelveValidation
                | Self::ThirteenHoldout
                | Self::ThirteenValidation
                | Self::FourteenHoldout
                | Self::FourteenValidation
                | Self::FifteenHoldout
                | Self::FifteenValidation
                | Self::SixteenHoldout
                | Self::SixteenValidation
                | Self::SeventeenHoldout
                | Self::SeventeenValidation
                | Self::EighteenHoldout
                | Self::EighteenValidation
                | Self::NineteenHoldout
                | Self::NineteenValidation
                | Self::TwentyHoldout
                | Self::TwentyValidation
                | Self::TwentyOneHoldout
                | Self::TwentyOneValidation
                | Self::TwentyTwoHoldout
                | Self::TwentyTwoValidation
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
        if trial.suite == Suite::TwentyOneSix
            && !matches!(
                (case, w, trial.seed),
                (
                    "multi_wide",
                    64,
                    142026 | 143008 | 143068 | 143114 | 145016 | 146003
                )
            )
        {
            continue;
        }
        if trial.suite == Suite::TwentyThree
            && !matches!(
                (case, w, trial.seed),
                ("multi_wide", 32, 136041 | 137001) | ("shared", 64, 140042)
            )
        {
            continue;
        }
        if trial.suite == Suite::NineteenThree
            && !matches!(
                (case, w, trial.seed),
                ("multi_wide", 64, 130023 | 131079) | ("multi_wide", 32, 131024)
            )
        {
            continue;
        }
        if trial.suite == Suite::EighteenEleven
            && !matches!(
                (case, w, trial.seed),
                ("multi_wide", 64, 123018 | 125044 | 125080)
                    | ("multi_wide", 32, 124042 | 124062 | 125051 | 125118)
                    | ("shared", 32, 125021 | 128032)
                    | ("shared", 64, 128047 | 128076)
            )
        {
            continue;
        }
        if trial.suite == Suite::SeventeenFive
            && !matches!(
                (case, w, trial.seed),
                ("multi_wide", 32, 118063 | 122063)
                    | ("multi_wide", 64, 118029 | 121022)
                    | ("shared", 32, 119076)
            )
        {
            continue;
        }
        if trial.suite == Suite::SixteenFive
            && !matches!(
                (case, w, trial.seed),
                ("multi_wide", 64, 112001 | 113015)
                    | ("shared", 32, 113125)
                    | ("multi_wide", 32, 116075)
                    | ("shared", 64, 116115)
            )
        {
            continue;
        }
        if trial.suite == Suite::FifteenTwo
            && !matches!(
                (case, w, trial.seed),
                ("multi_wide", 32, 106017) | ("multi_wide", 64, 110061)
            )
        {
            continue;
        }
        if trial.suite == Suite::FourteenFive
            && !matches!(
                (case, w, trial.seed),
                ("shared", 32, 101025)
                    | ("multi_wide", 32, 101058 | 103030 | 104064)
                    | ("multi_wide", 64, 102028)
            )
        {
            continue;
        }
        if trial.suite == Suite::ThirteenThree
            && !matches!(
                (case, w, trial.seed),
                ("shared", 32, 95083) | ("multi_wide", 64, 95067 | 98127)
            )
        {
            continue;
        }
        if trial.suite == Suite::TwelveFive
            && !matches!(
                (case, w, trial.seed),
                ("shared", 32, 89062 | 89128)
                    | ("shared", 64, 89006 | 89033)
                    | ("multi_wide", 64, 89126)
            )
        {
            continue;
        }
        if trial.suite == Suite::ElevenFive
            && !matches!(
                (case, w, trial.seed),
                ("multi_wide", 32, 83019 | 83104)
                    | ("multi_wide", 64, 83077)
                    | ("shared", 32, 83121)
                    | ("shared", 64, 83021)
            )
        {
            continue;
        }
        if trial.suite == Suite::TenEight
            && !matches!(
                (case, w, trial.seed),
                ("multi_wide", 64, 76052)
                    | ("multi_wide", 32, 77116)
                    | ("shared", 64, 77015 | 80034 | 80058 | 80087)
                    | ("shared", 32, 80033 | 80035)
            )
        {
            continue;
        }
        if trial.suite == Suite::NineSix
            && !matches!(
                (case, w, trial.seed),
                ("multi_wide", 64, 70044 | 70049 | 70060 | 70063)
                    | ("multi_wide", 32, 71023 | 74033)
            )
        {
            continue;
        }
        if trial.suite == Suite::EightOne && (case, w, trial.seed) != ("shared", 32, 65042) {
            continue;
        }
        if trial.suite == Suite::SevenEight
            && !matches!(
                (case, w, trial.seed),
                ("multi_wide", 32, 58026)
                    | ("multi_wide", 64, 58017 | 58037 | 58042 | 61014 | 62064)
                    | ("shared", 32, 59008 | 59114)
            )
        {
            continue;
        }
        if trial.suite == Suite::NextSeven
            && !matches!(
                (case, w, trial.seed),
                ("multi_wide", 32, 52010 | 53100 | 55063 | 56057 | 56060)
                    | ("multi_wide", 64, 52055 | 55044)
            )
        {
            continue;
        }
        if trial.suite == Suite::SixThree
            && !matches!(
                (case, w, trial.seed),
                ("multi_wide", 32, 48075 | 49028) | ("shared", 64, 50018)
            )
        {
            continue;
        }
        if trial.suite == Suite::TrioSix
            && !matches!(
                (case, w, trial.seed),
                ("multi_wide", 32, 46022)
                    | ("multi_wide", 64, 46009 | 46014 | 46029 | 46050 | 47108)
            )
        {
            continue;
        }
        if trial.suite == Suite::GuardThree
            && !matches!(
                (case, w, trial.seed),
                ("multi_wide", 32, 40055) | ("mixed", 32, 41008) | ("shared", 32, 44085)
            )
        {
            continue;
        }
        if trial.suite == Suite::SharedCase && (case, w, trial.seed) != ("shared", 64, 38125) {
            continue;
        }
        if trial.suite == Suite::HoldoutThree
            && !matches!(
                (case, w, trial.seed),
                ("multi_wide", 64, 28011 | 28049) | ("multi_wide", 32, 29086)
            )
        {
            continue;
        }
        if trial.suite == Suite::NewThree
            && !matches!(
                (case, w, trial.seed),
                ("multi_wide", 32, 19022 | 22012) | ("shared", 32, 20057)
            )
        {
            continue;
        }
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
        (Some(flag), None, None) if flag == "--follow" => (Suite::Follow, true),
        (Some(flag), None, None) if flag == "--holdout" => (Suite::Holdout, true),
        (Some(flag), None, None) if flag == "--new-three" => (Suite::NewThree, true),
        (Some(flag), None, None) if flag == "--extended" => (Suite::Extended, true),
        (Some(flag), None, None) if flag == "--unseen" => (Suite::Unseen, true),
        (Some(flag), None, None) if flag == "--holdout-three" => (Suite::HoldoutThree, true),
        (Some(flag), None, None) if flag == "--validation" => (Suite::Validation, true),
        (Some(flag), None, None) if flag == "--reserve" => (Suite::Reserve, true),
        (Some(flag), None, None) if flag == "--shared-case" => (Suite::SharedCase, true),
        (Some(flag), None, None) if flag == "--guard-holdout" => (Suite::GuardHoldout, true),
        (Some(flag), None, None) if flag == "--guard-test" => (Suite::GuardTest, true),
        (Some(flag), None, None) if flag == "--guard-three" => (Suite::GuardThree, true),
        (Some(flag), None, None) if flag == "--trio-holdout" => (Suite::TrioHoldout, true),
        (Some(flag), None, None) if flag == "--trio-six" => (Suite::TrioSix, true),
        (Some(flag), None, None) if flag == "--six-holdout" => (Suite::SixHoldout, true),
        (Some(flag), None, None) if flag == "--six-three" => (Suite::SixThree, true),
        (Some(flag), None, None) if flag == "--next-holdout" => (Suite::NextHoldout, true),
        (Some(flag), None, None) if flag == "--next-validation" => (Suite::NextValidation, true),
        (Some(flag), None, None) if flag == "--next-seven" => (Suite::NextSeven, true),
        (Some(flag), None, None) if flag == "--seven-holdout" => (Suite::SevenHoldout, true),
        (Some(flag), None, None) if flag == "--seven-validation" => (Suite::SevenValidation, true),
        (Some(flag), None, None) if flag == "--seven-eight" => (Suite::SevenEight, true),
        (Some(flag), None, None) if flag == "--eight-holdout" => (Suite::EightHoldout, true),
        (Some(flag), None, None) if flag == "--eight-validation" => (Suite::EightValidation, true),
        (Some(flag), None, None) if flag == "--eight-one" => (Suite::EightOne, true),
        (Some(flag), None, None) if flag == "--nine-holdout" => (Suite::NineHoldout, true),
        (Some(flag), None, None) if flag == "--nine-validation" => (Suite::NineValidation, true),
        (Some(flag), None, None) if flag == "--nine-six" => (Suite::NineSix, true),
        (Some(flag), None, None) if flag == "--ten-holdout" => (Suite::TenHoldout, true),
        (Some(flag), None, None) if flag == "--ten-validation" => (Suite::TenValidation, true),
        (Some(flag), None, None) if flag == "--ten-eight" => (Suite::TenEight, true),
        (Some(flag), None, None) if flag == "--eleven-holdout" => (Suite::ElevenHoldout, true),
        (Some(flag), None, None) if flag == "--eleven-validation" => (Suite::ElevenValidation, true),
        (Some(flag), None, None) if flag == "--eleven-five" => (Suite::ElevenFive, true),
        (Some(flag), None, None) if flag == "--twelve-holdout" => (Suite::TwelveHoldout, true),
        (Some(flag), None, None) if flag == "--twelve-validation" => (Suite::TwelveValidation, true),
        (Some(flag), None, None) if flag == "--twelve-five" => (Suite::TwelveFive, true),
        (Some(flag), None, None) if flag == "--thirteen-holdout" => (Suite::ThirteenHoldout, true),
        (Some(flag), None, None) if flag == "--thirteen-validation" => (Suite::ThirteenValidation, true),
        (Some(flag), None, None) if flag == "--thirteen-three" => (Suite::ThirteenThree, true),
        (Some(flag), None, None) if flag == "--fourteen-holdout" => (Suite::FourteenHoldout, true),
        (Some(flag), None, None) if flag == "--fourteen-validation" => (Suite::FourteenValidation, true),
        (Some(flag), None, None) if flag == "--fourteen-five" => (Suite::FourteenFive, true),
        (Some(flag), None, None) if flag == "--fifteen-holdout" => (Suite::FifteenHoldout, true),
        (Some(flag), None, None) if flag == "--fifteen-validation" => (Suite::FifteenValidation, true),
        (Some(flag), None, None) if flag == "--fifteen-two" => (Suite::FifteenTwo, true),
        (Some(flag), None, None) if flag == "--sixteen-holdout" => (Suite::SixteenHoldout, true),
        (Some(flag), None, None) if flag == "--sixteen-validation" => (Suite::SixteenValidation, true),
        (Some(flag), None, None) if flag == "--sixteen-five" => (Suite::SixteenFive, true),
        (Some(flag), None, None) if flag == "--seventeen-holdout" => (Suite::SeventeenHoldout, true),
        (Some(flag), None, None) if flag == "--seventeen-validation" => (Suite::SeventeenValidation, true),
        (Some(flag), None, None) if flag == "--seventeen-five" => (Suite::SeventeenFive, true),
        (Some(flag), None, None) if flag == "--eighteen-holdout" => (Suite::EighteenHoldout, true),
        (Some(flag), None, None) if flag == "--eighteen-validation" => (Suite::EighteenValidation, true),
        (Some(flag), None, None) if flag == "--eighteen-eleven" => (Suite::EighteenEleven, true),
        (Some(flag), None, None) if flag == "--nineteen-holdout" => (Suite::NineteenHoldout, true),
        (Some(flag), None, None) if flag == "--nineteen-validation" => (Suite::NineteenValidation, true),
        (Some(flag), None, None) if flag == "--nineteen-three" => (Suite::NineteenThree, true),
        (Some(flag), None, None) if flag == "--twenty-holdout" => (Suite::TwentyHoldout, true),
        (Some(flag), None, None) if flag == "--twenty-validation" => (Suite::TwentyValidation, true),
        (Some(flag), None, None) if flag == "--twenty-three" => (Suite::TwentyThree, true),
        (Some(flag), None, None) if flag == "--twenty-one-holdout" => (Suite::TwentyOneHoldout, true),
        (Some(flag), None, None) if flag == "--twenty-one-validation" => (Suite::TwentyOneValidation, true),
        (Some(flag), None, None) if flag == "--twenty-one-six" => (Suite::TwentyOneSix, true),
        (Some(flag), None, None) if flag == "--twenty-two-holdout" => (Suite::TwentyTwoHoldout, true),
        (Some(flag), None, None) if flag == "--twenty-two-validation" => (Suite::TwentyTwoValidation, true),
        _ => panic!("usage: counterexamples [--multiple] [--bit] | --audit-labels | --fresh | --parity-case | --paired | --held | --cancellations | --stress | --stress-held | --close-pairs | --two | --tight | --tight-stress | --tight-held | --random-two | --extra | --blind | --three | --follow | --holdout | --new-three | --extended | --unseen | --holdout-three | --validation | --reserve | --shared-case | --guard-holdout | --guard-test | --guard-three | --trio-holdout | --trio-six | --six-holdout | --six-three | --next-holdout | --next-validation | --next-seven | --seven-holdout | --seven-validation | --seven-eight | --eight-holdout | --eight-validation | --eight-one | --nine-holdout | --nine-validation | --nine-six | --ten-holdout | --ten-validation | --ten-eight | --eleven-holdout | --eleven-validation | --eleven-five | --twelve-holdout | --twelve-validation | --twelve-five | --thirteen-holdout | --thirteen-validation | --thirteen-three | --fourteen-holdout | --fourteen-validation | --fourteen-five | --fifteen-holdout | --fifteen-validation | --fifteen-two | --sixteen-holdout | --sixteen-validation | --sixteen-five | --seventeen-holdout | --seventeen-validation | --seventeen-five | --eighteen-holdout | --eighteen-validation | --eighteen-eleven | --nineteen-holdout | --nineteen-validation | --nineteen-three | --twenty-holdout | --twenty-validation | --twenty-three | --twenty-one-holdout | --twenty-one-validation | --twenty-one-six | --twenty-two-holdout | --twenty-two-validation"),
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
        Suite::Extra
        | Suite::Blind
        | Suite::Three
        | Suite::Follow
        | Suite::Holdout
        | Suite::NewThree
        | Suite::Extended
        | Suite::Unseen
        | Suite::HoldoutThree
        | Suite::Validation
        | Suite::Reserve
        | Suite::SharedCase
        | Suite::GuardHoldout
        | Suite::GuardTest
        | Suite::GuardThree
        | Suite::TrioHoldout
        | Suite::TrioSix
        | Suite::SixHoldout
        | Suite::SixThree
        | Suite::NextHoldout
        | Suite::NextValidation
        | Suite::NextSeven
        | Suite::SevenHoldout
        | Suite::SevenValidation
        | Suite::SevenEight
        | Suite::EightHoldout
        | Suite::EightValidation
        | Suite::EightOne
        | Suite::NineHoldout
        | Suite::NineValidation
        | Suite::NineSix
        | Suite::TenHoldout
        | Suite::TenValidation
        | Suite::TenEight
        | Suite::ElevenHoldout
        | Suite::ElevenValidation
        | Suite::ElevenFive
        | Suite::TwelveHoldout
        | Suite::TwelveValidation
        | Suite::TwelveFive
        | Suite::ThirteenHoldout
        | Suite::ThirteenValidation
        | Suite::ThirteenThree
        | Suite::FourteenHoldout
        | Suite::FourteenValidation
        | Suite::FourteenFive
        | Suite::FifteenHoldout
        | Suite::FifteenValidation
        | Suite::FifteenTwo
        | Suite::SixteenHoldout
        | Suite::SixteenValidation
        | Suite::SixteenFive
        | Suite::SeventeenHoldout
        | Suite::SeventeenValidation
        | Suite::SeventeenFive
        | Suite::EighteenHoldout
        | Suite::EighteenValidation
        | Suite::EighteenEleven
        | Suite::NineteenHoldout
        | Suite::NineteenValidation
        | Suite::NineteenThree
        | Suite::TwentyHoldout
        | Suite::TwentyValidation
        | Suite::TwentyThree
        | Suite::TwentyOneHoldout
        | Suite::TwentyOneValidation
        | Suite::TwentyOneSix
        | Suite::TwentyTwoHoldout
        | Suite::TwentyTwoValidation => replay(suite),
        // Keep dispatch exhaustive. Falling through to the default streams
        // can silently produce an empty report for a focused replay.
        Suite::Wide
        | Suite::Multiple
        | Suite::AuditLabels
        | Suite::Fresh
        | Suite::ParityCase
        | Suite::Paired
        | Suite::Held
        | Suite::Stress
        | Suite::StressHeld
        | Suite::ClosePairs
        | Suite::Two
        | Suite::Tight
        | Suite::TightStress
        | Suite::TightHeld
        | Suite::RandomTwo => run_suite(suite, bit, suite),
    }
}

// Each archived run started new coordinate streams for each layout,
// then continued the same streams across both widths.
fn replay(suite: Suite) {
    for (batch, base, two, paired, held) in [
        (
            Suite::Extra,
            12000,
            0xab57_b214_2de9_0897,
            0x5b18_365b_4790_a5a8,
            [
                0x728a_c120_04bf_d3ef,
                0xb812_43f0_fd21_8f0d,
                0x3a9f_efa9_4bc8_7431,
                0x07d9_a34f_eeba_f061,
            ],
        ),
        (
            Suite::Blind,
            15000,
            0x609f_d3ba_ef6c_78a2,
            0x4291_4eab_d300_7131,
            [
                0xdf27_8177_8681_5e39,
                0xb432_9846_2ba4_54ad,
                0xea00_50ac_41d4_3acc,
                0xccf7_bafb_45a0_80c7,
            ],
        ),
        (
            Suite::Follow,
            18000,
            0x3561_7268_8c79_0439,
            0x8a87_0ffa_64ba_318e,
            [
                0xfb5b_ba4a_51b6_3135,
                0x4e58_8955_45a4_33ee,
                0xecf2_e872_472c_f768,
                0x77f9_0225_e997_2d7c,
            ],
        ),
        (
            Suite::Holdout,
            21000,
            0xb707_9302_6ca2_95a9,
            0xe461_bc39_fa73_5df4,
            [
                0x6919_94bf_de18_5aeb,
                0x2f48_dd17_94dc_35b6,
                0x4117_efc9_6adc_48cb,
                0x05f4_d321_a083_2ea7,
            ],
        ),
        (
            Suite::Extended,
            24000,
            0x5d42_938a_47c2_9980,
            0xf635_5777_303b_0a27,
            [
                0x2b63_7175_9c16_92fd,
                0x33c6_5048_2bf2_4935,
                0xa773_fcf5_0108_0ecf,
                0xcdaa_7b0c_755f_1034,
            ],
        ),
        (
            Suite::Unseen,
            27000,
            0x16e7_e5b8_d4ac_f7c7,
            0x53aa_954f_eb44_73b9,
            [
                0xe1c3_765f_c885_4ad2,
                0xa25c_f6a0_b658_a0ef,
                0xb5c2_04d1_9237_4206,
                0xb7ed_d19c_8be2_dca6,
            ],
        ),
        (
            Suite::Validation,
            30000,
            0xdd26_3e27_24e6_5d40,
            0x5edf_5a00_7cd7_974a,
            [
                0x2cf9_7f58_9fc4_f705,
                0xb018_1b29_4e29_0a45,
                0xca60_b858_f7b7_0994,
                0xc0d7_db25_3547_b5dc,
            ],
        ),
        (
            Suite::Validation,
            33000,
            0xaf07_b78f_8eef_ee23,
            0xd820_b535_c1e0_de30,
            [
                0x9934_ae80_f8ce_be31,
                0x5b37_52a4_3707_28a4,
                0x22d4_2359_b4de_c60d,
                0xbe83_5960_59d5_43c3,
            ],
        ),
        (
            Suite::Reserve,
            36000,
            0x17b2_f693_5c46_a08d,
            0x63be_9827_016a_f45d,
            [
                0xb437_6f9d_d53a_c208,
                0xd902_56a1_c40d_3e87,
                0x3ac5_f702_b914_e6d8,
                0xc508_a13d_284b_97ef,
            ],
        ),
        (
            Suite::GuardHoldout,
            39000,
            0x4000_eff2_bc90_ac40,
            0x96cf_e3db_7ca0_d29c,
            [
                0x9243_99d6_c310_1108,
                0xc228_58a4_4d71_6ee0,
                0xb9fc_e94e_b35c_fcae,
                0x7702_869c_f7ba_64ca,
            ],
        ),
        (
            Suite::GuardTest,
            42000,
            0x5542_daba_ca4c_cddd,
            0x6c7c_d80b_d715_cb34,
            [
                0x2e8e_089d_a754_8d26,
                0x22da_52b9_a2be_f38e,
                0x652f_c319_0ef9_bbad,
                0xef94_f3f5_d954_cf16,
            ],
        ),
        (
            Suite::TrioHoldout,
            45000,
            0x440b_c144_eff4_d434,
            0x17a3_46ce_fc70_41e9,
            [
                0x18a2_2ea2_d186_04a4,
                0xd016_e592_e632_5c64,
                0x2446_97a8_cba0_0a57,
                0xc3d2_fd2d_89f9_ca23,
            ],
        ),
        (
            Suite::SixHoldout,
            48000,
            0x6c23_2b2d_b977_9173,
            0x45bb_f9ed_e022_012c,
            [
                0x8ff9_869c_8d43_8c2a,
                0x6373_c225_e449_aa09,
                0x7ccc_a029_08cc_711e,
                0x6703_9611_02b1_17a1,
            ],
        ),
        (
            Suite::NextHoldout,
            51000,
            0x0e00_6bc8_d2cb_f7ab,
            0xfaac_927a_ef34_15e8,
            [
                0xf754_6bc4_5fe5_9fb6,
                0x686e_29d2_63aa_11bc,
                0xcb56_42e4_4d57_838e,
                0x0b54_5843_921c_7626,
            ],
        ),
        (
            Suite::NextValidation,
            54000,
            0xebc1_6622_b7ee_e439,
            0xcf19_a957_d6d1_f3a0,
            [
                0xacc6_02ca_26d3_07e9,
                0xf8f3_4e56_c4f8_5993,
                0x4f15_a8f7_c38e_d856,
                0x90dc_bdbf_d426_db21,
            ],
        ),
        // The first 64 bits of SHA-256("Makoto Learn holdout <base> <layout>")
        // in layout order two, paired, wide, shared, mixed, tail.
        (
            Suite::SevenHoldout,
            57000,
            0xb957_06e9_7590_20b1,
            0x9044_3355_56df_4af2,
            [
                0x238a_7adf_4677_fa54,
                0xba1b_00c1_2850_dbb9,
                0x344f_50b5_8c7b_19bd,
                0x2edc_fe4e_c5c6_a147,
            ],
        ),
        (
            Suite::SevenValidation,
            60000,
            0xbd7a_a91f_aa77_feca,
            0x9436_6d93_8a6e_de88,
            [
                0xae42_e385_4904_e222,
                0x493a_312a_a34e_b1bc,
                0xaf6b_865b_76a0_a1cc,
                0x4cf4_f79c_b446_0f3f,
            ],
        ),
        (
            Suite::EightHoldout,
            63000,
            0x6ee4_605f_f80f_f53f,
            0xef89_6109_fb94_5d06,
            [
                0xffba_746d_adf8_319a,
                0x48e5_c291_2193_dea8,
                0x7bae_a7a0_894c_7ee9,
                0x2667_d617_1ccf_d731,
            ],
        ),
        (
            Suite::EightValidation,
            66000,
            0x3cf2_99b6_c0b1_c0df,
            0x388b_9da2_61b4_2b9d,
            [
                0x626d_5fa8_eb70_9a87,
                0x20a4_5e51_697b_a058,
                0x2fb6_7a2c_cabc_5ebf,
                0x43af_ee81_2150_1aa8,
            ],
        ),
        (
            Suite::NineHoldout,
            69000,
            0x2955_3ee6_33fb_aeca,
            0xda75_9e1f_4bfd_f08e,
            [
                0x0d24_375a_8eec_9237,
                0x5afe_6719_ebdc_2165,
                0x4811_8b3f_ac12_660d,
                0x7248_be4f_3d8d_d86e,
            ],
        ),
        (
            Suite::NineValidation,
            72000,
            0x1c5b_5889_0de2_c3a7,
            0x7fcc_a9c4_6ca6_6072,
            [
                0x7f88_80a4_9f92_565a,
                0x6e76_f55f_a72c_a646,
                0x3c5d_464f_bced_0236,
                0x347f_49b0_f428_c3e0,
            ],
        ),
        (
            Suite::TenHoldout,
            75000,
            0xfef2_4544_a6f4_e61d,
            0xc549_f021_e999_6553,
            [
                0xaef8_a692_c4bd_4f25,
                0x389e_36f9_3787_b5c2,
                0x6e8a_b21b_01bc_d825,
                0x4621_2797_f067_cf81,
            ],
        ),
        (
            Suite::TenValidation,
            78000,
            0xfdcf_2344_3c7e_2787,
            0x157e_3299_4c9b_ee9b,
            [
                0x2f01_e5fb_b5e2_0f1f,
                0x5a6d_9531_3707_f75c,
                0x82c1_17f9_6956_ad74,
                0x30c1_4b96_604a_23a9,
            ],
        ),
        (
            Suite::ElevenHoldout,
            81000,
            0xbcaf_7745_1d69_190d,
            0x921c_72fc_67f0_0e87,
            [
                0xe4d0_e5dc_3055_16db,
                0x62c3_4d84_1c90_ef2a,
                0x0286_342e_b5f6_7f8d,
                0xe161_c6a4_922c_9c78,
            ],
        ),
        (
            Suite::ElevenValidation,
            84000,
            0x3b88_8e04_9b8f_388e,
            0x3798_6e99_490a_93e4,
            [
                0x8285_6069_5fea_f423,
                0xdcfa_6046_cac2_30ec,
                0x7d85_9b8f_e929_f718,
                0x41e1_b8f5_07c2_0e99,
            ],
        ),
        (
            Suite::TwelveHoldout,
            87000,
            0x3417_46fe_7091_778a,
            0x42d4_de60_f89f_be0f,
            [
                0x90bb_4dff_c70e_7ddc,
                0xad6a_5878_7f76_28e2,
                0x090d_ebc5_10b8_b298,
                0x952e_c829_4d04_6d07,
            ],
        ),
        (
            Suite::TwelveValidation,
            90000,
            0xf01c_ea76_e114_8321,
            0xc0bb_e1e4_3332_589e,
            [
                0x1434_2ca7_b091_13c7,
                0x12d7_b20e_2ed5_bdd6,
                0x8156_fc30_8b16_86e9,
                0x6be4_28a1_4756_6bf9,
            ],
        ),
        (
            Suite::ThirteenHoldout,
            93000,
            0x57fe_71a5_f112_3230,
            0x7c69_759f_b87c_9209,
            [
                0x45b2_8ccd_10d4_9650,
                0x2dc7_0ae6_4f61_0e95,
                0xc89b_e9f9_2742_8a60,
                0x148d_97b8_f000_cbac,
            ],
        ),
        (
            Suite::ThirteenValidation,
            96000,
            0x6bdf_a8d7_47af_798e,
            0xfdbb_f97d_ed7e_bace,
            [
                0x3283_e9fd_b400_fba7,
                0xdaee_a02a_dd18_04a8,
                0x81c3_148d_8933_2822,
                0xb222_a2d4_28f9_62c9,
            ],
        ),
        (
            Suite::FourteenHoldout,
            99000,
            0x28e5_4a88_14c1_20b3,
            0xd76d_55d8_cf16_c4d6,
            [
                0xa7b9_3705_28af_206b,
                0x0454_fe7f_046c_7ab8,
                0x0908_7bba_eaf5_e593,
                0xe023_f3af_3d9a_64e6,
            ],
        ),
        (
            Suite::FourteenValidation,
            102000,
            0xdec8_870e_5376_8d14,
            0x440e_6fd9_a7f2_d3ea,
            [
                0xee0a_ab4e_5ab8_125e,
                0x0745_6d87_ccf4_60c1,
                0x6862_7fb6_3b00_4483,
                0xae4b_0ab2_a5d9_8b45,
            ],
        ),
        (
            Suite::FifteenHoldout,
            105000,
            0xb339_1a82_01ae_f88b,
            0xf3d8_efa2_9fa9_aced,
            [
                0x922b_99a6_cb38_52ad,
                0xeff7_9b81_0a9b_f6d2,
                0x95d5_dedf_7a4a_08e4,
                0x0cbf_9ad3_5920_e374,
            ],
        ),
        (
            Suite::FifteenValidation,
            108000,
            0xc753_5ecd_fede_3d7c,
            0xcfdf_53d1_f442_e861,
            [
                0x0df6_e578_4d73_413f,
                0x35ae_3e79_b971_b479,
                0xd0ba_8e30_c162_9fce,
                0x03d8_525d_59aa_475f,
            ],
        ),
        (
            Suite::SixteenHoldout,
            111000,
            0x1d1c_4617_0b09_e0e2,
            0xea58_4df8_5406_7194,
            [
                0xd5b6_d3b3_191e_af2d,
                0x64db_35e5_d843_ec92,
                0x8a44_5110_b04e_6c8e,
                0x842a_7783_f399_0b9a,
            ],
        ),
        (
            Suite::SixteenValidation,
            114000,
            0x1ea6_f7cf_07bb_ce33,
            0x9235_280a_0db3_e51a,
            [
                0xed46_fef3_eef2_08bd,
                0x9672_6319_01ff_39ff,
                0x2466_a2bf_bd19_4dfc,
                0x9cff_1256_37c0_3fdb,
            ],
        ),
        (
            Suite::SeventeenHoldout,
            117000,
            0x5517_5f9c_bb6d_2783,
            0x3895_498a_bc57_414f,
            [
                0x9b7f_f8ea_6b93_e053,
                0x3f7a_c074_db16_9c96,
                0x0eb2_7398_bb24_b227,
                0xaa21_e810_a895_0d33,
            ],
        ),
        (
            Suite::SeventeenValidation,
            120000,
            0x8aeb_1e98_213b_976b,
            0xc015_fc7a_6051_b5e1,
            [
                0xe200_d4a7_9350_2f18,
                0xbdee_8179_3f6a_d1c7,
                0x29b1_db66_35e1_867c,
                0x668b_e04f_e7e1_23ae,
            ],
        ),
        (
            Suite::EighteenHoldout,
            123000,
            0x3382_46bb_510d_341e,
            0x3b02_e689_94b1_394b,
            [
                0xc9ad_f5e7_ecbf_ff84,
                0x93a7_2065_a02d_fcc4,
                0x84c4_3fa2_cc79_4cd6,
                0x453c_8de6_1259_780e,
            ],
        ),
        (
            Suite::EighteenValidation,
            126000,
            0x9f3e_dbb5_c6f1_a266,
            0xb271_f3f8_710a_cc6c,
            [
                0x48a1_ba70_7bdd_b0d6,
                0xe457_a1f5_d9ef_f68c,
                0xcbd1_1385_b087_8b49,
                0x32cb_9921_bbb4_dea1,
            ],
        ),
        (
            Suite::NineteenHoldout,
            129000,
            0xd445_5810_7c4f_45f3,
            0xb898_7f16_d3d6_a912,
            [
                0x8150_78c6_a2d7_3d91,
                0x885c_e084_db53_2fca,
                0xa3a9_b573_9eaa_50be,
                0x48c9_d762_03ad_8b2b,
            ],
        ),
        (
            Suite::NineteenValidation,
            132000,
            0xddfe_0063_bf0f_e6f9,
            0x4172_17e7_c2a1_a480,
            [
                0x5eaf_9769_578c_13a8,
                0xa377_de16_f97d_401e,
                0x8752_4036_9367_1af1,
                0x14b7_221c_dfa0_3532,
            ],
        ),
        (
            Suite::TwentyHoldout,
            135000,
            0x743b_88e2_68db_8402,
            0xfa34_42e0_4f3e_cdbe,
            [
                0x35c7_d74b_5338_82ed,
                0xde2f_22cf_c53d_3fd6,
                0x54fd_804e_413b_e9ad,
                0x4abc_164c_8f23_1ac7,
            ],
        ),
        (
            Suite::TwentyValidation,
            138000,
            0xc157_b33f_6f03_e6a9,
            0x7ed0_97a5_267b_42c4,
            [
                0x301e_2af0_6bf5_1481,
                0x7589_f8dd_82f2_b305,
                0x7703_00cc_1d6b_2f2f,
                0x5fe1_5d31_c6b4_88ec,
            ],
        ),
        (
            Suite::TwentyOneHoldout,
            141000,
            0xe196_88b6_53a5_eb4d,
            0xcd9b_48b8_d238_75bb,
            [
                0xed75_13d1_b834_e504,
                0x02eb_fc43_eccb_4eaa,
                0xf9eb_3062_b48a_ecce,
                0x9ed9_257e_cc00_f9b2,
            ],
        ),
        (
            Suite::TwentyOneValidation,
            144000,
            0xd9f1_d047_4458_6435,
            0x9a61_bdc6_0dd9_b048,
            [
                0x798b_ad7e_b5ca_1924,
                0xe1f8_df82_e77a_eedd,
                0x9598_696b_efef_3b14,
                0xf62c_a378_32ee_b21f,
            ],
        ),
        (
            Suite::TwentyTwoHoldout,
            147000,
            0x1df6_7360_ba0e_5265,
            0x2475_572d_c0fa_88fc,
            [
                0x4812_4c45_e0ef_809f,
                0xfd58_4c9d_4b2b_575f,
                0x4e61_05be_0b75_a8f7,
                0xa8d1_6e0f_fcee_302c,
            ],
        ),
        (
            Suite::TwentyTwoValidation,
            150000,
            0x8f0e_3a2a_d171_44f9,
            0xa513_9e7e_15aa_3be5,
            [
                0xa554_f358_36d9_edca,
                0xc105_d45a_f6f7_2c07,
                0xbe03_7775_5732_2b45,
                0x8692_9665_3a33_9454,
            ],
        ),
    ] {
        let selected = match suite {
            Suite::Three => matches!(batch, Suite::Extra | Suite::Blind),
            Suite::NewThree => matches!(batch, Suite::Follow | Suite::Holdout),
            Suite::HoldoutThree => batch == Suite::Unseen,
            Suite::SharedCase => batch == Suite::Reserve,
            Suite::GuardThree => matches!(batch, Suite::GuardHoldout | Suite::GuardTest),
            Suite::TrioSix => batch == Suite::TrioHoldout,
            Suite::SixThree => batch == Suite::SixHoldout,
            Suite::NextSeven => matches!(batch, Suite::NextHoldout | Suite::NextValidation),
            Suite::SevenEight => matches!(batch, Suite::SevenHoldout | Suite::SevenValidation),
            Suite::EightOne => batch == Suite::EightHoldout,
            Suite::NineSix => matches!(batch, Suite::NineHoldout | Suite::NineValidation),
            Suite::TenEight => matches!(batch, Suite::TenHoldout | Suite::TenValidation),
            Suite::ElevenFive => batch == Suite::ElevenHoldout,
            Suite::TwelveFive => batch == Suite::TwelveHoldout,
            Suite::ThirteenThree => {
                matches!(batch, Suite::ThirteenHoldout | Suite::ThirteenValidation)
            }
            Suite::FourteenFive => {
                matches!(batch, Suite::FourteenHoldout | Suite::FourteenValidation)
            }
            Suite::FifteenTwo => matches!(batch, Suite::FifteenHoldout | Suite::FifteenValidation),
            Suite::SixteenFive => matches!(batch, Suite::SixteenHoldout | Suite::SixteenValidation),
            Suite::SeventeenFive => {
                matches!(batch, Suite::SeventeenHoldout | Suite::SeventeenValidation)
            }
            Suite::EighteenEleven => {
                matches!(batch, Suite::EighteenHoldout | Suite::EighteenValidation)
            }
            Suite::NineteenThree => batch == Suite::NineteenHoldout,
            Suite::TwentyThree => matches!(batch, Suite::TwentyHoldout | Suite::TwentyValidation),
            Suite::TwentyOneSix => {
                matches!(batch, Suite::TwentyOneHoldout | Suite::TwentyOneValidation)
            }
            _ => suite == batch,
        };
        if !selected {
            continue;
        }
        for (layout, streams, seeds) in [
            (Suite::RandomTwo, [two, 0, 0, 0], base + 1..=base + 128),
            (
                Suite::TightStress,
                [paired, 0, 0, 0],
                base + 1001..=base + 1064,
            ),
            (Suite::TightHeld, held, base + 2001..=base + 2128),
        ] {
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
