//! These comparisons quantify over the initial input and arbitrary loop
//! predecessors. Only input bits may be chosen by a strict witness.
use makoto_core::{
    refinement::{prove, Metric, Mode},
    FnId, Program,
};
use makoto_front::{check_linked_package_as, LanguageProfile, Options};

fn pair(src: &str) -> (Program, FnId, FnId, FnId) {
    let src = format!("{src}\nfn main() {{}}");
    let p = check_linked_package_as(
        LanguageProfile::V0_2,
        &[("src/main.mkt", src.as_bytes())],
        &Options::default(),
        &[],
    )
    .unwrap()
    .program;
    let id = |name| FnId(p.fns.iter().position(|f| f.name.name == name).unwrap() as u32);
    let (a, b, better) = (id("exact"), id("preview"), id("better"));
    (p, a, b, better)
}

#[test]
fn induction_derives_the_guard_bound_and_checks_the_terminal_step() {
    let (p, a, b, better) = pair(
        r#"
        fn exact(n:u32) -> u32 {
            let mut i = 0u32;
            while i != n invariant i <= n decreases n - i { i += 1; }
            i
        }
        fn preview(n:u32) -> u32 {
            let mut j = 0u32;
            while n > j invariant j <= n decreases n - j { j = 1u32 + j; }
            n
        }
        fn better(n:u32, a:u32, b:u32) -> bool { a == n && b == n }
        "#,
    );
    let proof = prove(&p, a, b, Mode::Behavioral(better)).unwrap();
    assert_eq!(proof["inductive_loops"], 1);
    assert_eq!(proof["return_paths"], 2);
    assert!(prove(&p, a, b, Mode::Strict(better)).is_err());
}

#[test]
fn strict_gain_requires_a_real_positive_trip_and_handles_zero_trips() {
    let src = r#"
        fn exact(n:u8) -> u8 {
            let mut i = 0u8;
            let mut score = 0u8;
            while i < n invariant i <= n decreases n - i { score = i; i += 1; }
            score
        }
        fn preview(n:u8) -> u8 {
            let mut i = 0u8;
            let mut answer = 0u8;
            while i < n invariant i <= n decreases n - i { i += 1; answer = i; }
            answer
        }
        fn better(a:u8, b:u8) -> bool { b >= a }
    "#;
    let (p, a, b, better) = pair(src);
    let proof = prove(&p, a, b, Mode::Strict(better)).unwrap();
    let bits = proof["strict_witness"]["set_bits"].as_array().unwrap();
    assert!(!bits.is_empty() && bits.iter().all(|x| x[0] == 0));
    assert!(prove(&p, b, a, Mode::Behavioral(better)).is_err());
    let (p, a, b, better) = pair(&src.replace("score = 0u8", "score = 1u8"));
    assert!(prove(&p, a, b, Mode::Behavioral(better)).is_err());
}

#[test]
fn impossible_accumulator_values_cannot_supply_strict_witnesses() {
    let (p, a, b, better) = pair(
        r#"
        fn exact(n:u8) -> u8 {
            let mut i = 0u8;
            while i < n invariant i <= n decreases n - i { i += 1; }
            0
        }
        fn preview(n:u8) -> u8 {
            let mut i = 0u8;
            let mut extra = 0u8;
            while i < n invariant i <= n decreases n - i { extra = extra | 0u8; i += 1; }
            extra
        }
        fn better(a:u8, b:u8) -> bool { b >= a }
        "#,
    );
    assert!(prove(&p, a, b, Mode::Behavioral(better)).is_ok());
    assert!(prove(&p, a, b, Mode::Strict(better)).is_err());
}

#[test]
fn repeated_savings_preserve_mutable_state_and_reject_step_regression() {
    let src = r#"
        fn exact(n:u8, state:&mut u8) -> u8 {
            let mut i = 0u8;
            while i < n invariant i <= n decreases n - i {
                state = state +% 1u8;
                state = state +% 0u8;
                i += 1;
            }
            i
        }
        fn preview(n:u8, state:&mut u8) -> u8 {
            let mut i = 0u8;
            while i < n invariant i <= n decreases n - i {
                state = 1u8 +% state;
                i += 1;
            }
            i
        }
        fn better(a:u8, b:u8) -> bool { true }
    "#;
    let (p, a, b, _) = pair(src);
    let mode = Mode::Pareto {
        predicates: &[],
        metrics: &[Metric::Steps, Metric::Writes],
    };
    let proof = prove(&p, a, b, mode).unwrap();
    assert!(proof.get("teacher_maximum").is_none());
    assert!(proof.get("candidate_maximum").is_none());
    let bits = proof["strict_witness"]["set_bits"].as_array().unwrap();
    assert!(!bits.is_empty() && bits.iter().all(|x| x[0] == 0));
    assert!(prove(&p, b, a, Mode::Cost(Metric::Steps)).is_err());
    let (p, a, b, better) = pair(&src.replace("1u8 +% state", "2u8 +% state"));
    assert!(prove(&p, a, b, Mode::Behavioral(better)).is_err());
}

#[test]
fn a_matching_nonterminating_back_edge_cannot_give_a_vacuous_proof() {
    let (p, a, b, better) = pair(
        r#"
        fn exact(n:u8) -> u8 {
            let mut i = 0u8;
            while i < n invariant i <= n decreases n - i { i = i | 0u8; }
            0
        }
        fn preview(n:u8) -> u8 {
            let mut i = 0u8;
            while i < n invariant i <= n decreases n - i { i = i | 0u8; }
            1
        }
        fn better(a:u8, b:u8) -> bool { b >= a }
        "#,
    );
    assert!(prove(&p, a, b, Mode::Strict(better)).is_err());
}

#[test]
fn conditional_steps_keep_each_terminal_outcome_separate() {
    let (p, a, b, better) = pair(
        r#"
        fn exact(n:u8) -> u8 {
            let mut i = 0u8;
            let mut score = 0u8;
            while i < n invariant i <= n decreases n - i {
                if i == 0 { score = 1; } else { score = 0; }
                i += 1;
            }
            score
        }
        fn preview(n:u8) -> u8 {
            let mut i = 0u8;
            let mut score = 0u8;
            while i != n invariant i <= n decreases n - i {
                if i != 0 { score = 1; } else { score = 1; }
                i += 1;
            }
            score
        }
        fn better(a:u8, b:u8) -> bool { b >= a }
        "#,
    );
    let proof = prove(&p, a, b, Mode::Strict(better)).unwrap();
    assert_eq!(proof["return_paths"], 3);
    let bits = proof["strict_witness"]["set_bits"].as_array().unwrap();
    assert!(bits.iter().any(|x| x[0] == 0 && x[1].as_u64().unwrap() > 0));
    assert!(prove(&p, b, a, Mode::Behavioral(better)).is_err());
}

#[test]
fn regression_in_a_nonterminal_branch_is_checked_on_every_step() {
    let (p, a, b, _) = pair(
        r#"
        fn exact(n:u8) -> u8 {
            let mut i = 0u8;
            while i < n invariant i <= n decreases n - i {
                i += 1;
                if i != n { i = i | 0u8; }
            }
            i
        }
        fn preview(n:u8) -> u8 {
            let mut i = 0u8;
            while i < n invariant i <= n decreases n - i {
                i += 1;
                if i != n { i = i | 0u8; i = i | 0u8; }
            }
            i
        }
        fn better(a:u8, b:u8) -> bool { true }
        "#,
    );
    assert!(prove(&p, b, a, Mode::Cost(Metric::Steps)).is_ok());
    assert!(prove(&p, a, b, Mode::Cost(Metric::Steps)).is_err());
}

#[test]
fn progress_must_have_the_same_direction_across_all_branches() {
    let (p, a, b, better) = pair(
        r#"
        fn exact(n:u8) -> u8 {
            let mut i = 0u8;
            while i < n invariant i <= n decreases n - i {
                if i == 0 { i = 1; } else { i = 0; }
            }
            0
        }
        fn preview(n:u8) -> u8 {
            let mut i = 0u8;
            while i < n invariant i <= n decreases n - i {
                if i == 0 { i = 1; } else { i = 0; }
            }
            1
        }
        fn better(a:u8, b:u8) -> bool { b >= a }
        "#,
    );
    assert!(prove(&p, a, b, Mode::Strict(better)).is_err());
}

// j is initialized inside the outer body on every visit. Only i and state
// can be carried on the outer back edge. n and m include both zero-trip cases.
fn nested_state(left: &str, right: &str) -> (Program, FnId, FnId, FnId) {
    let entry = |name: &str, body: &str| {
        format!(
            r#"
        fn {name}(n:u8, m:u8, state:&mut u8) -> u8 {{
            let mut i = 0u8;
            while i < n invariant i <= n decreases n - i {{
                let mut j = 0u8;
                while j < m invariant j <= m decreases m - j {{
                    {body}
                    j += 1;
                }}
                i += 1;
            }}
            i
        }}
        "#
        )
    };
    pair(&format!(
        r#"
        fn touch(state:&mut u8, x:u8) {{ state = state +% x; }}
        fn identical(state:&mut u8, x:u8) {{ state = state +% x; }}
        fn better(a:u8, b:u8) -> bool {{ b >= a }}
        {} {}
        "#,
        entry("exact", left),
        entry("preview", right)
    ))
}

#[test]
fn nested_full_state_checks_three_levels_of_mutable_carry() {
    use makoto_core::equivalence::{prove as equivalent, Mode::FullState};

    let innermost = |update: &str| {
        format!(
            r#"
        let mut k = 0u8;
        while k < 3 invariant k <= 3 decreases 3 - k {{
            {update}
            k += 1;
        }}
        "#
        )
    };
    let left = innermost("state = state +% 1u8;");
    let right = innermost("state = 1u8 +% state;");
    let (p, a, b, _) = nested_state(&left, &right);
    let proof = equivalent(&p, a, b, FullState).unwrap();
    assert_eq!(proof["mutable_parameters"][0], 2);
    let (p, a, b, better) = nested_state(&left, &innermost("state = 2u8 +% state;"));
    assert!(equivalent(&p, a, b, FullState).is_err());
    assert!(prove(&p, a, b, Mode::Behavioral(better)).is_err());
}

#[test]
fn nested_calls_compare_the_callee_arguments_and_mutable_prestate() {
    let left = "touch(&mut state, j);";
    let (p, a, b, better) = nested_state(left, "touch(&mut state, j +% 0u8);");
    let proof = prove(&p, a, b, Mode::Behavioral(better)).unwrap();
    assert!(proof["matched_calls"].as_u64().unwrap() > 0);
    for bad in [
        "identical(&mut state, j);",
        "touch(&mut state, j +% 1u8);",
        // A shared fresh writeback must never conceal different input state.
        "state = 1u8 +% state; touch(&mut state, j);",
        "if i != 0 { touch(&mut state, j); }",
        "touch(&mut state, j); touch(&mut state, j);",
    ] {
        let (p, a, b, better) = nested_state(left, bad);
        assert!(prove(&p, a, b, Mode::Behavioral(better)).is_err(), "{bad}");
    }
}

fn nested_score(left: &str, right: &str) -> String {
    let entry = |name: &str, body: &str| {
        format!(
            r#"
        fn {name}(n:u8, m:u8) -> u8 {{
            let mut score = 0u8;
            let mut i = 0u8;
            while i < n invariant i <= n decreases n - i {{
                score = 0;
                let mut j = 0u8;
                while j < m invariant j <= m decreases m - j {{
                    {body}
                    j += 1;
                }}
                i += 1;
            }}
            score
        }}
        "#
        )
    };
    format!(
        r#"
        fn opaque(x:u8) -> bool {{ true }}
        fn better(a:u8, b:u8) -> bool {{ b >= a }}
        {} {}
        "#,
        entry("exact", left),
        entry("preview", right)
    )
}

fn assert_both_loops_entered(proof: &serde_json::Value) {
    let inputs = &proof["strict_witness"]["inputs"];
    for slot in [0, 1] {
        assert!(inputs[slot].as_u64().unwrap() > 0, "{proof}");
    }
}

#[test]
fn strict_nested_gain_requires_both_loops_and_every_opaque_reply() {
    let original = "if opaque(j) { score = 0; } else { score = 0; }";
    let improved = "if opaque(j) { score = 1; } else { score = 2; }";
    let source = nested_score(original, improved);
    let (p, a, b, better) = pair(&source);
    let proof = prove(&p, a, b, Mode::Strict(better)).unwrap();
    assert_both_loops_entered(&proof);
    assert!(prove(&p, b, a, Mode::Behavioral(better)).is_err());

    // The helper implementation happens to return true. The proof must
    // also account for a false reply in the last inner iteration.
    let sometimes = "if opaque(j) { score = 1; } else { score = 0; }";
    let (p, a, b, better) = pair(&nested_score(original, sometimes));
    assert!(prove(&p, a, b, Mode::Behavioral(better)).is_ok());
    assert!(prove(&p, a, b, Mode::Strict(better)).is_err());

    // Changing the teacher's reset affects only n > 0 and m == 0.
    let (p, a, b, better) = pair(&source.replacen("score = 0;", "score = 1;", 1));
    assert!(prove(&p, a, b, Mode::Behavioral(better)).is_err());
}

#[test]
fn an_arbitrary_inner_predecessor_is_not_a_strict_witness() {
    let source = nested_score("score = 0;", "score = score | 0u8;");
    let (p, a, b, better) = pair(&source);
    assert!(prove(&p, a, b, Mode::Behavioral(better)).is_ok());
    assert!(prove(&p, a, b, Mode::Strict(better)).is_err());
}

#[test]
fn nested_costs_check_nonterminal_branches_and_real_savings() {
    let slow = "state = state +% 1u8; state = state +% 0u8;";
    let fast = "state = 1u8 +% state;";
    let (p, a, b, _) = nested_state(slow, fast);
    let mode = Mode::Pareto {
        predicates: &[],
        metrics: &[Metric::Steps, Metric::Writes],
    };
    let proof = prove(&p, a, b, mode).unwrap();
    assert_both_loops_entered(&proof);
    assert!(prove(&p, b, a, Mode::Cost(Metric::Writes)).is_err());

    // The two final iterations cost the same. The regression occurs only
    // when both loops will execute another iteration.
    let early = "if i +% 1u8 != n { if j +% 1u8 != m { state = state +% 0u8; } }";
    let extra = early.replace(
        "state = state +% 0u8;",
        "state = state +% 0u8; state = state +% 0u8;",
    );
    let (p, a, b, _) = nested_state(early, &extra);
    assert!(prove(&p, b, a, Mode::Cost(Metric::Steps)).is_ok());
    assert!(prove(&p, a, b, Mode::Cost(Metric::Steps)).is_err());
}

#[test]
fn outer_progress_cannot_hide_a_stalled_inner_loop() {
    let source = nested_score("score = 0;", "score = 1;");
    let (p, a, b, better) = pair(&source);
    assert!(prove(&p, a, b, Mode::Strict(better)).is_ok());
    let (p, a, b, better) = pair(&source.replace("j += 1;", "j = j | 0u8;"));
    assert!(prove(&p, a, b, Mode::Behavioral(better)).is_err());
    assert!(prove(&p, a, b, Mode::Strict(better)).is_err());
}

fn fixed_score(left: &str, right: &str) -> String {
    nested_score(left, right)
        .replace("i < n", "i < 2")
        .replace("i <= n", "i <= 2")
        .replace("n - i", "2 - i")
        .replace("j < m", "j < 3")
        .replace("j <= m", "j <= 3")
        .replace("m - j", "3 - j")
}

#[test]
fn nested_refinement_charges_all_rounds_for_absolute_ceilings() {
    use makoto_core::refinement::{prove_with, Limits, Options, ResourceModel, Resources};
    let source = fixed_score("score = 0;", "score = 1;");
    let (p, a, b, better) = pair(&source);
    let timed = |deadline| {
        prove(
            &p,
            a,
            b,
            Mode::Timed {
                deadline,
                predicate: Some(better),
            },
        )
    };
    let proof = timed(1000).unwrap();
    let steps = proof["candidate_maximum"]["steps"].as_u64().unwrap();
    assert_eq!(proof["max_loop_depth"], 2);
    assert_eq!(proof["fully_executed_loops"], 3);
    assert!(proof.get("inductive_loops").is_none());
    assert!(steps >= 30 && timed(steps).is_ok() && timed(steps - 1).is_err());
    let with_limit = |limit| Options {
        resources: Some(ResourceModel {
            target: "test".into(),
            statement: Resources {
                nanoseconds: 2,
                ..Default::default()
            },
            calls: Default::default(),
            limits: Limits {
                nanoseconds: Some(limit),
                ..Default::default()
            },
        }),
        ..Default::default()
    };
    assert!(prove_with(&p, a, b, Mode::Strict(better), &with_limit(2 * steps)).is_ok());
    assert!(prove_with(&p, a, b, Mode::Strict(better), &with_limit(2 * steps - 1)).is_err());
}

#[test]
fn dynamic_array_loans_check_each_index_and_write_back_to_the_same_element() {
    use makoto_core::equivalence::{prove as equivalent, Mode::Loop};
    let source = r#"
        fn update(byte:&mut u8, slot:usize) -> u8 { byte = byte +% 1; byte }
        fn exact(bytes:&mut [u8;4]) -> u8 {
            let mut i=0usize;
            while i < bytes.len() invariant i <= 4 decreases 4-i {
                let x=update(&mut bytes[i],i);
                bytes[i]=x +% bytes[i];
                i+=1;
            }
            bytes[0]
        }
        fn preview(bytes:&mut [u8;4]) -> u8 {
            let mut i=0usize;
            while i < 4usize invariant i <= 4 decreases 4-i {
                let y=update(&mut bytes[i],i);
                bytes[i]=bytes[i] +% y;
                i+=1;
            }
            bytes[0]
        }
        fn better(a:u8,b:u8)->bool{a==b}
    "#;
    let (p, a, b, better) = pair(source);
    let proof = equivalent(&p, a, b, Loop).unwrap();
    assert_eq!(proof["method"], "core-inductive-loop-v1");
    assert_eq!(proof["opaque_helpers"][0], "main::update");
    prove(&p, a, b, Mode::Behavioral(better)).unwrap();
    for change in ["bytes[i]=bytes[i] +% 1;", "bytes[0]=bytes[i] +% y;"] {
        let (p, a, b, _) = pair(&source.replace("bytes[i]=bytes[i] +% y;", change));
        assert!(equivalent(&p, a, b, Loop).is_err());
    }
    let (p, a, b, _) = pair(
        &source
            .replace("i < bytes.len()", "i <= bytes.len()")
            .replace("i < 4usize", "i <= 4usize"),
    );
    assert!(equivalent(&p, a, b, Loop).is_err());
}

#[test]
fn mutating_guard_updates_are_visible_on_zero_trips_and_repeated_checks() {
    use makoto_core::equivalence::{prove as equivalent, Mode::FullState};
    let src = r#"
        fn guard(x:&mut u8)->bool{x=0; false}
        fn exact(x:&mut u8)->u8 {
            let mut i=0u8;
            while ({ let go=guard(&mut x); go && i < 4 }) invariant i <= 4 decreases 4-i { i+=1; }
            x
        }
        fn preview(x:&mut u8)->u8 {
            let saved=x;
            let mut i=0u8;
            while ({ let go=guard(&mut x); go && i < 4 }) invariant i <= 4 decreases 4-i { i=1u8+i; }
            x +% 0
        }
        fn better(a:u8,b:u8)->bool{b>=a}
    "#;
    let (p, a, b, better) = pair(src);
    let proof = equivalent(&p, a, b, FullState).unwrap();
    assert!(proof["matched_calls"].as_u64().unwrap() >= 3);
    assert!(prove(&p, a, b, Mode::Strict(better)).is_err());
    for result in ["if i == 0 {return saved;} x", "if i != 0 {return saved;} x"] {
        let (p, a, b, _) = pair(&src.replace("x +% 0", result));
        assert!(equivalent(&p, a, b, FullState).is_err());
    }
}

#[test]
fn nested_early_exits_do_not_resume_the_wrong_continuation() {
    let left = "if opaque(j) { return 7; } if j==1 {break;} score=0;";
    let right = "if opaque(j) { return 7; } if j==1 {break;} score=1;";
    let (p, a, b, better) = pair(&nested_score(left, right));
    prove(&p, a, b, Mode::Behavioral(better)).unwrap();
    // The opaque reply can always force the common early return.
    assert!(prove(&p, a, b, Mode::Strict(better)).is_err());
    let (p, a, b, better) = pair(&nested_score(left, &right.replace("return 7", "return 2")));
    assert!(prove(&p, a, b, Mode::Behavioral(better)).is_err());
}

#[test]
fn opaque_enum_branches_preserve_return_payloads_and_reject_lane_changes() {
    use makoto_core::equivalence::{prove as equivalent, Mode as EqMode};
    let head = r#"
        #[derive(Copy)]
        enum Event { Idle, Hit(u8) }
        fn next(i:u8) -> Event { Event::Idle }
    "#;
    let src =
        format!("{head}{}",nested_score(
        "match next(j) { Event::Idle => { score=0; }, Event::Hit(k) => { score=k; }, }",
        "match next(j) { Event::Hit(k) => { score=0u8 +% k; }, Event::Idle => { score=0; }, }"
    ));
    let (p, a, b, better) = pair(&src);
    prove(&p, a, b, Mode::Behavioral(better)).unwrap();
    for mode in [EqMode::Auto, EqMode::Loop, EqMode::ReturnValue] {
        let proof = equivalent(&p, a, b, mode).unwrap();
        assert_eq!(proof["max_loop_depth"], 2);
    }
    let (p, a, b, _) = pair(&src.replace("0u8 +% k", "1u8 +% k"));
    assert!(equivalent(&p, a, b, EqMode::Loop).is_err());
}

#[test]
fn repeated_visits_get_independent_answers_even_across_continue() {
    use makoto_core::equivalence::{prove as equivalent, Mode::Loop};
    let body = "let a=opaque(i); let b=opaque(j);
        if a { j+=1; continue; }
        if b { score=1; } else { score=2; }";
    let (p, x, y, _) = pair(&nested_score(body, &body.replace("score=2", "score=1u8+1")));
    let proof = equivalent(&p, x, y, Loop).unwrap();
    assert!(proof["matched_calls"].as_u64().unwrap() >= 2);
    // Both calls happen to return true. An opaque comparison must still
    // consider a false reply to the first and a true reply to the second.
    let (p, x, y, _) = pair(&nested_score(body, &body.replace("if b", "if a")));
    assert!(equivalent(&p, x, y, Loop).is_err());
}

#[test]
fn counted_visits_charge_the_helper_once_per_inner_iteration() {
    use makoto_core::refinement::{prove_with, Limits, Options, ResourceModel, Resources};
    let left = "let unused=opaque(j); score=0;";
    let src = fixed_score(left, &left.replace("score=0", "score=1"));
    let (p, a, b, better) = pair(&src);
    let check = |budget| {
        let options = Options {
            resources: Some(ResourceModel {
                target: "test".into(),
                statement: Resources {
                    nanoseconds: 1,
                    ..Default::default()
                },
                calls: [(
                    "main::opaque".into(),
                    Resources {
                        io_bytes: 7,
                        ..Default::default()
                    },
                )]
                .into(),
                limits: Limits {
                    io_bytes: Some(budget),
                    ..Default::default()
                },
            }),
            ..Default::default()
        };
        prove_with(&p, a, b, Mode::Strict(better), &options)
    };
    let proof = check(42).unwrap();
    assert_eq!(proof["matched_calls"], 6);
    assert_eq!(proof["candidate_maximum"]["io_bytes"], 42);
    assert!(check(41).is_err());
}
