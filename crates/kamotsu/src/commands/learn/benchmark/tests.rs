use super::*;
use makoto_core::{IntTy, Ty};
use makoto_front::{check_linked_package_as, LanguageProfile, Options};

#[test]
fn confirmation_pools_pairs_and_normalizes_each_calibration() {
    let trial = |repeats: usize, low: usize, high: usize| {
        let mut bytes = format!("{repeats} 17 1 2 ");
        for i in 0..PAIRS {
            let candidate = 10 * repeats;
            let ratio = if i < 9 { low } else { high };
            bytes.push_str(&format!("{} {candidate} ", candidate * ratio));
        }
        report(bytes.as_bytes(), 1).unwrap()
    };
    // Process medians are 1, 2, 3. The pooled ratios contain nine 1s,
    // nine 2s, nine 3s and twenty-one 4s, so the central pair is 3.
    let data = StateBench::summarize([trial(1, 1, 4), trial(4, 2, 4), trial(2, 3, 4)]);
    assert_eq!(data["median_run"], 1);
    assert_eq!(data["speedup"], 2.0);
    assert_eq!(data["pooled_speedup"], 3.0);
    assert_eq!(data["p05_ns"], 10.0);
}

#[test]
fn paired_speedup_is_the_median_of_ratios() {
    // The marginal medians have ratio 16/5. The paired median is (2+4)/2.
    let bytes = format!(
        "2 17 1 2 {}{}",
        "8 4 ".repeat(PAIRS / 2),
        "24 6 ".repeat(PAIRS / 2),
    );
    let data = report(bytes.as_bytes(), 2).unwrap();
    assert_eq!(data["teacher_ns"], 4.0);
    assert_eq!(data["candidate_ns"], 1.25);
    assert_eq!(data["speedup"], 3.0);
    assert_eq!(data["calls_per_batch"], 4);
    assert_eq!(data["paired_batch_ns"].as_array().unwrap().len(), PAIRS);
    assert_eq!(data["paired_batch_ns"][PAIRS - 1], json!([24, 6]));
    assert_eq!(data["clang"], "17.1.2");
}

#[test]
fn time_to_target_gives_each_input_equal_weight() {
    let row = |n, teacher, candidate| {
        format!(
            "{n} 17 1 2 {}\n",
            format!("{teacher} {candidate}\n").repeat(PAIRS)
        )
    };
    let data = row(8, 80, 16) + &row(1, 30, 16);
    let result = search_report(data.as_bytes(), 2).unwrap();
    assert_eq!(result["teacher_ns"], 20.0);
    assert_eq!(result["candidate_ns"], 9.0);
    assert_eq!(result["per_input"][0]["candidate_ns"], 2.0);
    assert_eq!(result["per_input"][1]["candidate_ns"], 16.0);
    assert!(search_report(data.as_bytes(), 1).is_err());
    assert!(search_report(data.trim_end().as_bytes(), 2).is_err());
}

#[test]
fn incomplete_or_invalid_timings_fail_closed() {
    let valid = format!("4 17 1 2 {}", "100 100 ".repeat(PAIRS));
    for bad in [
        valid.replacen('4', "0", 1),
        valid.replacen('4', "3", 1),
        valid.replacen('4', &CALL_LIMIT.to_string(), 1),
        valid.replacen("100 100", "0 100", 1),
        valid.replacen("100 100", "100 0", 1),
        valid.replacen("100", "NaN", 1),
        valid.replacen("100", "", 1),
        format!("{valid}100"),
    ] {
        assert!(report(bad.as_bytes(), 2).is_err());
    }
    assert!(report(valid.as_bytes(), 0).is_err());
}

#[test]
fn fixtures_use_typed_storage_and_check_capacity_before_compiling() {
    let src = br#"
        struct Node { value: i8, tail: Option<Box<Node>> }
        fn annotate(xs: &Vec<i8>, n: &Option<Box<Node>>) -> Option<usize> { None }
        fn main() {}
    "#;
    let p = check_linked_package_as(
        LanguageProfile::V0_2,
        &[("src/main.mkt", src)],
        &Options::default(),
        &[],
    )
    .unwrap()
    .program;
    let id = FnId(
        p.fns
            .iter()
            .position(|f| f.name.name == "annotate")
            .unwrap() as u32,
    );
    let f = p.func(id);
    let Ty::Option(t) = &f.locals[f.params[1].local.index()].ty else {
        unreachable!()
    };
    let Ty::Box(t) = &**t else { unreachable!() };
    let Ty::Struct(node) = **t else {
        unreachable!()
    };
    let sample = Value::int(-128, IntTy::I8);
    let item = Value::Struct(node, vec![sample.clone(), Value::Option(None)]);
    let mut rows = [Case {
        args: vec![
            Value::Vec(vec![], 0),
            Value::Option(Some(Box::new(Value::Box(Box::new(item))))),
        ],
        expected_teacher: Value::Option(None),
        expected_target: Value::Option(Some(Box::new(Value::int(2, IntTy::Usize)))),
    }];
    let source = fixture::generate(&p, id, id, &rows).unwrap();
    assert!(source.contains("[1] = {0};")); // empty vector has valid backing storage
    assert!(source.contains("UINT64_C(128),NULL"));
    assert!(source.contains("&learn_box"));
    assert!(source.contains("{1,UINT64_C(2)}"));
    assert!(!source.contains("annotate"));
    rows[0].args[0] = Value::Vec(vec![sample], 0);
    assert!(fixture::generate(&p, id, id, &rows)
        .unwrap_err()
        .contains("capacity"));
}

#[cfg(any(target_os = "macos", target_os = "linux"))]
#[test]
fn native_recalibrates_after_preemption_and_sub_tick_samples() {
    // Pretend the first pair took a millisecond, then return to a fast
    // clock. Insert a zero partway through measurement at two repeats.
    let fixture = format!(
        r#"
#include <time.h>
#define LEARN_ROWS 1
#define LEARN_CALL_LIMIT {CALL_LIMIT}
#define LEARN_PAIRS {PAIRS}
#define LEARN_WARMUPS {WARMUP_PAIRS}
static int learn_inputs[1], learn_results[1], learn_expected[2][1];
#define LEARN_TEACHER(i) learn_inputs[i]
#define LEARN_CANDIDATE(i) learn_inputs[i]
#define learn_equal(a,b) ((a) == (b))
static int fake_clock(struct timespec *t) {{
    static int calls;
    static long now;
    int pair = calls++ / 4;
    if (pair != 4 + LEARN_WARMUPS + 2) now += (pair == 1 ? 1 : 1000000);
    t->tv_sec = 0;
    t->tv_nsec = now;
    return 0;
}}
#define clock_gettime(id,t) fake_clock(t)
"#
    );
    let runner = include_str!("runner.c");
    let data = run_benchmark(fixture.clone() + runner, 1).unwrap();
    assert_eq!(data["repeats"], 4);
    assert_eq!(data["paired_batch_ns"].as_array().unwrap().len(), PAIRS);

    let stopped = fixture.replace("fake_clock(t)", "((t)->tv_sec = (t)->tv_nsec = 0)");
    assert!(run_benchmark(stopped + runner, 1)
        .unwrap_err()
        .contains("native timer did not advance at the batch limit"));
}

#[cfg(any(target_os = "macos", target_os = "linux"))]
#[test]
fn native_checks_each_implementation_against_its_own_expected_results() {
    let dir = WorkDir::create(&std::env::temp_dir()).unwrap();
    let root = dir.path();
    std::fs::create_dir(root.join("src")).unwrap();
    std::fs::write(
        root.join("Kamotsu.toml"),
        r#"[package]
name = "timing"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"
"#,
    )
    .unwrap();
    std::fs::write(
        root.join("src/main.mkt"),
        r#"
fn first(xs: &Vec<i8>) -> i8 { if xs.len() == 0 { 0 } else { xs[0] } }
fn fast(xs: &Vec<i8>) -> i8 { 0 }
fn main() {}
"#,
    )
    .unwrap();
    let reporter = crate::Reporter::silent();
    let ctx = crate::commands::Ctx::new(root.to_owned(), &reporter);
    let pkg = ctx.load().unwrap();
    let verified = crate::compiler::check(&ctx, &pkg).unwrap();
    let p = verified.program();
    let id = |name| FnId(p.fns.iter().position(|f| f.name.name == name).unwrap() as u32);
    let zero = Value::int(0, IntTy::I8);
    let signed = Value::int(-7, IntTy::I8);
    let mut cases = [
        Case {
            args: vec![Value::Vec(vec![], 0)],
            expected_teacher: zero.clone(),
            expected_target: zero.clone(),
        },
        Case {
            args: vec![Value::Vec(vec![signed.clone()], 3)],
            expected_teacher: signed.clone(),
            expected_target: zero,
        },
    ];
    let good = measure(p, id("first"), id("fast"), &cases, false).unwrap();
    for key in ["teacher_ns", "candidate_ns", "speedup"] {
        let x = good[key].as_f64().unwrap();
        assert!(x.is_finite() && x > 0.0);
    }
    cases[1].expected_target = signed;
    let error = measure(p, id("first"), id("fast"), &cases, false).unwrap_err();
    assert!(
        error.contains("candidate disagrees with interpreter at benchmark row 1"),
        "{error}"
    );
}

#[cfg(any(target_os = "macos", target_os = "linux"))]
#[test]
fn native_per_input_checks_wide_words_and_releases_big_integers() {
    use num_bigint::BigInt;

    let dir = WorkDir::create(&std::env::temp_dir()).unwrap();
    let root = dir.path();
    std::fs::create_dir(root.join("src")).unwrap();
    std::fs::write(
        root.join("Kamotsu.toml"),
        r#"[package]
name = "wide_timing"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"
"#,
    )
    .unwrap();
    std::fs::write(
        root.join("src/main.mkt"),
        r#"#[derive(Copy)]
struct U256 { hi: u128, lo: u128 }
fn words(x: u64, y: u128, z: i128, v: U256) -> U256 {
    if x == 18446744073709551615 && z < 0 {
        U256 { hi: v.hi +% y, lo: v.lo +% 1 }
    } else { v }
}
fn less(x: BigInt) -> BigInt { x - 1 }
fn more(x: BigUint) -> BigUint { x + 1 }
fn main() {}
"#,
    )
    .unwrap();
    let reporter = crate::Reporter::silent();
    let ctx = crate::commands::Ctx::new(root.to_owned(), &reporter);
    let pkg = ctx.load().unwrap();
    let verified = crate::compiler::check(&ctx, &pkg).unwrap();
    let p = verified.program();
    let id = |name| FnId(p.fns.iter().position(|f| f.name.name == name).unwrap() as u32);
    let words = id("words");
    let Ty::Struct(u256) = p.func(words).ret else {
        unreachable!()
    };
    let wide = |x: u128| Value::int_big(x.into(), IntTy::U128);
    let pair = |hi, lo| Value::Struct(u256, vec![wide(hi), wide(lo)]);
    let mut cases = [Case {
        args: vec![
            Value::int(i128::from(u64::MAX), IntTy::U64),
            wide(u128::MAX),
            Value::int(i128::MIN, IntTy::I128),
            pair(0, 1 << 127),
        ],
        expected_teacher: pair(u128::MAX, (1 << 127) + 1),
        expected_target: pair(u128::MAX, (1 << 127) + 1),
    }];
    measure(p, words, words, &cases, true).unwrap();
    for wrong in [pair(u128::MAX, 1), pair((1 << 127) - 1, (1 << 127) + 1)] {
        cases[0].expected_target = wrong;
        assert!(measure(p, words, words, &cases, true)
            .unwrap_err()
            .contains("candidate disagrees with interpreter at benchmark row 0"));
    }
    cases[0].args[1] = Value::int_big(BigInt::from(1) << 128, IntTy::U128);
    assert!(fixture::generate(p, words, words, &cases).is_err());

    // Each call crosses the inline boundary or adds to an existing
    // magnitude. There must be exactly one live result at a time.
    let tracking = r#"
#include <stdlib.h>
static size_t outstanding, allocations;
static void *track_calloc(size_t n, size_t size) {
    void *p = calloc(n, size);
    if (p && ++outstanding != 1) abort();
    ++allocations;
    return p;
}
static void track_free(void *p) {
    if (p && !outstanding--) abort();
    free(p);
}
__attribute__((destructor)) static void verify_frees(void) {
    if (outstanding || !allocations) abort();
}
#define calloc track_calloc
#define free track_free
"#;
    let library =
        makoto_cgen::emit_library(p, makoto_cgen::Mode::Release, &Default::default(), false)
            .unwrap();
    for unsigned in [false, true] {
        let f = id(if unsigned { "more" } else { "less" });
        let big = |x| Value::BigInt(Box::new(x), unsigned);
        let sign = if unsigned { 1i32 } else { -1 };
        let high = BigInt::from(sign) << 350u32;
        let edge = if unsigned { i64::MAX } else { i64::MIN };
        let mut cases = [BigInt::from(edge), &high + 3].map(|x| Case {
            args: vec![big(x.clone())],
            expected_teacher: big(&x + sign),
            expected_target: big(x + sign),
        });
        let timed = |cases: &[Case]| {
            let table = fixture::generate(p, f, f, cases)?;
            let source = tracking.to_owned()
                + &library
                + &table
                + "\n#define LEARN_PER_INPUT\n"
                + include_str!("runner.c");
            search_report(&run_source(&source, &[])?, cases.len())
        };
        let report = timed(&cases).unwrap();
        assert_eq!(report["per_input"].as_array().unwrap().len(), 2);
        cases[1].expected_target = big(high * 2 + 3 + sign);
        let error = timed(&cases).unwrap_err();
        assert!(error.contains("candidate disagrees with interpreter at benchmark row 1"));
        // A leak on mismatch would abort in verify_frees during exit.
        assert!(error.contains("exit status: 3"), "{error}");
        if unsigned {
            cases[0].args[0] = big((-1).into());
            assert!(fixture::generate(p, f, f, &cases).is_err());
        }
    }
}

#[cfg(any(target_os = "macos", target_os = "linux"))]
#[test]
fn native_vector_results_check_live_bytes_and_release_every_pass() {
    let dir = WorkDir::create(&std::env::temp_dir()).unwrap();
    let root = dir.path();
    std::fs::create_dir(root.join("src")).unwrap();
    std::fs::write(
        root.join("Kamotsu.toml"),
        r#"[package]
name = "vector_timing"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"
[capabilities]
alloc = true
"#,
    )
    .unwrap();
    std::fs::write(
        root.join("src/main.mkt"),
        r#"fn bytes(x: u8) -> Vec<u8>
    uses alloc
{
    let mut v: Vec<u8> = vec_new();
    if x > 0 {
        let ready = vec_try_reserve(&mut v, 1);
        if ready { vec_push(&mut v, x); }
    }
    v
}
fn rows(x: u8) -> Result<Vec<[u8; 2]>, AllocError>
    uses alloc
{
    let mut v: Vec<[u8; 2]> = vec_new();
    if x == 255 { return Err(AllocError); }
    let ready = vec_try_reserve(&mut v, 1);
    if !ready { return Err(AllocError); }
    if x > 0 { vec_push(&mut v, [x, 3]); }
    Ok(v)
}
fn main() {}
"#,
    )
    .unwrap();
    let reporter = crate::Reporter::silent();
    let ctx = crate::commands::Ctx::new(root.to_owned(), &reporter);
    let pkg = ctx.load().unwrap();
    let checked = crate::compiler::check(&ctx, &pkg).unwrap();
    let p = checked.program();
    let id = |name| FnId(p.fns.iter().position(|f| f.name.name == name).unwrap() as u32);
    let byte = |x| Value::int(x, IntTy::U8);
    let case = |x, expected: Value| Case {
        args: vec![byte(x)],
        expected_teacher: expected.clone(),
        expected_target: expected,
    };
    let mut plain = [
        case(0, Value::Vec(vec![], 0)),
        case(7, Value::Vec(vec![byte(7)], 4)),
    ];
    let bytes = id("bytes");
    measure(p, bytes, bytes, &plain, false).unwrap();
    plain[1].expected_teacher = Value::Vec(vec![], 0);
    assert!(measure(p, bytes, bytes, &plain, false)
        .unwrap_err()
        .contains("teacher disagrees with interpreter at benchmark row 1"));

    // Interpose on the generated library's allocator, including empty
    // vectors with spare capacity. Check successful and rejected runs.
    let tracking = r#"
#include <stdlib.h>
static size_t outstanding, allocations;
static void *track_realloc(void *p, size_t n) {
    int fresh = p == NULL;
    void *q = realloc(p, n);
    if (fresh && q) {
        ++allocations;
        if (++outstanding > 2) abort();
    }
    return q;
}
static void track_free(void *p) {
    if (p && !outstanding--) abort();
    free(p);
}
__attribute__((destructor)) static void verify_frees(void) {
    if (outstanding || !allocations) abort();
}
#define realloc track_realloc
#define free track_free
"#;
    let library =
        makoto_cgen::emit_library(p, makoto_cgen::Mode::Release, &Default::default(), false)
            .unwrap();
    let rows = id("rows");
    let Ty::Enum(tag) = p.func(rows).ret else {
        unreachable!()
    };
    let ok = |xs| Value::Variant(tag, 0, vec![Value::Vec(xs, 2)]);
    let row = |x| Value::Array(vec![byte(7), byte(x)]);
    let mut cases = [case(0, ok(vec![])), case(7, ok(vec![row(3)]))];
    let timed = |cases: &[Case]| {
        let table = fixture::generate(p, rows, rows, cases).unwrap();
        run_benchmark(
            tracking.to_owned() + &library + &table + include_str!("runner.c"),
            cases.len(),
        )
    };
    timed(&cases).unwrap();
    cases[1].expected_target = ok(vec![row(9)]);
    assert!(timed(&cases)
        .unwrap_err()
        .contains("candidate disagrees with interpreter at benchmark row 1"));
    // Err has no live vector. Do not read an inactive union member,
    // even when releasing partially successful batches after a mismatch.
    cases[1] = case(255, ok(vec![]));
    assert!(timed(&cases)
        .unwrap_err()
        .contains("teacher disagrees with interpreter at benchmark row 1"));
}

#[cfg(any(target_os = "macos", target_os = "linux"))]
#[test]
fn native_transitions_reset_and_check_payloads_and_both_mutable_arguments() {
    let dir = WorkDir::create(&std::env::temp_dir()).unwrap();
    let root = dir.path();
    std::fs::create_dir(root.join("src")).unwrap();
    std::fs::write(
        root.join("Kamotsu.toml"),
        r#"[package]
name = "state_timing"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"
[library]
modules = ["step"]
"#,
    )
    .unwrap();
    std::fs::write(
        root.join("src/step.spec.mkt"),
        r#"#[derive(Copy)]
pub struct State { saved: Option<[u8; 2]> }
#[derive(Copy)]
pub enum Event { Idle, Done(bool, [u8; 2]), Miss }
pub fn apply(s: &mut State, go: bool, slots: &mut [u8; 2]) -> Event
    ensures !go ==> result == Event::Idle;
example apply(State { saved: None } => State { saved: None }, false, [1,2] => [1,2]) == Event::Idle;
example apply(State { saved: None } => State { saved: None }, false, [1,2] => [1,2]) != Event::Miss;
"#,
    )
    .unwrap();
    std::fs::write(
        root.join("src/step.mkt"),
        r#"pub fn apply(s: &mut State, go: bool, slots: &mut [u8; 2]) -> Event {
    if !go { return Event::Idle; }
    s.saved = Some(slots);
    slots[1] = slots[1] +% 1;
    Event::Done(go, slots)
}
"#,
    )
    .unwrap();
    let reporter = crate::Reporter::silent();
    let ctx = crate::commands::Ctx::new(root.to_owned(), &reporter);
    let pkg = ctx.load().unwrap();
    let checked = crate::compiler::check(&ctx, &pkg).unwrap();
    let p = checked.program();
    let id = FnId(p.fns.iter().position(|f| f.name.name == "apply").unwrap() as u32);
    let f = p.func(id);
    let Ty::Struct(state) = f.locals[f.params[0].local.index()].ty else {
        unreachable!()
    };
    let Ty::Enum(event) = f.ret else {
        unreachable!()
    };
    let slots = |x| Value::Array(vec![Value::int(1, IntTy::U8), Value::int(x, IntTy::U8)]);
    let record =
        |x: Option<i128>| Value::Struct(state, vec![Value::Option(x.map(|v| Box::new(slots(v))))]);
    let done = |x| Value::Variant(event, 1, vec![Value::Bool(true), slots(x)]);
    let mut cases = [
        StateCase {
            args: vec![record(None), Value::Bool(false), slots(2)],
            expected: Value::Enum(event, 0),
            referents: vec![Some(record(None)), None, Some(slots(2))],
        },
        StateCase {
            args: vec![record(None), Value::Bool(true), slots(2)],
            expected: done(3),
            referents: vec![Some(record(Some(2))), None, Some(slots(3))],
        },
    ];
    let library = makoto_cgen::emit_library(
        p,
        makoto_cgen::Mode::Release,
        &["step".to_owned()].into(),
        false,
    )
    .unwrap();
    let timed = |cases: &[StateCase]| {
        let table = fixture::generate_state(p, id, id, cases)?;
        run_benchmark(
            library.clone() + &table + include_str!("runner.c"),
            cases.len(),
        )
    };
    // Missing resets would increment the second slot twice, even on warmup.
    timed(&cases).unwrap();
    // Also exercise the separate ABI caller. Its replicated inputs must
    // start fresh, and every output and active mutable payload is checked.
    let external = |cases: &[StateCase]| {
        let mut bench =
            StateBench::compile(p, id, id, &["step".to_owned()].into(), &[cases], false)?;
        bench.setup(None)?;
        bench.measure(&bench)
    };
    let data = external(&cases).unwrap();
    assert_eq!(data["measurement"], "external-abi");
    assert_eq!(data["rows"], 2);
    assert_eq!(data["runs"].as_array().unwrap().len(), 3);
    assert!(data["calls_per_batch"].as_u64().unwrap() > 2);
    let mismatch = |cases: &[StateCase]| {
        for error in [timed(cases).unwrap_err(), external(cases).unwrap_err()] {
            assert!(
                error.contains("disagrees with interpreter at benchmark row 1"),
                "{error}"
            );
        }
    };
    cases[1].expected = done(4);
    mismatch(&cases);
    cases[1].expected = done(3);
    cases[1].referents[0] = Some(record(Some(3)));
    mismatch(&cases);
    cases[1].referents[0] = Some(record(Some(2)));
    cases[1].referents[2] = Some(slots(2));
    mismatch(&cases);
    cases[1].referents[2] = None;
    assert!(timed(&cases)
        .unwrap_err()
        .contains("post-state for argument 2"));
}
