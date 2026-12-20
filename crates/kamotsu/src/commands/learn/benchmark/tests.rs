use super::*;
use makoto_core::{IntTy, Ty};
use makoto_front::{check_linked_package_as, LanguageProfile, Options};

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
    let good = measure(p, id("first"), id("fast"), &cases).unwrap();
    for key in ["teacher_ns", "candidate_ns", "speedup"] {
        let x = good[key].as_f64().unwrap();
        assert!(x.is_finite() && x > 0.0);
    }
    cases[1].expected_target = signed;
    let error = measure(p, id("first"), id("fast"), &cases).unwrap_err();
    assert!(
        error.contains("candidate disagrees with interpreter at benchmark row 1"),
        "{error}"
    );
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
    measure(p, bytes, bytes, &plain).unwrap();
    plain[1].expected_teacher = Value::Vec(vec![], 0);
    assert!(measure(p, bytes, bytes, &plain)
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
