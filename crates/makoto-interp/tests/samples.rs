//! The shared samples, end to end: output bytes, exit status, tests, examples, contracts.

use makoto_core::*;
use makoto_interp::*;
use makoto_validate::build::find_fn;
use makoto_validate::samples;

fn entry(p: &Program) -> (EntryRun, Vec<u8>) {
    let mut sink = Vec::new();
    let r = Interpreter::new(p).unwrap().run_entry(&mut sink).unwrap();
    (r, sink)
}

#[track_caller]
fn assert_clean(run: &Run) {
    assert!(run.contracts_ok(), "violations: {:#?}\ndomain: {:#?}", run.violations, run.domain_violations);
    assert!(run.unknown.is_empty(), "unknown: {:#?}", run.unknown);
}

#[test]
fn binary_search_main() {
    let p = samples::binary_search();
    let (r, sink) = entry(&p);
    assert_eq!(sink, b"3\nnone\n0\n5\nnone\n");
    assert_eq!(r.run.output, sink);
    assert_eq!(r.exit_status, Some(0));
    assert_clean(&r.run);
    // requires (sorted), ensures, three invariants at entry and on every back edge, the
    // measure on every back edge: all checked and all hold.
    assert!(r.run.stats.held > 40, "{:?}", r.run.stats);
}

#[test]
fn transfer_main() {
    let (r, sink) = entry(&samples::transfer());
    assert_eq!(sink, b"true\n70\n35\nfalse\n70\n35\nfalse\n70\n18446744073709551614\n");
    assert_eq!(r.exit_status, Some(0));
    assert_clean(&r.run);
}

#[test]
fn faults_main() {
    let (r, sink) = entry(&samples::faults());
    assert_eq!(sink, samples::FAULTS_OUTPUT);
    assert_eq!(r.exit_status, Some(0));
    assert_clean(&r.run);
}

#[test]
fn factorial_main() {
    let (r, sink) = entry(&samples::factorial());
    assert_eq!(sink, b"1\n120\n2432902008176640000\n");
    assert_clean(&r.run);
    // Every recursive call's descent was checked.
    assert!(r.run.stats.held >= 25);
}

#[test]
fn aggregates_main_and_exit_status() {
    let (r, sink) = entry(&samples::aggregates());
    assert_eq!(sink, samples::AGGREGATES_OUTPUT);
    assert_eq!(r.exit_status, Some(200));
    assert_clean(&r.run);
}

#[test]
fn sample_tests_pass() {
    for (name, p) in samples::all() {
        let mut sink = Vec::new();
        let report = Interpreter::new(&p).unwrap().run_tests(&mut sink).unwrap();
        assert!(report.constants.ok());
        for t in &report.tests {
            assert!(t.passed(), "{name}: test {} failed: {:#?}", t.name, t.run);
        }
    }
    let p = samples::transfer();
    let report = Interpreter::new(&p).unwrap().run_tests(&mut Vec::new()).unwrap();
    assert_eq!(report.tests.len(), 1);
    assert_eq!(report.tests[0].run.stats.held, 2 + 4, "two asserts and four ensures");
}

#[test]
fn sample_examples_pass() {
    for (name, p) in [("binary_search", samples::binary_search()), ("transfer", samples::transfer())] {
        let report = Interpreter::new(&p).unwrap().run_examples(&mut Vec::new()).unwrap();
        assert_eq!(report.examples.len(), p.examples.len());
        for e in &report.examples {
            assert!(e.passed(), "{name}: {} failed: {:#?}", e.name, e);
        }
    }
    let p = samples::binary_search();
    let report = Interpreter::new(&p).unwrap().run_examples(&mut Vec::new()).unwrap();
    // [1,3,5] searched for 3: the actual outcome is the stated Some(1).
    assert_eq!(report.examples[0].stated_outcome_matches, Some(true));
    assert_eq!(report.examples[0].checks.len(), 3);
    assert_eq!(report.examples[0].checks[2].id.to_string(), "main::@example1#d.example.3");
    // The negative example: the contract forbids Some(0) for 4.
    assert_eq!(report.examples[1].checks[2].verdict, Verdict::Holds);
}

#[test]
fn run_function_reports_final_referents() {
    let p = samples::transfer();
    let f = find_fn(&p, "main", "transfer").unwrap();
    let interp = Interpreter::new(&p).unwrap();
    let u = |v: i128| Value::Int(v, IntTy::U64);
    let run = interp.run_function(f, &[u(10), u(20), u(3)], &[], &mut Vec::new()).unwrap();
    assert_eq!(run.outcome, Outcome::Returned(Value::Bool(true)));
    assert_eq!(run.referents, vec![Some(u(7)), Some(u(23)), None]);
    assert_clean(&run);
    let run = interp.run_function(f, &[u(1), u(20), u(3)], &[], &mut Vec::new()).unwrap();
    assert_eq!(run.outcome, Outcome::Returned(Value::Bool(false)));
    assert_eq!(run.referents, vec![Some(u(1)), Some(u(20)), None]);
    // Wrong arguments are a harness error, not an execution.
    assert!(matches!(interp.run_function(f, &[u(1)], &[], &mut Vec::new()), Err(Error::BadArguments(_))));
    assert!(matches!(
        interp.run_function(f, &[u(1), u(2), Value::Int(3, IntTy::U32)], &[], &mut Vec::new()),
        Err(Error::BadArguments(_))
    ));
}

#[test]
fn binary_search_agrees_with_linear_search() {
    let p = samples::binary_search();
    let f = find_fn(&p, "main", "binary_search").unwrap();
    let interp = Interpreter::new(&p).unwrap();
    let data: Vec<i128> = vec![1, 1, 2, 4, 4, 4, 9, 12, 12, 40];
    let arr = Value::Array(data.iter().map(|v| Value::Int(*v, IntTy::U32)).collect());
    let inputs: Vec<(Vec<Value>, Vec<SpecValue>)> =
        (0..45).map(|t| (vec![arr.clone(), Value::Int(t, IntTy::U32)], vec![])).collect();
    let runs = interp.run_function_batch(f, &inputs).unwrap();
    for (t, run) in runs.iter().enumerate() {
        assert_clean(run);
        match &run.outcome {
            Outcome::Returned(Value::Option(Some(k))) => match **k {
                Value::Int(k, IntTy::Usize) => assert_eq!(data[k as usize], t as i128),
                ref other => panic!("{other:?}"),
            },
            Outcome::Returned(Value::Option(None)) => assert!(!data.contains(&(t as i128))),
            other => panic!("{other:?}"),
        }
    }
}

#[test]
fn unsorted_input_violates_the_precondition_at_entry() {
    let p = samples::binary_search();
    let f = find_fn(&p, "main", "binary_search").unwrap();
    let arr = Value::Array([5, 1].iter().map(|v| Value::Int(*v, IntTy::U32)).collect());
    let run = Interpreter::new(&p).unwrap().run_function(f, &[arr, Value::Int(1, IntTy::U32)], &[], &mut Vec::new()).unwrap();
    assert_eq!(run.violations.len(), 1, "{:#?}", run.violations);
    assert_eq!(run.violations[0].id.to_string(), "main::binary_search#entry.precondition.1");
}
