use super::*;
use makoto_interp::{Error, Limits, Outcome, ResourceLimit, Verdict};

#[test]
fn capped_reports_keep_failure_totals_and_never_turn_errors_into_success() {
    let output = accept(
        r#"
        fn main()->u8 {
            assume false;
            assert false;
            assert false;
            assert 1 / 0 == 0;
            assert forall |x:int| x == x;
            ghost let bad=2 / 0;
            assert bad == 0;
            9
        }
    "#,
    );
    for max_records in [0, 1, 8] {
        let result = Interpreter::new(&output.program)
            .unwrap()
            .with_limits(Limits { max_records, ..Limits::default() })
            .run_entry(&mut io::sink())
            .unwrap();
        assert_eq!(result.exit_status, Some(9));
        let run = result.run;
        assert!(!run.contracts_ok());
        assert_eq!((run.stats.failed, run.stats.ill_defined, run.stats.unknown), (2, 2, 2));
        let kept = max_records.min(2);
        assert_eq!(run.domain_violations.len(), kept);
        assert_eq!(run.violations.len(), kept);
        assert_eq!(run.unknown.len(), kept);
        assert_eq!(run.dropped_records, 3 * (2 - kept) as u64);
        if kept == 2 {
            assert!(run.domain_violations[0].check.is_some());
            assert!(run.domain_violations[1].check.is_none());
        }
    }
}

#[test]
fn ghost_control_flow_reports_undecidable_guards_without_running_either_arm() {
    let output = accept(
        r#"
        lemma consume(x:int) requires x>=0 {}
        fn observe(ghost x:int) { assert x==x; }
        fn main()->u8 {
            ghost let unknown=forall |x:int| x==x;
            assert true by {
                if unknown { assert false; } else { assert false; }
                match unknown { true => { assert false; }, false => { assert false; } }
                if 1/0==0 { assert false; }
                match 1/0 { _ => { assert false; } }
                consume(1/0);
            };
            observe(1/0);
            17
        }
    "#,
    );
    for checking in [true, false] {
        let result = Interpreter::new(&output.program)
            .unwrap()
            .with_contract_checking(checking)
            .run_entry(&mut io::sink())
            .unwrap();
        assert_eq!(result.exit_status, Some(17));
        assert_eq!(result.run.stats.failed, 0);
        assert_eq!(result.run.stats.unexplored_ghost_branches, if checking { 2 } else { 0 });
        assert_eq!(result.run.domain_violations.len(), if checking { 4 } else { 0 });
        assert_eq!(result.run.contracts_ok(), !checking);
    }
}

#[test]
fn ill_defined_examples_are_not_executed_and_unknown_examples_remain_distinct() {
    let output = accept(
        r#"
        fn identity(x:u8)->u8 requires x<=10 ensures result==x { x }
        example identity(1)==1;
        example identity((1/0) as u8)==1;
        example identity(1)==((1/0) as u8);
        fn main(){}
    "#,
    );
    let interpreter = Interpreter::new(&output.program).unwrap();
    let reports = interpreter.run_examples(&mut io::sink()).unwrap().examples;
    assert!(reports[0].passed());
    for report in &reports[1..] {
        assert!(report.inputs.is_empty() && report.run.is_none() && !report.passed());
        assert_eq!(report.checks.len(), 3);
        assert_eq!(report.domain_violations.len(), 3);
        for (i, c) in report.checks.iter().enumerate() {
            assert_eq!(c.id.ordinal, i as u32 + 1);
            assert!(matches!(c.verdict, Verdict::IllDefined(_)));
        }
    }
    let limited = interpreter.with_limits(Limits { max_spec_steps: 0, ..Limits::default() });
    for report in limited.run_examples(&mut io::sink()).unwrap().examples {
        assert!(report.domain_violations.is_empty() && report.run.is_none() && !report.passed());
        assert!(report.checks.iter().all(|c| matches!(c.verdict, Verdict::Unknown(_))));
    }
}

#[test]
fn proof_quantification_checks_failures_bounds_and_unknown_guards() {
    let out = accept(
        r#"
        fn main() {
            assert forall |i in 0..3| i<2 by {};
            assert forall |i:int| i==i by {};
            assert forall |i in 0..2| (forall |x:int| x==x) ==> i==0 by {};
            assert forall |i in (1/0)..2| i==i by {};
            assert forall |i in 0..(1/0)| i==i by {};
            assert forall |i in 0..2| 1/i==0 by {};
        }
    "#,
    );
    let run = Interpreter::new(&out.program).unwrap().run_entry(&mut io::sink()).unwrap().run;
    assert_eq!((run.stats.failed, run.stats.unknown, run.stats.ill_defined), (1, 2, 3));
}

#[test]
fn input_retries_interruption_and_propagates_read_errors_before_the_call_returns() {
    struct Input {
        attempts: u8,
        fail: bool,
    }
    impl io::Read for Input {
        fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
            self.attempts += 1;
            match self.attempts {
                1 => Err(io::ErrorKind::Interrupted.into()),
                2 if self.fail => Err(io::ErrorKind::BrokenPipe.into()),
                2 => {
                    buf[0] = 255;
                    Ok(1)
                }
                _ => panic!("unexpected read"),
            }
        }
    }
    let output = accept(
        r#"
        fn main()->u8 uses io {
            let mut buf=[42u8,81];
            let status=os_wipe(&mut buf);
            assert status==0 && buf[0]==0 && buf[1]==0;
            match read_byte() { Some(n)=>n, None=>0 }
        }
    "#,
    );
    let interpreter = Interpreter::new(&output.program).unwrap();
    for fail in [true, false] {
        let mut input = Input { attempts: 0, fail };
        let result = interpreter.run_entry_with_io(&mut input, &mut io::sink());
        assert_eq!(input.attempts, 2);
        if fail {
            assert!(
                matches!(result,Err(Error::Io(e)) if e.kind()==io::ErrorKind::BrokenPipe && e.to_string().contains("read_byte"))
            );
        } else {
            let run = result.unwrap();
            assert!(run.run.contracts_ok());
            assert_eq!(run.exit_status, Some(255));
        }
    }
}

#[test]
fn recursive_call_depth_has_an_exact_boundary() {
    let output = accept(
        r#"
        fn down(n:u8)->u8 decreases n { if n==0 { 7 } else { down(n-1) } }
        fn main()->u8 { down(2) }
    "#,
    );
    for max_call_depth in [3, 4] {
        let result = Interpreter::new(&output.program)
            .unwrap()
            .with_limits(Limits { max_call_depth, ..Limits::default() })
            .run_entry(&mut io::sink())
            .unwrap();
        if max_call_depth == 3 {
            assert_eq!(result.run.outcome, Outcome::ResourceLimit(ResourceLimit::CallDepth(3)));
        } else {
            assert_eq!(result.exit_status, Some(7));
        }
    }
}
