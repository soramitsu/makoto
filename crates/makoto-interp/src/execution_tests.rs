//! Compare the streaming entry point with the captured result, including failures.
use super::*;
use makoto_validate::{build::find_fn, samples};
use std::io;

#[test]
fn streaming_and_buffered_runs_agree_at_the_exact_output_limit() {
    for (name, program) in samples::all() {
        let (expected, status): (&[u8], u8) = match name {
            "binary_search" => (b"3\nnone\n0\n5\nnone\n", 0),
            "transfer" => (
                b"true\n70\n35\nfalse\n70\n35\nfalse\n70\n18446744073709551614\n",
                0,
            ),
            "factorial" => (b"1\n120\n2432902008176640000\n", 0),
            "faults" => (samples::FAULTS_OUTPUT, 0),
            "aggregates" => (samples::AGGREGATES_OUTPUT, 200),
            other => panic!("missing output oracle for {other}"),
        };
        // Every sample ends with a one-byte newline. With one byte less budget
        // the last write must fail before either sink observes it.
        for limit in [expected.len(), expected.len() - 1] {
            let interpreter = Interpreter::new(&program).unwrap().with_limits(Limits {
                max_output_bytes: limit as u64,
                ..Limits::default()
            });
            let mut stream = Vec::new();
            let live = interpreter
                .run_entry_with_io(&mut io::empty(), &mut stream)
                .unwrap();
            let mut buffered = Vec::new();
            let replay = interpreter.run_entry(&mut buffered).unwrap();
            assert_eq!(live, replay, "{name}");
            assert_eq!(stream, buffered);
            assert_eq!(stream, live.run.output);
            assert_eq!(stream, expected[..limit], "{name}");
            assert!(live.run.contracts_ok());
            if limit == expected.len() {
                assert_eq!(live.exit_status, Some(status));
            } else {
                assert_eq!(live.exit_status, None);
                assert_eq!(
                    live.run.outcome,
                    Outcome::ResourceLimit(ResourceLimit::Output(limit as u64))
                );
            }
        }
    }
}

#[test]
fn a_failed_stream_keeps_only_the_transmitted_prefix_and_allows_a_fresh_run() {
    let program = samples::aggregates();
    let interpreter = Interpreter::new(&program).unwrap();
    let mut prefix = [0; 2];
    let error = interpreter
        .run_entry_with_io(&mut io::empty(), &mut &mut prefix[..])
        .unwrap_err();
    assert!(matches!(error, Error::Io(e) if e.kind() == io::ErrorKind::WriteZero));
    assert_eq!(prefix, *b"1 ");
    let next = interpreter
        .run_entry_with_io(&mut io::empty(), &mut Vec::new())
        .unwrap();
    assert_eq!(next.run.output, samples::AGGREGATES_OUTPUT);
    assert_eq!(next.exit_status, Some(200));
}

#[test]
fn batch_validation_precedes_execution_and_each_call_has_a_fresh_frame() {
    let mut program = samples::faults();
    let store = find_fn(&program, "main", "store_u32").unwrap();
    let site = Span::new(makoto_base::FileId(0), 8, 14);
    program.fns[store.index()].body.as_mut().unwrap()[0].span = site;
    let interpreter = Interpreter::new(&program).unwrap().with_coverage();
    let word = |n| Value::Int(n, IntTy::U32);
    let args = |i, v| {
        (
            vec![
                Value::Array(vec![word(9)]),
                Value::Int(i, IntTy::Usize),
                word(v),
            ],
            vec![],
        )
    };
    let mut bad = args(0, 1);
    bad.0[0] = Value::Array(vec![Value::Bool(true)]);
    assert!(matches!(
        interpreter.run_function_batch(store, &[args(0, 7), bad]),
        Err(Error::BadArguments(_))
    ));
    assert!(interpreter
        .coverage()
        .unwrap()
        .spans()
        .any(|row| row == (site, false)));
    let runs = interpreter
        .run_function_batch(store, &[args(0, 7), args(1, 6), args(0, 5)])
        .unwrap();
    assert!(interpreter
        .coverage()
        .unwrap()
        .spans()
        .any(|row| row == (site, true)));
    assert_eq!(
        runs[0].referents,
        [Some(Value::Array(vec![word(7)])), None, None]
    );
    let Outcome::Fault(fault) = &runs[1].outcome else {
        panic!("missing bounds fault")
    };
    assert_eq!(fault.id(), "main::store_u32#s0.bounds.1");
    assert_eq!(
        runs[2].referents,
        [Some(Value::Array(vec![word(5)])), None, None]
    );
    assert!(matches!(
        interpreter.run_function_batch(FnId(u32::MAX), &[args(0, 1)]),
        Err(Error::NoSuchFunction(_))
    ));
}

#[test]
fn wrapping_cast_and_negation_differ_at_signed_boundaries() {
    let value = Value::Int(-128, IntTy::I8);
    for ((program, f), expected) in [
        (samples::unary_op(UnOp::Neg, IntTy::I8), None),
        (samples::cast_op(IntTy::I8, IntTy::U8, false), None),
        (
            samples::cast_op(IntTy::I8, IntTy::U8, true),
            Some(Value::Int(128, IntTy::U8)),
        ),
    ] {
        let run = Interpreter::new(&program)
            .unwrap()
            .run_function(f, std::slice::from_ref(&value), &[], &mut io::sink())
            .unwrap();
        match expected {
            Some(v) => assert_eq!(run.outcome, Outcome::Returned(v)),
            None => assert!(matches!(
                run.outcome,
                Outcome::Fault(Fault {
                    class: FaultClass::Overflow,
                    ..
                })
            )),
        }
    }
}
