//! Compare the streaming entry point with the captured result, including failures.
use super::*;
use makoto_validate::{build::find_fn, samples};
use std::io;

#[test]
fn comparison_feedback_observes_machine_equality_in_operand_order() {
    for (op, ty, a, b) in [
        (BinOp::Eq, IntTy::Usize, u64::MAX as i128, 1),
        (BinOp::Ne, IntTy::I64, -1, 0),
        (BinOp::Ne, IntTy::U32, 1, 1),
        (BinOp::Lt, IntTy::I32, -1, 0),
        (BinOp::Eq, IntTy::I128, 0, 1),
    ] {
        let (program, f) = samples::binary_op(op, ty);
        let interpreter = Interpreter::new(&program).unwrap();
        let args = [Value::int(a, ty), Value::int(b, ty)];
        let expected = interpreter
            .run_function(f, &args, &[], &mut io::sink())
            .unwrap();
        interpreter
            .with_comparison_runner(f, |call| {
                assert!(matches!(call(&[]), Err(Error::BadArguments(_))));
                let (run, orders) = call(&args).unwrap();
                assert_eq!(run, expected);
                if op == BinOp::Lt || ty.is_wide() {
                    assert!(orders.is_empty());
                } else {
                    assert_eq!(orders, [a.cmp(&b)]);
                }
            })
            .unwrap();
    }
}

#[test]
fn comparison_feedback_is_bounded_and_resets_after_a_fault() {
    use std::cmp::Ordering::{Equal, Greater};
    let program = samples::factorial();
    let f = find_fn(&program, "main", "fact").unwrap();
    let interpreter = Interpreter::new(&program).unwrap();
    let inputs = [36, 2, 0].map(|n| (vec![Value::int(n, IntTy::U64)], vec![]));
    let expected = interpreter.run_function_batch(f, &inputs).unwrap();
    assert!(matches!(expected[0].outcome, Outcome::Fault(_)));
    interpreter
        .with_comparison_runner(f, |call| {
            let traces = [
                vec![Greater; 32],
                vec![Greater, Greater, Equal],
                vec![Equal],
            ];
            for (((args, _), ordinary), trace) in inputs.iter().zip(expected).zip(traces) {
                let (run, orders) = call(args).unwrap();
                assert_eq!(run, ordinary);
                assert_eq!(orders, trace);
            }
        })
        .unwrap();
}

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

#[test]
fn invalid_refined_constants_are_distinct_from_exhausted_evaluation() {
    use makoto_validate::build::*;
    let mut builder = ProgramBuilder::new("constants");
    let byte = Ty::Int(IntTy::U8);
    let digit = Ty::Refined(builder.add_refine("main", "Digit", byte.clone(), s_lt(s_lift(s_self(byte)), s_int(10))));
    let value = |n| s_coerce(s_mint(n, IntTy::U8), digit.clone());
    builder.add_const("main", "LAST", digit.clone(), value(9));
    let mut program = builder.finish();
    let interpreter = Interpreter::new(&program).unwrap();
    let valid = interpreter.check_constants().unwrap();
    assert!(valid.ok() && valid.undecided.is_empty());
    let limited = interpreter.with_limits(Limits { max_spec_steps: 0, ..Limits::default() });
    let undecided = limited.check_constants().unwrap();
    assert!(undecided.ok());
    assert_eq!(undecided.undecided.len(), 1);
    assert_eq!(undecided.undecided[0].0.to_string(), "main::LAST");

    let restored = limited.with_limits(Limits::default()).check_constants().unwrap();
    assert!(restored.ok() && restored.undecided.is_empty());

    program.consts[0].value = value(10);
    let inconsistent = Interpreter::new(&program).unwrap().check_constants().unwrap();
    assert!(!inconsistent.ok());
    assert_eq!(inconsistent.inconsistencies.len(), 1);
    assert_eq!(inconsistent.inconsistencies[0].constant.to_string(), "main::LAST");
    assert!(inconsistent.undecided.is_empty());
}

#[test]
fn diagnostics_keep_entry_declaration_and_statement_identities_distinct() {
    use CheckClass::*;
    for (loc, class, suffix) in [
        (CheckLoc::Entry, Precondition, "entry.precondition"),
        (CheckLoc::Decl, Example, "d.example"),
        (CheckLoc::Site(Site(4)), Postcondition, "s4.postcondition"),
        (CheckLoc::Site(Site(4)), InvariantEntry, "s4.invariant_entry"),
        (CheckLoc::Site(Site(4)), InvariantPreserved, "s4.invariant_preserved"),
        (CheckLoc::Site(Site(4)), Refinement, "s4.refinement"),
        (CheckLoc::Site(Site(4)), Assert, "s4.assert"),
        (CheckLoc::Site(Site(4)), Lemma, "s4.lemma"),
        (CheckLoc::Site(Site(4)), Termination, "s4.termination"),
    ] {
        let id = CheckId { item: QName::new("ledger", "apply"), loc, class, ordinal: 2 };
        assert_eq!(id.to_string(), format!("ledger::apply#{suffix}.2"));
    }
}

#[test]
fn partial_program_diagnostics_preserve_the_failing_identity_and_bound_output() {
    let mut program = samples::factorial();
    program.entry = None;
    let interpreter = Interpreter::new(&program).unwrap();
    let no_entry = interpreter.run_entry(&mut io::sink()).unwrap_err();
    assert_eq!(no_entry.to_string(), "the program has no entry point");
    let call = |id| interpreter.run_function(id, &[], &[], &mut io::sink()).unwrap_err().to_string();
    assert_eq!(call(FnId(999)), "no function #999");
    assert!(call(FnId(0)).contains("is an intrinsic"));
    assert!(call(find_fn(&program, "main", "fact").unwrap()).contains("takes 1 executable and 0 ghost arguments"));
    program.fns.clear();
    let Err(Error::IllFormed(diagnostics)) = Interpreter::new(&program) else { panic!("accepted missing intrinsics") };
    let count = diagnostics.len();
    let shown = Error::IllFormed(diagnostics).to_string();
    assert!(shown.contains(&format!("({count} diagnostics)")));
    assert_eq!(shown.lines().count(), 1 + count.min(5));
}
