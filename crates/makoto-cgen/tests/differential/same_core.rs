//! Run both consumers on exactly the same validated Program.
#[path = "../behavior/fixtures.rs"]
mod fixtures;
#[path = "../behavior/integer_core.rs"]
mod integer_core;
#[path = "../behavior/native.rs"]
mod native;

use makoto_cgen::{emit_c, Mode};
use makoto_core::{Arg, Effect, IntTy, Operand, Program, Ty};
use makoto_interp::{FaultClass, Interpreter, Outcome, Value};
use makoto_validate::{build as b, samples};
use std::io::Write;

fn native_run(p: &Program, mode: Mode) -> std::process::Output {
    let source = emit_c(p, mode).expect("C generation");
    native::compile_and_run(&source, false)
}

#[test]
fn normal_results_and_output() {
    let mut programs = samples::all();
    programs.extend([
        (
            "integer instructions",
            integer_core::all_integer_instructions(),
        ),
        ("console", fixtures::console()),
        ("aggregate copies", fixtures::aggregates()),
        ("recursive calls", fixtures::recursive()),
        ("switch and loop", fixtures::patterns_and_loops()),
        (
            "moves and mutable references",
            fixtures::move_and_writeback(),
        ),
        (
            "refinements and ghost arguments",
            fixtures::erased_ghosts_and_shared_refinement(),
        ),
        ("return from loop head", fixtures::returning_loop_head()),
    ]);
    for (name, p) in programs {
        makoto_validate::validate(&p).expect("well-formed fixture");
        let interpreted = Interpreter::new(&p)
            .unwrap()
            .run_entry(&mut std::io::sink())
            .unwrap();
        assert!(
            matches!(interpreted.run.outcome, Outcome::Returned(_)),
            "{name}: {:?}",
            interpreted.run.outcome
        );
        let status = i32::from(interpreted.exit_status.expect("entry status"));
        for mode in [Mode::Checked, Mode::Release] {
            let native = native_run(&p, mode);
            assert_eq!(native.status.code(), Some(status), "{name} {mode:?}");
            assert_eq!(native.stdout, interpreted.run.output, "{name} {mode:?}");
            assert!(
                native.stderr.is_empty(),
                "{name} {mode:?}: {}",
                String::from_utf8_lossy(&native.stderr)
            );
        }
    }
}

/// Replace only the sample entry. A newline makes the output preceding a callee
/// fault observable, and the second newline must never execute.
fn fault_call(name: &str, args: Vec<Operand>) -> Program {
    let mut p = samples::faults();
    let callee = b::find_fn(&p, "main", name).unwrap();
    let newline = b::find_fn(&p, b::INTRINSIC_MODULE, "println").unwrap();
    let mut main = b::FnBuilder::new("main", "main", Ty::Unit);
    main.uses(Effect::Io);
    let ret = &p.func(callee).ret;
    let dst = if *ret == Ty::Unit {
        None
    } else {
        Some(main.temp(ret.clone()))
    };
    let args = args.into_iter().map(Arg::Value).collect();
    let entry = p.entry.unwrap().index();
    p.fns[entry] = main.finish(vec![
        b::call(None, newline, vec![]),
        b::call(dst, callee, args),
        b::call(None, newline, vec![]),
        b::ret_unit(),
    ]);
    p
}

#[test]
fn fault_id_source_span_and_output_prefix() {
    use IntTy::*;
    let cases = [
        (
            fixtures::bounds_before_rhs_console(),
            "main::main#s1.bounds.1",
            &b""[..],
        ),
        (
            fixtures::empty_slice_failure(),
            "main::write#s0.bounds.1",
            b"",
        ),
        (
            fault_call(
                "add_i32",
                vec![b::cint(i128::from(i32::MAX), I32), b::cint(1, I32)],
            ),
            "main::add_i32#s0.overflow.1",
            b"\n",
        ),
        (
            fault_call(
                "div_i32",
                vec![b::cint(i128::from(i32::MIN), I32), b::cint(-1, I32)],
            ),
            "main::div_i32#s0.div_zero.1",
            b"\n",
        ),
        (
            fault_call(
                "shl_u32",
                vec![b::cint(i128::from(u32::MAX), U32), b::cint(32, U32)],
            ),
            "main::shl_u32#s0.shift.1",
            b"\n",
        ),
        (
            fault_call(
                "shl_u32",
                vec![b::cint(i128::from(u32::MAX), U32), b::cint(1, U32)],
            ),
            "main::shl_u32#s0.overflow.1",
            b"\n",
        ),
        (
            fault_call("never", vec![]),
            "main::never#s0.unreachable.1",
            b"\n",
        ),
    ];
    for (p, expected_id, prefix) in cases {
        makoto_validate::validate(&p).expect("well-formed fault fixture");
        let entry = Interpreter::new(&p)
            .unwrap()
            .run_entry(&mut std::io::sink())
            .unwrap();
        let Outcome::Fault(fault) = entry.run.outcome else {
            panic!("expected {expected_id}, got {:?}", entry.run.outcome)
        };
        assert_eq!(fault.id(), expected_id);
        assert_eq!(entry.run.output, prefix);
        assert!(entry.exit_status.is_none());

        let code = match fault.class {
            FaultClass::Bounds => 101,
            FaultClass::Overflow => 102,
            FaultClass::DivZero => 103,
            FaultClass::Shift => 104,
            FaultClass::Unreachable => 105,
            FaultClass::Variant => 106,
        };
        let span = fault.span;
        let location = if span.is_dummy() {
            "<generated>".to_owned()
        } else {
            format!("{}:{}..{}", p.files[span.file.0 as usize], span.lo, span.hi)
        };
        let native = native_run(&p, Mode::Checked);
        assert_eq!(native.status.code(), Some(code), "{expected_id}");
        assert_eq!(native.stdout, entry.run.output, "{expected_id}");
        assert_eq!(
            native.stderr,
            format!("{} {location}\n", fault.id()).as_bytes(),
            "{expected_id}"
        );
    }
}

/// The transfer harness prints its result and the contents of both caller-owned
/// places after each call. Compare those observations with direct interpreter
/// calls' returned value and final mutable referents on the same Core package.
#[test]
fn mutable_referents_after_success_and_failure() {
    let program = samples::transfer();
    makoto_validate::validate(&program).expect("well-formed transfer sample");
    let interpreter = Interpreter::new(&program).unwrap();
    let transfer = b::find_fn(&program, "main", "transfer").unwrap();
    let mut expected = Vec::new();
    for (from, to, amount) in [(100, 5, 30), (70, 35, 1000), (70, IntTy::U64.max() - 1, 10)] {
        let args = [from, to, amount].map(|v| Value::Int(v, IntTy::U64));
        let call = interpreter
            .run_function(transfer, &args, &[], &mut std::io::sink())
            .unwrap();
        let Outcome::Returned(Value::Bool(ok)) = call.outcome else {
            panic!("unexpected transfer outcome {:?}", call.outcome)
        };
        let [Some(Value::Int(a, IntTy::U64)), Some(Value::Int(b, IntTy::U64)), None] =
            call.referents.as_slice()
        else {
            panic!("unexpected transfer referents {:?}", call.referents)
        };
        writeln!(expected, "{ok}\n{a}\n{b}").unwrap();
    }
    for mode in [Mode::Checked, Mode::Release] {
        let native = native_run(&program, mode);
        assert_eq!(native.stdout, expected, "{mode:?}");
        assert_eq!(native.status.code(), Some(0));
        assert!(native.stderr.is_empty());
    }
}
