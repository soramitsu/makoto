//! Observable entry behavior of all shared Core samples, including mutable balances.
use super::run;
use makoto_cgen::Mode;
use makoto_validate::samples;
use std::process::Output;

fn expected(name: &str) -> (i32, &'static [u8]) {
    match name {
        "binary_search" => (0, b"3\nnone\n0\n5\nnone\n"),
        "transfer" => (
            0,
            b"true\n70\n35\nfalse\n70\n35\nfalse\n70\n18446744073709551614\n",
        ),
        "faults" => (0, samples::FAULTS_OUTPUT),
        "factorial" => (0, b"1\n120\n2432902008176640000\n"),
        "aggregates" => (200, samples::AGGREGATES_OUTPUT),
        _ => panic!("missing expected output for shared sample {name}"),
    }
}

fn assert_observation(name: &str, mode: Mode, output: Output) {
    let (code, bytes) = expected(name);
    assert_eq!(output.status.code(), Some(code), "{name} {mode:?}");
    assert_eq!(output.stdout, bytes, "{name} {mode:?}");
    assert!(
        output.stderr.is_empty(),
        "{name} {mode:?}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn shared_samples_in_both_modes() {
    let programs = samples::all();
    assert!(!programs.is_empty());
    for (name, program) in programs {
        for mode in [Mode::Checked, Mode::Release] {
            for sanitize in [false, true] {
                assert_observation(name, mode, run(&program, mode, sanitize));
            }
        }
    }
}

#[test]
fn fault_in_a_sample_callee_preserves_the_output_prefix() {
    use makoto_core::{Arg, Callee, IntTy, StmtKind};
    use makoto_validate::build::{cint, find_fn};

    let mut program = samples::faults();
    let div = find_fn(&program, "main", "div_i32").expect("division function");
    let entry = program.entry.expect("sample entry").index();
    let call_args = program.fns[entry]
        .body
        .as_mut()
        .expect("sample body")
        .iter_mut()
        .find_map(|statement| match &mut statement.kind {
            StmtKind::Call {
                callee: Callee::Fn(id),
                args,
                ..
            } if *id == div => Some(args),
            _ => None,
        })
        .expect("division call in sample harness");
    *call_args = vec![
        Arg::Value(cint(i128::from(i32::MIN), IntTy::I32)),
        Arg::Value(cint(-1, IntTy::I32)),
    ];
    let output = run(&program, Mode::Checked, true);
    assert_eq!(output.status.code(), Some(103));
    assert_eq!(output.stdout, b"7\n-3\n255\n-5\n");
    assert_eq!(output.stderr, b"main::div_i32#s0.div_zero.1 <generated>\n");
}
