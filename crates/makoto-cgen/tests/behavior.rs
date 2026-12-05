//! Compile closed translation units, run them, and observe status, stdout and stderr.
//! Using a separate compiler invocation permits sanitizer instrumentation of generated code.
#[path = "differential/driver.rs"]
mod differential;
#[path = "behavior/fixtures.rs"]
mod fixtures;
#[path = "behavior/integer_core.rs"]
mod integer_core;
#[path = "behavior/native.rs"]
mod native;
#[path = "behavior/samples.rs"]
mod samples;

use fixtures::*;
use makoto_cgen::{emit_c, Mode};
use makoto_core::*;
use native::Directory;
use std::fs;
use std::process::{Command, Output};

fn run(p: &Program, mode: Mode, sanitize: bool) -> Output {
    makoto_validate::validate(p).expect("test fixture must satisfy Core well-formedness");
    let source = emit_c(p, mode).expect("C generation");
    assert_eq!(source, emit_c(p, mode).expect("C regeneration"));
    native::compile_and_run(&source, sanitize)
}

fn expect_normal(p: Program, exit: i32, stdout: &[u8]) {
    for mode in [Mode::Checked, Mode::Release] {
        for sanitize in [false, true] {
            let out = run(&p, mode, sanitize);
            assert!(
                out.stderr.is_empty(),
                "{}",
                String::from_utf8_lossy(&out.stderr)
            );
            assert_eq!(out.status.code(), Some(exit));
            assert_eq!(out.stdout, stdout);
        }
    }
}

const CONSOLE_BYTES: &[u8] = b"-9223372036854775808\n-1\n0\n9223372036854775807\n0\n1\n18446744073709551615\nfalsetrue\x007\"\\%\r\xc3\xa9\xff\x009";

#[test]
fn console_bytes_including_limits_nul_and_non_utf8() {
    expect_normal(console(), 0, CONSOLE_BYTES);
}
#[test]
fn aggregate_copies_slice_forwarding_and_nested_field_writeback() {
    expect_normal(aggregates(), 255, b"");
}
#[test]
fn direct_recursion() {
    expect_normal(recursive(), 120, b"");
}
#[test]
fn loop_heads_and_nested_switch_payloads() {
    expect_normal(patterns_and_loops(), 1, b"");
}

fn arithmetic_fault(rv: Rvalue, ty: IntTy) -> Program {
    let mut f = Function::new("main", Ty::Unit);
    f.bind(Ty::Int(ty), rv);
    f.push(ret(None));
    standalone(f.finish())
}

fn bounds_failure(length: u32) -> Program {
    let p = builder();
    let print = p.intrinsic(Intrinsic::PrintStr);
    let mut f = Function::new("main", Ty::Int(IntTy::U8));
    f.slots.uses(Effect::Io);
    f.push(call(
        None,
        print,
        vec![Arg::Value(Operand::Const(ConstVal::Bytes(
            b"before".to_vec(),
        )))],
    ));
    let a = f
        .slots
        .local_mut("a", Ty::Array(Box::new(Ty::Int(IntTy::U8)), length));
    f.push(let_at(
        a,
        Rvalue::Repeat {
            elem: byte(0),
            len: length,
        },
    ));
    let checked = f.slots.temp(Ty::Int(IntTy::Usize));
    f.push(StmtKind::BoundsCheck {
        dst: checked,
        index: int(u64::MAX.into(), IntTy::Usize),
        place: Place::local(a),
    });
    // The index faults before any effect from the right-hand side of the assignment.
    f.push(call(
        None,
        print,
        vec![Arg::Value(Operand::Const(ConstVal::Bytes(
            b"after".to_vec(),
        )))],
    ));
    let at_index = Place {
        local: a,
        proj: vec![Proj::Index(checked)],
    };
    f.push(StmtKind::Assign {
        place: at_index.clone(),
        src: byte(7),
    });
    let value = f.bind(Ty::Int(IntTy::U8), Rvalue::Load(at_index));
    f.push(ret(Some(copy(value))));
    entry(p, f.finish())
}

#[test]
fn checked_fault_ids_order_locations_and_statuses() {
    let mut unreachable = Function::new("main", Ty::Unit);
    unreachable.push(StmtKind::Unreachable);
    let cases = [
        (bounds_failure(0), "s2.bounds", 101, &b"before"[..]),
        (
            arithmetic_fault(binary(BinOp::Add, byte(255), byte(1)), IntTy::U8),
            "s0.overflow",
            102,
            &b""[..],
        ),
        (
            arithmetic_fault(binary(BinOp::Div, byte(1), byte(0)), IntTy::U8),
            "s0.div_zero",
            103,
            b"",
        ),
        (
            arithmetic_fault(
                binary(
                    BinOp::Rem,
                    int(i64::MIN.into(), IntTy::I64),
                    int(-1, IntTy::I64),
                ),
                IntTy::I64,
            ),
            "s0.div_zero",
            103,
            b"",
        ),
        (
            arithmetic_fault(binary(BinOp::Shl, byte(255), int(8, IntTy::U32)), IntTy::U8),
            "s0.shift",
            104,
            b"",
        ),
        (
            arithmetic_fault(binary(BinOp::Shl, byte(255), int(1, IntTy::U32)), IntTy::U8),
            "s0.overflow",
            102,
            b"",
        ),
        (standalone(unreachable.finish()), "s0.unreachable", 105, b""),
    ];
    for (p, id_and_class, code, stdout) in cases {
        let result = run(&p, Mode::Checked, true);
        let expected = format!("main::main#{id_and_class}.1 src/main.mkt:17..23\n");
        assert_eq!(String::from_utf8_lossy(&result.stderr), expected);
        assert_eq!(result.stdout, stdout);
        assert_eq!(result.status.code(), Some(code));
        // Even a violated release-side proof premise must not introduce undefined C.
        let release = run(&p, Mode::Release, true);
        assert!(release.status.code().is_some());
        assert!(
            release.stderr.is_empty(),
            "{}",
            String::from_utf8_lossy(&release.stderr)
        );
    }
    let release = run(&bounds_failure(3), Mode::Release, true);
    assert!(
        release.stderr.is_empty(),
        "{}",
        String::from_utf8_lossy(&release.stderr)
    );
    assert!(release.status.code().is_some());
}

#[test]
fn non_copy_argument_and_result_reference_writeback() {
    expect_normal(move_and_writeback(), 55, b"");
}

#[test]
fn empty_slice_has_a_defined_off_domain_access_path() {
    let program = empty_slice_failure();
    let checked = run(&program, Mode::Checked, true);
    assert_eq!(checked.status.code(), Some(101));
    assert_eq!(
        checked.stderr,
        b"main::write#s0.bounds.1 src/main.mkt:17..23\n"
    );
    let release = run(&program, Mode::Release, true);
    assert!(release.status.code().is_some());
    assert!(
        release.stderr.is_empty(),
        "{}",
        String::from_utf8_lossy(&release.stderr)
    );
}

#[test]
fn erased_ghost_parameter_and_shared_refinement_weakening() {
    expect_normal(erased_ghosts_and_shared_refinement(), 42, b"");
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
#[test]
fn fixed_recipe_rebuilds_and_executes_release_and_checked_units() {
    use makoto_cgen::{build, Recipe, Target};

    let recipe = Recipe::for_target(Target::Arm64AppleMacos).unwrap();
    let dir = Directory::new();
    for (program, mode, stdout, stderr, status) in [
        (console(), Mode::Release, CONSOLE_BYTES, &b""[..], 0),
        (
            bounds_failure(0),
            Mode::Checked,
            &b"before"[..],
            &b"main::main#s2.bounds.1 src/main.mkt:17..23\n"[..],
            101,
        ),
    ] {
        makoto_validate::validate(&program).expect("well-formed recipe fixture");
        let source = emit_c(&program, mode).unwrap();
        let first = build(&source, &recipe, &dir.0.join("first")).unwrap();
        let second = build(&source, &recipe, &dir.0.join("different location")).unwrap();
        let bytes = fs::read(&first.path).unwrap();
        assert_eq!(first.digest, second.digest);
        assert_eq!(
            first.digest,
            makoto_base::digest(makoto_base::DigestKind::Artifact, &bytes)
        );
        assert_eq!(bytes, fs::read(&second.path).unwrap());
        let output = Command::new(&second.path).output().unwrap();
        assert_eq!(output.status.code(), Some(status));
        assert_eq!(output.stdout, stdout);
        assert_eq!(output.stderr, stderr);
    }
}

#[test]
fn self_assignment_and_self_comparisons_compile_with_warnings_as_errors() {
    let mut main = Function::new("main", Ty::Int(IntTy::U8));
    let n = main.slots.local_mut("n", Ty::Int(IntTy::U8));
    main.push(let_at(n, Rvalue::Use(byte(103))));
    main.push(StmtKind::Assign {
        place: Place::local(n),
        src: copy(n),
    });
    main.eq(copy(n), copy(n));
    for (op, expected) in [(BinOp::Lt, false), (BinOp::Le, true), (BinOp::Ne, false)] {
        let cond = main.bind(Ty::Bool, binary(op, copy(n), copy(n)));
        main.eq(copy(cond), Operand::Const(ConstVal::Bool(expected)));
    }
    main.push(ret(Some(copy(n))));
    expect_normal(standalone(main.finish()), 103, b"");
}

#[test]
fn return_from_loop_head_exits_function_before_the_test() {
    expect_normal(returning_loop_head(), 87, b"");
}

#[test]
fn one_element_array_faults_before_rhs_console_output() {
    let program = bounds_before_rhs_console();
    for sanitize in [false, true] {
        let output = run(&program, Mode::Checked, sanitize);
        assert!(output.stdout.is_empty());
        assert_eq!(output.status.code(), Some(101));
        assert_eq!(
            output.stderr,
            b"main::main#s1.bounds.1 src/main.mkt:17..23\n"
        );
    }
}

#[test]
fn all_integer_instructions_through_core() {
    expect_normal(integer_core::all_integer_instructions(), 173, b"");
}
