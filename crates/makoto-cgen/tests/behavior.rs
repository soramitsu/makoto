//! Compile closed translation units, run them, and observe status, stdout and stderr.
//! Using a separate compiler invocation permits sanitizer instrumentation of generated code.
#[path = "differential/driver.rs"]
mod differential;
#[path = "behavior/bigint.rs"]
mod bigint;
#[path = "behavior/early_exits.rs"]
mod early_exits;
#[path = "behavior/fixtures.rs"]
mod fixtures;
#[path = "behavior/integer_core.rs"]
mod integer_core;
#[path = "behavior/native.rs"]
mod native;
#[path = "behavior/samples.rs"]
mod samples;

use fixtures::*;
use makoto_cgen::{emit_c, emit_library, Mode};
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
fn console_output_pairs_keep_exact_bytes_and_explicit_flushes() {
    let p = builder();
    let mut main = Function::new("main", Ty::Unit);
    main.slots.uses(Effect::Io);
    let print = p.intrinsic(Intrinsic::PrintStr);
    let number = p.intrinsic(Intrinsic::PrintUint);
    let newline = p.intrinsic(Intrinsic::Println);
    for separator in [0, 255, b'\n'] {
        main.push(call(None, number, vec![Arg::Value(int(u64::MAX.into(), IntTy::U64))]));
        main.push(call(None, print, vec![Arg::Value(Operand::Const(ConstVal::Bytes(vec![separator])))]));
    }
    main.push(call(None, p.intrinsic(Intrinsic::PrintInt), vec![Arg::Value(int(i64::MIN.into(), IntTy::I64))]));
    main.push(call(None, newline, vec![]));
    main.push(call(None, newline, vec![]));
    main.push(call(None, number, vec![Arg::Value(int(7, IntTy::U64))]));
    main.push(call(None, print, vec![Arg::Value(Operand::Const(ConstVal::Bytes(b"..".to_vec())))]));
    let flag = p.intrinsic(Intrinsic::PrintBool);
    let boolean = |b| vec![Arg::Value(Operand::Const(ConstVal::Bool(b)))];
    let literal = |s: &[u8]| vec![Arg::Value(Operand::Const(ConstVal::Bytes(s.to_vec())))];
    main.push(call(None, flag, boolean(false)));
    main.push(call(None, print, literal(&[0, 255])));
    main.push(call(None, flag, boolean(true)));
    main.push(call(None, newline, vec![]));
    main.push(call(None, print, literal(b"a\0")));
    main.push(call(None, print, literal(&[255])));
    main.push(call(None, flag, boolean(false)));
    main.push(call(None, print, literal(&[b'x'; 33])));
    main.push(call(None, newline, vec![]));
    main.push(ret(None));
    let p = entry(p, main.finish());
    let observe = r#"#include <stdio.h>
static size_t observed_write(const void *p, size_t size, size_t count, FILE *out) {
    fputc('W', stderr);
    return fwrite(p, size, count, out);
}
static int observed_flush(FILE *out) {
    fputc('F', stderr);
    return fflush(out);
}
#define fwrite observed_write
#define fflush observed_flush
"#;
    for mode in [Mode::Checked, Mode::Release] {
        let source = emit_c(&p, mode).unwrap();
        let out = native::compile_and_run(&format!("{observe}{source}"), true);
        assert!(out.status.success());
        assert_eq!(out.stderr, [b"WWWWFWFWW".as_slice(), b"WWFWWWF"].concat());
        assert_eq!(out.stdout, b"18446744073709551615\x0018446744073709551615\xff18446744073709551615\n-9223372036854775808\n\n7..false\x00\xfftrue\na\x00\xfffalsexxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx\n");
    }
}

#[test]
fn aggregate_copies_slice_forwarding_and_nested_field_writeback() {
    expect_normal(aggregates(), 255, b"");
}

#[test]
fn inline_always_changes_only_the_private_release_signature() {
    let mut program = aggregates();
    let index = program.fns.iter().position(|f| f.name.name == "write_first").unwrap();
    program.fns[index].public = true;
    let modules = ["main".to_owned()].into_iter().collect();
    let plain = emit_library(&program, Mode::Release, &modules, false).unwrap();
    let header = emit_library(&program, Mode::Release, &modules, true).unwrap();
    let checked = emit_c(&program, Mode::Checked).unwrap();

    program.fns[index].inline_always = true;
    let release = emit_library(&program, Mode::Release, &modules, false).unwrap();
    let signature = format!("static inline __attribute__((always_inline)) uint64_t mk_fn{index}(");
    assert_eq!(release.matches(&signature).count(), 2);
    assert_eq!(release.replace("static inline __attribute__((always_inline)) ", "static "), plain);
    assert_eq!(emit_library(&program, Mode::Release, &modules, true).unwrap(), header);
    assert_eq!(emit_c(&program, Mode::Checked).unwrap(), checked);
    assert_eq!(run(&program, Mode::Release, false).status.code(), Some(255));
}

#[test]
fn direct_recursion() {
    expect_normal(recursive(), 120, b"");
}
#[test]
fn unroll_is_emitted_only_at_the_annotated_release_loop() {
    let mut program = patterns_and_loops();
    let plain = emit_c(&program, Mode::Release).unwrap();
    let checked = emit_c(&program, Mode::Checked).unwrap();
    let hint = program.fns.iter_mut()
        .filter_map(|f| f.body.as_mut())
        .flatten()
        .find_map(|s| match &mut s.kind {
            StmtKind::While { unroll, .. } => Some(unroll),
            _ => None,
        })
        .unwrap();
    *hint = true;
    let optimized = emit_c(&program, Mode::Release).unwrap();
    let mut lines = optimized.lines();
    assert!(lines.any(|line| line.trim() == "MK_UNROLL_LOOP"));
    assert_eq!(lines.next().unwrap().trim(), "for (;;) {");
    assert!(!plain.contains("MK_UNROLL_LOOP"));
    assert_eq!(emit_c(&program, Mode::Checked).unwrap(), checked);
    assert_eq!(run(&program, Mode::Release, false).status.code(), Some(1));
}

#[test]
fn dynamic_unroll_misses_still_compile_with_warnings_as_errors() {
    let prelude = include_str!("../src/unroll.h");
    let source = format!(r#"{prelude}
volatile unsigned count = 9;
static inline __attribute__((always_inline)) unsigned sum(unsigned n) {{
    volatile unsigned total = 0;
    MK_UNROLL_LOOP
    for (unsigned i = 0; i < n; ++i) total += i;
    return total;
}}
int main(void) {{ return (int)sum(count); }}
"#);
    assert_eq!(native::compile_and_run(&source, false).status.code(), Some(36));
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
fn single_use_scalar_call_results_keep_their_snapshot_and_fault_site() {
    let ty = Ty::Int(IntTy::U8);
    let mut p = builder();
    let mut bump = Function::new("bump", ty.clone());
    let x = bump.slots.param("x", ty.clone(), ParamMode::RefMut);
    let old = bump.bind(ty.clone(), Rvalue::Load(Place::local(x)));
    let next = bump.bind(ty.clone(), binary(BinOp::Add, copy(old), byte(1)));
    bump.push(StmtKind::Assign { place: Place::local(x), src: copy(next) });
    bump.push(ret(Some(copy(old))));
    let callee = p.add_fn(bump.finish());

    let mut main = Function::new("main", ty.clone());
    let counter = main.slots.local_mut("counter", ty.clone());
    main.push(let_at(counter, Rvalue::Use(byte(41))));
    let arg = Arg::Mut(Place::local(counter));
    let first = main.slots.temp(ty.clone());
    main.push(call(Some(first), callee, vec![arg.clone()]));
    let saved = main.bind(ty.clone(), Rvalue::Use(copy(first)));

    let twice = main.slots.temp(ty.clone());
    main.push(call(Some(twice), callee, vec![arg.clone()]));
    let second = main.bind(ty.clone(), Rvalue::Use(copy(twice)));
    let extra = main.slots.temp(ty.clone());
    main.push(StmtKind::If {
        cond: Operand::Const(ConstVal::Bool(true)),
        then_block: vec![stmt(let_at(extra, Rvalue::Use(copy(twice))))],
        else_block: vec![],
    });

    let third = main.slots.temp(ty.clone());
    main.push(call(Some(third), callee, vec![arg]));
    main.eq(copy(counter), byte(44));
    let last = main.bind(ty, Rvalue::Use(copy(third)));
    main.eq(copy(last), byte(43));
    main.eq(copy(second), byte(42));
    main.push(ret(Some(copy(saved))));
    let mut program = entry(p, main.finish());

    for mode in [Mode::Checked, Mode::Release] {
        let c = emit_c(&program, mode).unwrap();
        let target = |id: LocalId| format!("v{} = mk_fn{}(", id.0, callee.0);
        assert!(c.contains(&target(saved)));
        assert!(!c.contains(&target(first)));
        assert!(c.contains(&target(twice)));
        assert!(c.contains(&target(third)));
        let out = run(&program, mode, true);
        assert_eq!(out.status.code(), Some(41));
        assert!(out.stderr.is_empty());
    }

    let main = &mut program.fns[program.entry.unwrap().index()];
    main.body.as_mut().unwrap()[0].kind = let_at(counter, Rvalue::Use(byte(255)));
    let out = run(&program, Mode::Checked, true);
    assert_eq!(out.status.code(), Some(102));
    assert_eq!(out.stderr, b"main::bump#s1.overflow.1 src/main.mkt:17..23\n");
}

#[test]
fn constant_subscripts_keep_out_of_range_and_empty_array_behavior() {
    for (length, exit) in [(7, 7), (0, 0)] {
        let program = bounds_failure(length);
        let c = emit_c(&program, Mode::Release).unwrap();
        assert!(!c.contains("% UINT64_C("));
        if length != 0 { assert!(c.contains(".data[1]")); } // u64::MAX % 7
        let output = run(&program, Mode::Release, true);
        assert_eq!(output.status.code(), Some(exit));
        assert_eq!(output.stdout, b"beforeafter");
        let checked = run(&program, Mode::Checked, true);
        assert_eq!(checked.status.code(), Some(101));
        assert_eq!(checked.stdout, b"before");
        assert_eq!(checked.stderr, b"main::main#s2.bounds.1 src/main.mkt:17..23\n");
    }
}

#[test]
fn masked_and_reduced_subscripts_keep_the_saved_value_and_faults() {
    for (op, limit) in [(BinOp::BitAnd, 1), (BinOp::Rem, 2), (BinOp::Rem, 0)] {
        let mut f = Function::new("main", Ty::Int(IntTy::U8));
        let array = f.bind(
            Ty::Array(Box::new(Ty::Int(IntTy::U8)), 2),
            Rvalue::Array(vec![byte(19), byte(73)]),
        );
        let ty = Ty::Int(IntTy::Usize);
        let i = f.slots.local_mut("i", ty.clone());
        f.push(let_at(i, Rvalue::Use(int(u64::MAX.into(), IntTy::Usize))));
        let index = f.bind(ty.clone(), Rvalue::Binary {
            op, lhs: copy(i), rhs: int(limit, IntTy::Usize),
        });
        let checked = f.slots.temp(ty);
        f.push(StmtKind::BoundsCheck { dst: checked, index: copy(index), place: Place::local(array) });
        f.push(StmtKind::Assign { place: Place::local(i), src: int(0, IntTy::Usize) });
        let value = f.bind(Ty::Int(IntTy::U8), Rvalue::Load(Place {
            local: array, proj: vec![Proj::Index(checked)],
        }));
        f.push(ret(Some(copy(value))));
        let p = standalone(f.finish());
        if limit == 0 {
            let out = run(&p, Mode::Checked, true);
            assert_eq!(out.status.code(), Some(103));
            assert_eq!(out.stderr, b"main::main#s2.div_zero.1 src/main.mkt:17..23\n");
        } else {
            expect_normal(p, 73, b"");
        }
    }
}

#[test]
fn fixed_index_boundaries_preserve_fault_order_and_release_fallbacks() {
    // The first two inputs and the sum produce exactly the length, so each
    // checked access faults. A release binding must reduce 15 to slot zero.
    for (index, status, class) in [
        ("i & 15", 101, ".bounds.1"),
        ("i % 16", 101, ".bounds.1"),
        ("(i & 7) +% 8", 101, ".bounds.1"),
        ("(i + 1) & 7", 102, ".overflow.1"),
        ("(i % 0) & 7", 103, ".div_zero.1"),
        // Both operands fault. Even a proven sum must evaluate the left one first.
        ("((i + 1) & 7) +% ((i % 0) & 7)", 102, ".overflow.1"),
        ("((i % 0) & 7) +% ((i + 1) & 7)", 103, ".div_zero.1"),
    ] {
        let source = format!(r#"
            fn at(data: &[u8; 15], i: usize) -> u8 {{ data[{index}] }}
            fn main() -> u8 {{
                let data = [73u8,1,2,3,4,5,6,7,8,9,10,11,12,13,14];
                at(&data, 0xffffffffffffffffusize)
            }}
        "#);
        let p = makoto_front::check_package(
            &[("src/main.mkt", source.as_bytes())],
            &makoto_front::Options { package: "indices".into(), granted: None },
        ).unwrap().program;
        let checked = run(&p, Mode::Checked, true);
        assert_eq!(checked.status.code(), Some(status), "{index}");
        let stderr = String::from_utf8(checked.stderr).unwrap();
        assert!(stderr.contains(class), "{index}: {stderr}");
        let release = run(&p, Mode::Release, true);
        assert_eq!(release.status.code(), Some(73), "{index}");
        assert!(release.stderr.is_empty());
    }
}

#[test]
fn ordinary_helpers_in_a_services_program_keep_literal_and_offset_indices() {
    let source = br#"
        fn at(data: &[u8; 16], i: usize) -> u8 {
            data[1] ^ data[(i % 8) +% 8]
        }
        fn main() -> u8 {
            let data = [0u8,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15];
            at(&data, 7u128 as usize)
        }
    "#;
    let p = makoto_front::check_linked_package_as(
        makoto_front::LanguageProfile::V0_2,
        &[("src/main.mkt", source)],
        &makoto_front::Options { package: "mixed".into(), granted: None },
        &[],
    ).unwrap().program;
    expect_normal(p, 14, b"");
}

#[test]
fn checked_literal_subscripts_follow_only_immutable_aliases() {
    for mutable in [false, true] {
        let mut f = Function::new("main", Ty::Int(IntTy::U8));
        let array = f.bind(Ty::Array(Box::new(Ty::Int(IntTy::U8)), 2),
            Rvalue::Array(vec![byte(19), byte(73)]));
        let ty = Ty::Int(IntTy::Usize);
        let index = if mutable { f.slots.local_mut("i", ty.clone()) } else { f.slots.local("i", ty.clone()) };
        f.push(let_at(index, Rvalue::Use(int(1, IntTy::Usize))));
        let alias = f.bind(ty.clone(), Rvalue::Use(copy(index)));
        if mutable {
            f.push(StmtKind::Assign { place: Place::local(index), src: int(2, IntTy::Usize) });
        }
        let checked = f.slots.temp(ty);
        f.push(StmtKind::BoundsCheck { dst: checked, index: copy(alias), place: Place::local(array) });
        let value = f.bind(Ty::Int(IntTy::U8), Rvalue::Load(Place { local: array, proj: vec![Proj::Index(checked)] }));
        f.push(ret(Some(copy(value))));
        let mut p = standalone(f.finish());
        let c = emit_c(&p, Mode::Checked).unwrap();
        let subscript = if mutable { format!("v{}", checked.0) } else { "1".into() };
        assert!(c.contains(&format!(".data[{subscript}]")));
        assert_eq!(c.contains("mk_checked_fault("), mutable);
        let out = run(&p, Mode::Checked, true);
        assert_eq!(out.status.code(), Some(73));
        assert!(out.stderr.is_empty());
        if mutable {
            let body = p.fns[p.entry.unwrap().index()].body.as_mut().unwrap();
            body[1].kind = let_at(index, Rvalue::Use(int(2, IntTy::Usize)));
            let out = run(&p, Mode::Checked, true);
            assert_eq!(out.status.code(), Some(101));
            assert_eq!(out.stderr, b"main::main#s4.bounds.1 src/main.mkt:17..23\n");
        }
    }
}

#[test]
fn checked_index_read_as_a_value_keeps_its_binding() {
    let mut program = bounds_failure(7);
    let main = program.fns[program.entry.unwrap().index()].body.as_mut().unwrap();
    let checked = main.iter_mut().find_map(|s| match &mut s.kind {
        StmtKind::BoundsCheck { dst, index, .. } => {
            *index = int(1, IntTy::Usize);
            Some(*dst)
        }
        _ => None,
    }).unwrap();
    let StmtKind::Let { rv, .. } = &mut main.iter_mut().rev().nth(1).unwrap().kind else { panic!() };
    *rv = Rvalue::Cast { arg: copy(checked), to: IntTy::U8, wrapping: true };
    for mode in [Mode::Checked, Mode::Release] {
        let c = emit_c(&program, mode).unwrap();
        assert!(c.contains(&format!(".data[v{}]", checked.0)));
        assert_eq!(run(&program, mode, true).status.code(), Some(1));
    }
    let body = program.fns[program.entry.unwrap().index()].body.as_mut().unwrap();
    let StmtKind::BoundsCheck { index, .. } = &mut body[2].kind else { panic!() };
    *index = int(7, IntTy::Usize);
    let out = run(&program, Mode::Checked, true);
    assert_eq!(out.status.code(), Some(101));
    assert_eq!(out.stdout, b"before");
    assert_eq!(out.stderr, b"main::main#s2.bounds.1 src/main.mkt:17..23\n");
}

#[test]
fn grouped_local_declarations_preserve_unused_assignments_and_checked_fault_sites() {
    let mut f = Function::new("main", Ty::Int(IntTy::U8));
    for value in 0..17 {
        f.bind(Ty::Int(IntTy::U8), Rvalue::Use(byte(value)));
    }
    f.bind(Ty::Int(IntTy::U32), Rvalue::Use(int(0, IntTy::U32)));
    f.bind(Ty::Int(IntTy::U8), binary(BinOp::Add, byte(255), byte(1)));
    f.push(ret(Some(byte(7))));
    let program = standalone(f.finish());

    for mode in [Mode::Checked, Mode::Release] {
        let source = emit_c(&program, mode).unwrap();
        let groups: Vec<_> = source.lines()
            .filter(|line| line.trim_start().starts_with("MK_UNUSED_LOCAL uint8_t "))
            .collect();
        assert_eq!(groups.len(), 2);
        assert_eq!(groups[0].split(',').count(), 16);
        assert!(groups[1].ends_with("v16, v18;"));
        assert!(source.contains("MK_UNUSED_LOCAL uint32_t v17;"));
        assert!(!source.contains("(void)&v0;"));
        let output = run(&program, mode, true);
        if mode == Mode::Checked {
            assert_eq!(output.status.code(), Some(102));
            assert_eq!(output.stderr, b"main::main#s18.overflow.1 src/main.mkt:17..23\n");
        } else {
            assert_eq!(output.status.code(), Some(7));
            assert!(output.stderr.is_empty());
        }
    }
    let tiny = arithmetic_fault(binary(BinOp::Add, byte(1), byte(1)), IntTy::U8);
    assert!(!emit_c(&tiny, Mode::Release).unwrap().contains("MK_UNUSED_LOCAL"));
}

#[test]
fn checked_fault_writer_is_shared_and_emitted_only_when_used() {
    let mut f = Function::new("main", Ty::Unit);
    f.push(ret(None));
    let clean = standalone(f.finish());
    assert!(!emit_c(&clean, Mode::Checked).unwrap().contains("mk_checked_fault"));

    let mut f = Function::new("main", Ty::Unit);
    f.bind(Ty::Int(IntTy::U8), binary(BinOp::Div, byte(1), byte(0)));
    f.bind(Ty::Int(IntTy::U8), binary(BinOp::Add, byte(255), byte(1)));
    f.push(ret(None));
    let p = standalone(f.finish());
    let checked = emit_c(&p, Mode::Checked).unwrap();
    assert_eq!(checked.matches("static _Noreturn void mk_checked_fault(").count(), 1);
    assert_eq!(checked.matches("mk_checked_fault(\"").count(), 2);
    assert!(!emit_c(&p, Mode::Release).unwrap().contains("mk_checked_fault"));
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
