//! Evaluation order, observed by running the lowered Core in the reference interpreter
//! (ch. 01 §6, ch. 03 §1): indexed assignment whose right-hand side prints, nested calls,
//! compound assignment, struct literals, short circuits, and reads captured before later
//! writes; plus contracts checked dynamically on lowered clauses.

mod common;

use common::*;
use makoto_interp::{FaultClass, Interpreter, Outcome};

fn run(src: &str) -> (Outcome, String, makoto_interp::Run) {
    let o = ok(src);
    let interp = Interpreter::new(&o.program).unwrap();
    let mut sink = Vec::new();
    let r = interp.run_entry(&mut sink).unwrap();
    (r.run.outcome.clone(), String::from_utf8(sink).unwrap(), r.run)
}

#[test]
fn a_bounds_fault_precedes_the_right_hand_side() {
    // ch. 06 §5 item 3: on a one-element array, `a[1] = { print_bool(true); 0u8 };` faults
    // with a `bounds` identity and an empty output.
    let (outcome, out, _) = run("fn main() uses io { let mut a: [u8; 1] = [0]; a[1] = { print_bool(true); 0u8 }; }");
    assert_eq!(out, "");
    match outcome {
        Outcome::Fault(f) => {
            assert_eq!(f.class, FaultClass::Bounds);
            assert_eq!(f.id(), "main::main#s1.bounds.1");
        }
        other => panic!("{other:?}"),
    }
    // Same for a compound assignment.
    let (outcome, out, _) = run("fn main() uses io { let mut a: [u8; 1] = [0]; a[1] += { print_bool(true); 1u8 }; }");
    assert_eq!(out, "");
    assert!(matches!(outcome, Outcome::Fault(f) if f.class == FaultClass::Bounds));
}

#[test]
fn nested_calls_left_to_right_and_inside_out() {
    let (_, out, run) = run(
        "fn p(x: u8) -> u8 uses io { print_uint(x as u64); x }
fn f(a: u8, b: u8) -> u8 { a + b }
fn main() uses io { let r = f(p(1), f(p(2), p(3))); print_str(\"=\"); print_uint(r as u64); }",
    );
    assert_eq!(out, "123=6");
    assert!(run.contracts_ok());
}

#[test]
fn compound_assignment_loads_before_the_right_hand_side() {
    // The old component is loaded once, before the call writes the array.
    let (_, out, _) = run(
        "fn g(a: &mut [u8]) -> u8 { a[0] = 100; 1 }
fn main() uses io { let mut a: [u8; 2] = [5, 7]; a[0] += g(&mut a); print_uint(a[0] as u64); print_str(\" \"); print_uint(a[1] as u64); }",
    );
    assert_eq!(out, "6 7");
}

#[test]
fn struct_literal_fields_in_textual_order() {
    let (_, out, _) = run(
        "fn p(x: u8) -> u8 uses io { print_uint(x as u64); x }
struct S { x: u8, y: u8 }
fn main() uses io { let s = S { y: p(3), x: p(1) }; print_uint(s.x as u64); }",
    );
    assert_eq!(out, "311");
}

#[test]
fn short_circuit_and_captured_reads() {
    let (_, out, _) = run(
        "fn p(x: u8) -> u8 uses io { print_uint(x as u64); x }
fn main() uses io {
    let a = false && p(1) > 0;
    let b = true || p(2) > 0;
    let c = true && p(3) > 0;
    let mut x: u8 = 1;
    let y = x + { x = 10; 1 };
    print_uint(y as u64);
    print_uint(x as u64);
}",
    );
    assert_eq!(out, "3210");
}

#[test]
fn moves_copies_and_write_back() {
    let (_, out, run) = run(
        "#[derive(Copy)]
struct P { x: i32, y: i32 }
struct B { data: [u8; 2], fill: u8 }
fn bump(p: &mut P) ensures p.x == old(p.x) + 1 { p.x = p.x + 1; }
fn set(b: &mut [u8], v: u8) { b[1] = v; }
fn main() uses io {
    let p = P { x: 0, y: 2 };
    let mut q = p;
    bump(&mut q);
    let b = B { data: [0; 2], fill: 7 };
    let mut b2 = b;
    let f = b2.fill;
    set(&mut b2.data, f);
    print_int(p.x as i64);
    print_int(q.x as i64);
    print_uint(b2.data[1] as u64);
}",
    );
    assert_eq!(out, "017");
    assert!(run.contracts_ok(), "{:?}", run.violations);
}

#[test]
fn lowered_contracts_are_checked_dynamically() {
    // A wrong postcondition is reported by the interpreter at the function's return.
    let (_, _, r) = run("fn f(x: u8) -> u8 ensures result == x + 1 { x }\nfn main() { let y = f(3); }");
    assert_eq!(r.violations.len(), 1);
    assert_eq!(r.violations[0].id.to_string(), "main::f#s0.postcondition.1");
    // A refinement violated by a coercion is a check failure, not a fault.
    let (outcome, _, r) = run("type Pct = u8 where self <= 100;\nfn f(x: u8) -> Pct { x }\nfn main() { let y = f(200); }");
    assert!(matches!(outcome, Outcome::Returned(_)));
    assert!(!r.contracts_ok());
}
