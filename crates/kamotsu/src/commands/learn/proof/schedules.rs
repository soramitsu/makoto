//! Check both sides of the allocation premise on validated source.
use super::*;
use makoto_core::IntTy;
use makoto_front::{check_linked_package_as, LanguageProfile, Options};
use makoto_interp::{Interpreter, Outcome, Value};

fn pair(a: &str, b: &str) -> (Program, FnId, FnId) {
    let src = format!(
        "fn exact(n:usize) -> Vec<u8> uses alloc {{ {a} }}
        fn preview(n:usize) -> Vec<u8> uses alloc {{ {b} }}
        fn main() {{}}"
    );
    let p = check_linked_package_as(
        LanguageProfile::V0_2,
        &[("src/main.mkt", src.as_bytes())],
        &Options::default(),
        &[],
    )
    .unwrap()
    .program;
    let id = |name| FnId(p.fns.iter().position(|f| f.name.name == name).unwrap() as u32);
    let (a, b) = (id("exact"), id("preview"));
    (p, a, b)
}
fn compare(a: &str, b: &str, scope: &str) -> Result<Json, String> {
    let (p, a, b) = pair(a, b);
    prove(&p, a, b, &json!(scope))
}
const NEW: &str = "let mut out:Vec<u8> = vec_new();";
const GROW: &str = "let ready=vec_try_reserve(&mut out,1); if !ready {return vec_new();}";
const OUTPUT: &str = "vec_push(&mut out,4u8);";

#[test]
fn success_is_explicit_and_preserves_every_emitted_byte() {
    let both=format!("{NEW} let room=vec_try_reserve(&mut out,2); if !room {{return vec_new();}} {OUTPUT} {OUTPUT} out");
    let each=format!("{NEW} {GROW} {OUTPUT} let more=vec_try_reserve(&mut out,1); if !more {{return vec_new();}} {OUTPUT} out");
    assert!(compare(&both, &each, "all").is_err());
    let proof = compare(&both, &each, "all-success").unwrap();
    assert_eq!(proof["method"], "core-reserve-v1");
    assert_eq!(proof["teacher_reservations"], 1);
    assert_eq!(proof["candidate_reservations"], 2);
    assert_eq!(proof["allocation"], "successful");
    assert!(description(&proof).contains("every reservation succeeds"));
    for bad in [
        each.replacen(OUTPUT, "", 1),
        each.replacen("4u8", "3u8", 1),
        each.replace("!more", "more"),
    ] {
        assert!(compare(&both, &bad, "all-success").is_err());
    }
}

#[test]
fn changed_reservation_arguments_must_not_hide_a_fault_or_a_capacity_read() {
    let left = format!("{NEW} {GROW} {OUTPUT} out");
    let right = left.replace("out,1", "out,n+1");
    assert!(compare(&left, &right, "all-success").is_err());
    let inspect = format!("{NEW} {GROW} if vec_capacity(&out)>1 {{return out;}} {OUTPUT} out");
    assert!(compare(&inspect, &inspect.replace("out,1", "out,2"), "all-success").is_err());
    let shared = format!("{NEW} {GROW} if ready {{return out;}} {OUTPUT} out");
    assert!(compare(&left, &shared, "all-success").is_err());
    let inverted = left.replace("!ready", "ready");
    assert!(compare(&left, &inverted, "all-success").is_err());
}

// Each run starts at the same point of the allocation stream. Compare
// observable lengths as well as checking the complete output and capacity
// when the transformation is expected to preserve the allocation schedule.
fn execute(p: &Program, a: FnId, b: FnId, failures: &[u64]) -> [(Value, u64); 2] {
    Interpreter::new(p)
        .unwrap()
        .with_allocation_runner(|run| {
            [a, b].map(|id| {
                let r = run(id, &[Value::int(0, IntTy::Usize)], failures).unwrap();
                assert!(fit::clean_run(&r));
                let Outcome::Returned(value @ Value::Vec(..)) = r.outcome else {
                    panic!("expected a normal vector result");
                };
                (value, r.allocations)
            })
        })
        .unwrap()
}

#[test]
fn strict_elision_preserves_zero_reserve_spare_capacity_and_first_failure() {
    let room = "let space=vec_try_reserve(&mut out,2); if !space {return vec_new();}";
    let zero = "let none=vec_try_reserve(&mut out,0); if !none {return vec_new();}";
    let left = format!("{NEW} {zero} {room} {OUTPUT} {GROW} {OUTPUT} out");
    let right = format!("{NEW} {room} {OUTPUT} {OUTPUT} out");
    let (p, a, b) = pair(&left, &right);
    let proof = prove(&p, a, b, &json!("all")).unwrap();
    assert_eq!(proof["method"], "core-allocation-v1");
    assert_eq!(proof["allocation"], "all");
    assert_eq!(proof["teacher_elided_reservations"], 2);
    assert_eq!(proof["candidate_elided_reservations"], 0);
    assert_eq!(prove(&p, a, b, &json!("all")).unwrap(), proof);
    for failures in [&[][..], &[0], &[1]] {
        let [x, y] = execute(&p, a, b, failures);
        assert_eq!(x, y);
        assert_eq!(x.1, 1);
        let n = if failures == [0] { 0 } else { 2 };
        assert_eq!(x.0, Value::Vec(vec![Value::int(4, IntTy::U8); n], n as u64));
    }
}

// A rejection should have a concrete witness here. In particular, it
// must not be explained by an unrelated parser or signature restriction.
fn required_reservation(a: &str, b: &str, failures: &[u64]) {
    let (p, a, b) = pair(a, b);
    assert!(prove(&p, a, b, &json!("all")).is_err());
    let [(Value::Vec(left, _), _), (Value::Vec(right, _), _)] = execute(&p, a, b, failures) else {
        unreachable!()
    };
    assert_ne!(left, right);
}

#[test]
fn strict_elision_cannot_reuse_spent_capacity_or_another_vectors_capacity() {
    let more = "let more=vec_try_reserve(&mut out,1); if !more {return vec_new();}";
    let full = format!("{NEW} {GROW} {OUTPUT}");
    required_reservation(&format!("{full} {more} out"), &format!("{full} out"), &[1]);
    let both = format!("{NEW} let mut other:Vec<u8>=vec_new(); {GROW}");
    let second = more.replace("&mut out", "&mut other");
    required_reservation(
        &format!("{both} {second} {OUTPUT} out"),
        &format!("{both} {OUTPUT} out"),
        &[1],
    );
}

#[test]
fn strict_elision_needs_the_first_failure_to_exit_before_a_retry() {
    let first = "let ok=vec_try_reserve(&mut out,2); if !ok { if n>0 { return vec_new(); } }";
    let end = format!("if vec_capacity(&out)>0 {{ {OUTPUT} }} out");
    required_reservation(
        &format!("{NEW} {first} {GROW} {end}"),
        &format!("{NEW} {first} {end}"),
        &[0],
    );
}

#[test]
fn eliminating_a_redundant_call_keeps_the_earlier_failure_result() {
    let prefix = format!("{NEW} {GROW} {OUTPUT}");
    let grow = "let room=vec_try_reserve(&mut out,2); if !room {return out;}";
    let extra = "let enough=vec_try_reserve(&mut out,1); if !enough {return vec_new();}";
    let left = format!("{prefix} {grow} {extra} {OUTPUT} out");
    let right = format!("{prefix} {grow} {OUTPUT} out");
    let proof = compare(&left, &right, "all").unwrap();
    assert_eq!(proof["teacher_elided_reservations"], 1);
    // Only a failed second growth distinguishes a partial result from
    // a fresh empty vector. Success-only proofs cannot see this change.
    let changed = right.replace("return out;", "return vec_new();");
    assert!(compare(&left, &changed, "all-success").is_ok());
    required_reservation(&left, &changed, &[1]);
}
