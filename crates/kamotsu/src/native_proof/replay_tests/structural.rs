use super::*;
use ukehi::term::{and, eq, infix, int, le, lt, not, seq_get, seq_len, Carrier, Op, Term};
use ukehi::Goal;

const CONSTRUCT: &str = r#"
#[derive(Copy)]
struct Pair { left: u8, right: u8 }
spec fn pair(x: u8, y: u8) -> Pair { Pair { left: y, right: x } }
spec fn bytes(x: u8, y: u8) -> [u8; 2] { [y, x] }
fn test(x: u8, y: u8, p: Pair, b: [u8; 2])
    requires p.left == y && p.right == x
    requires b[0] == y && b[1] == x
{
    assert CLAIM;
}
fn main() {}
"#;

const PARTIAL: &str = r#"
spec fn bounded(n: int) -> int
    requires n >= 0
    decreases n
{
    let ok = forall |i in 0..n| i >= 0;
    if n == 0 { 7 } else if ok { bounded(n - 1) } else { 9 }
}
fn test(n: u8)
    requires n == 0
{
    assert bounded(n as int) == 7;
}
fn main() {}
"#;

const GUARDED: &str = r#"
spec fn test_digit(n: int, limit: int) -> bool { n <= limit }
spec fn fits(n: int, limit: int) -> bool
    requires n >= 0
    decreases n
{
    if n == 0 { true } else { test_digit(n, limit) && fits(n - 1, limit) }
}
fn test(n: u8, limit: u8, b: bool)
    requires n > 0
    requires n <= limit
    requires b == fits(n as int, limit as int)
{
    assert b == fits(n as int - 1, limit as int);
}
fn main() {}
"#;
const PREFIX: &str = r#"
fn test(dst: &mut [u8], src: &[u8], i: usize)
    requires i < dst.len() && i < src.len()
    requires dst.subrange(0,i) == src.subrange(0,i)
    ensures dst.subrange(0,i+1) == src.subrange(0,i+1)
{
    dst[i] = src[i];
}
fn main() {}
"#;
const FUNCTION: &str = r#"
spec fn offset(seed: int, i: int) -> int { (seed + i) % 256 }
spec fn written(s: Seq<u8>, seed: int, n: int) -> bool {
    n <= s.len() && forall |j in 0..n| s[j] == offset(seed, j)
}
fn test(a: &[u8], n: usize, m: usize, x: u8, y: u8)
    requires n <= a.len()
    requires m <= n
    requires x == y
    requires forall |i in 0..n| a[i] == offset(x as int, i)
{
    assert written(a, y as int, m as int);
}
fn main() {}
"#;
const TAIL: &str = r#"
fn test(a: &[u8], i: usize, n: usize, b: bool)
    requires i < n && n <= a.len()
    requires a[i] == 0
    requires b == (n > 0 && (forall |j in i..n| a[j] == 0))
{
    assert b == (n > 0 && (forall |k in i+1..n| a[k] == 0));
}
fn main() {}
"#;
const RETURN: &str = r#"
fn test(dst: &mut [u8], src: &[u8], at: usize) -> Option<usize>
    requires at < dst.len()
    requires src.len() == 1
    ensures match result {
        Some(n) => at <= n && n <= dst.len() && dst[at] == src[0]
            && (forall |i in 0..dst.len()| (i < at || i >= n) ==> dst[i] == old(dst)[i]),
        None => dst == old(dst),
    }
{
    dst[at] = src[0];
    Some(at + 1)
}
fn main() {}
"#;
fn assertion(g: &Generated) -> &Goal {
    &g.obligations
        .list
        .iter()
        .find(|o| o.class == Class::Assert)
        .expect("test assertion")
        .goal
}

#[test]
fn constructor_equations_compare_every_field_and_include_the_array_length() {
    for (claim, correct, wrong) in [
        ("pair(x, y) == p", "right: x", "right: y"),
        ("b == bytes(x, y)", "[y, x]", "[x, y]"),
    ] {
        let src = CONSTRUCT.replace("CLAIM", claim);
        let (g, d) = generate(&src);
        let goal = assertion(&g);
        let [x, y, p, b] = goal
            .binders
            .iter()
            .map(|v| v.bv.var())
            .collect::<Vec<_>>()
            .try_into()
            .unwrap();
        let expected = if claim.starts_with("pair") {
            and(
                eq(Term::Proj(Box::new(p.clone()), "f_left".into()), y),
                eq(Term::Proj(Box::new(p), "f_right".into()), x),
            )
        } else {
            and(
                eq(seq_len(b.clone()), int(2)),
                and(eq(seq_get(b.clone(), int(0)), y), eq(seq_get(b, int(1)), x)),
            )
        };
        assert_eq!(d.recursive_equations(goal).unwrap().claim, expected);
        let unfolded = d.outer_equation(goal).unwrap();
        assert_eq!(unfolded.hyps, goal.hyps);
        assert!(d.outer_equation(&unfolded).is_none());
        exercise(
            &src,
            &src.replace(correct, wrong),
            Class::Assert,
            Translation::Recursive,
        );
    }
}

#[test]
fn a_quantified_let_stays_local_and_each_return_equation_keeps_its_domain_guard() {
    let (g, d) = generate(PARTIAL);
    let input = assertion(&g);
    let result = d.recursive_equations(input).unwrap();
    let [n, call, alias] = result
        .binders
        .iter()
        .map(|v| v.bv.var())
        .collect::<Vec<_>>()
        .try_into()
        .unwrap();
    let domain = infix(Op::Ge, n.clone(), int(0));
    assert_eq!(result.claim, domain);
    let [binding, yes, no] = &result.hyps[input.hyps.len()..] else {
        panic!("{result:?}")
    };
    let Term::Infix(Op::Eq, l, r) = &binding.term else {
        panic!()
    };
    assert_eq!(**l, alias);
    let Term::App(f, args) = r.as_ref() else {
        panic!()
    };
    assert_eq!(**f, Term::Const("Makoto.toBool"));
    let [Term::Forall(i, Carrier::Int, body)] = args.as_slice() else {
        panic!()
    };
    assert_eq!(
        **body,
        ukehi::term::imp(
            and(le(int(0), i.var()), lt(i.var(), n)),
            infix(Op::Ge, i.var(), int(0))
        )
    );
    assert_eq!(
        yes.term,
        ukehi::term::imp(domain.clone(), eq(call.clone(), int(7)))
    );
    assert_eq!(no.term, ukehi::term::imp(not(domain), eq(call, int(0))));
    exercise(
        PARTIAL,
        &PARTIAL.replace("{ 7 }", "{ 8 }"),
        Class::Assert,
        Translation::Recursive,
    );
}

#[test]
fn removing_a_recursive_predicate_step_needs_the_test_for_that_step() {
    // At n = 1, limit = 0 the tail holds but the full predicate fails.
    exercise(
        GUARDED,
        &GUARDED.replace("requires n <= limit", "requires n <= limit as int + 1"),
        Class::Assert,
        Translation::Recursive,
    );
}
#[test]
fn a_store_extends_only_the_agreeing_prefix() {
    exercise(
        PREFIX,
        &PREFIX.replace("src[i];", "src[0];"),
        Class::Postcondition,
        Translation::Recursive,
    );
    exercise(
        PREFIX,
        &PREFIX.replace("dst.subrange(0,i) == src.subrange(0,i)", "true"),
        Class::Postcondition,
        Translation::Recursive,
    );
}

#[test]
fn restricting_a_pointwise_contract_requires_both_containment_and_matching_arguments() {
    let (g, d) = generate(FUNCTION);
    let goal = assertion(&g);
    let expanded = d.outer_predicate(goal).unwrap();
    assert_eq!(expanded.hyps, goal.hyps);
    assert_ne!(expanded.claim, goal.claim);
    assert!(d.outer_predicate(&expanded).is_none());
    for premise in ["m <= n", "x == y"] {
        exercise(
            FUNCTION,
            &FUNCTION.replace(premise, "true"),
            Class::Assert,
            Translation::Recursive,
        );
    }
}

#[test]
fn dropping_a_universal_endpoint_needs_its_cell_fact() {
    exercise(
        TAIL,
        &TAIL.replace("requires a[i] == 0", "requires a[i] == 1"),
        Class::Assert,
        Translation::Recursive,
    );
}

#[test]
fn a_successful_return_must_preserve_both_sides_of_the_written_interval() {
    for boundary in ["i < at", "i >= n"] {
        let wider = if boundary == "i < at" {
            "i <= at"
        } else {
            "i >= at"
        };
        exercise(
            RETURN,
            &RETURN.replace(boundary, wider),
            Class::Postcondition,
            Translation::FrameReturn,
        );
    }
}

const NESTED: &str = r#"
spec fn repeated(n: int, x: [u8; 2], y: [u8; 2]) -> [u8; 2]
    requires n >= 0
    decreases n
{
    if n == 0 { x } else { repeated(n - 1, y, x) }
}
spec fn choose(n: int, x: [u8; 2], y: [u8; 2]) -> [u8; 2]
    requires n >= 0
{
    let swapped = repeated(n, y, x);
    if n > 1 { swapped } else { repeated(0, x, y) }
}
fn test(n: u8, x: [u8; 2], y: [u8; 2]) {
    assert forall |i in 0..2| 0 <= choose(n as int,x,y)[i] <= 255;
}
fn main() {}
"#;
const DECODE: &str = r#"
#[derive(Copy)]
struct Packed { a: u8, b: u8 }
spec fn unpack(x: Packed, on: bool) -> int {
    if on { x.a as int + 256 * x.b as int } else { -1 }
}
fn test(x: Packed, on: bool)
    requires x.a == 1
    requires unpack(x,on) == 513
{
    assert on && x.a == 1 && x.b == 2;
}
fn main() {}
"#;
const IMPOSSIBLE: &str = r#"
#[derive(Copy)]
struct Packed { a: u8, b: u8 }
fn test(x: Option<Packed>)
    requires match x {
        Some(p) => p.a == 7 && p.b == 8 && p.a as int + p.b as int == 14,
        None => true,
    }
{
    assert match x { Some(_) => false, None => true };
}
fn main() {}
"#;
const PROBE: &str = r#"
fn test(a: u8, b: u8, yes: bool)
    requires (if yes { a as int + 2 } else { b as int - 1 }) == 257
    requires b == 1
{
    assert yes && a == 255;
}
fn main() {}
"#;
const MUTUAL: &str = r#"
spec fn shifted(x:int) -> int { if x < 8 { x + 1 } else { x - 1 } }
spec fn valid(n:int,x:int)->bool
    requires n >= 0
    decreases n
{ if n == 0 {true} else { shifted(x) > 0 && valid(n - 1,x) } }
fn test(n:u8,x:u8,b:bool)
    requires n > 0
    requires b == valid(n as int,x as int)
{ assert b == valid(n as int - 1,x as int); }
fn main() {}
"#;
#[test]
fn impossible_some_needs_inconsistent_fields() {
    exercise(
        IMPOSSIBLE,
        &IMPOSSIBLE.replace("== 14", "== 15"),
        Class::Assert,
        Translation::ConcreteEncodings,
    );
}

#[test]
fn conditional_inverse_requires_the_other_return_to_be_excluded() {
    exercise(
        PROBE,
        &PROBE.replace("b as int - 1", "b as int + 256"),
        Class::Assert,
        Translation::ConcreteEncodings,
    );
}

#[test]
fn recursive_predicate_uses_both_pieces_of_the_scalar_helper() {
    exercise(
        MUTUAL,
        &MUTUAL.replace("x + 1", "x - 1"),
        Class::Assert,
        Translation::Recursive,
    );
}
const ENUM: &str = r#"
enum Width { One, Two, Four }
fn test(w:Width,x:u8)
    requires match w { Width::One => x == 1, Width::Two => x == 2, Width::Four => x == 4 }
{
    assert match w { Width::One => x < 2, Width::Two => x < 3, Width::Four => x < 5 };
}
fn main() {}
"#;
const TRANSPORT: &str = r#"
spec fn first(s: Seq<u8>) -> int { if s.len() > 0 { s[0] as int } else { 0 } }
fn test(dst: &mut [u8], x: u8) -> Option<usize>
    requires dst.len() >= 2
    requires first(dst) == x
    ensures match result {
        Some(n) => n < dst.len() && first(dst) == x,
        None => dst == old(dst),
    }
{
    dst[1] = 42;
    Some(1)
}
fn main() {}
"#;

#[test]
fn the_last_enum_constructor_must_have_its_own_case() {
    let (g, d) = generate(ENUM);
    for rule in [
        Translation::Cases,
        Translation::CaseComponents,
        Translation::Control,
    ] {
        assert_eq!(component_goals(rule, assertion(&g), &d).unwrap().len(), 3);
        exercise(ENUM, &ENUM.replace("x < 5", "x < 4"), Class::Assert, rule);
    }
}

#[test]
fn transporting_a_read_across_a_store_requires_disjoint_cells() {
    exercise(
        TRANSPORT,
        &TRANSPORT.replace("dst[1] =", "dst[0] ="),
        Class::Postcondition,
        Translation::FrameReturn,
    );
}

#[test]
fn conditional_array_suppliers_discharge_domains_before_using_return_properties() {
    for step in [1, 2] {
        let src = NESTED.replace("n - 1", &format!("n - {step}"));
        let (g, d) = generate(&src);
        let goals = d.recursive_induction_goals(assertion(&g)).unwrap();
        let [base, domain, recursive, left_domain, left, right_domain, right, caller] =
            goals.as_slice()
        else {
            panic!("{goals:?}")
        };
        assert_eq!(base.hyps[0].term, domain.hyps[0].term);
        assert_eq!(domain.hyps.len(), 2);
        let n = domain.binders[0].bv.var();
        assert_eq!(
            domain.claim,
            infix(Op::Ge, infix(Op::Sub, n, int(step)), int(0))
        );
        // n=1 is on the recursive branch and refutes the larger step.
        let leaves = sequent::components(domain, &d).unwrap();
        assert_eq!(
            leaves.iter().all(|leaf| [
                Translation::Direct,
                Translation::Bounds,
                Translation::Congruence,
                Translation::Focused
            ]
            .iter()
            .any(|&r| witness(r, &d, leaf).is_ok())),
            step == 1
        );
        assert_eq!(recursive.hyps[..2], domain.hyps);
        assert_eq!(
            recursive.hyps[2].origin,
            "well-founded induction hypothesis for this smaller call"
        );
        for (pre, post) in [(left_domain, left), (right_domain, right)] {
            assert_eq!(pre.hyps.len(), 2);
            assert_eq!(post.hyps[..2], pre.hyps);
            assert_eq!(post.hyps[2].origin, "result after replay of its domain");
        }
        assert_eq!(
            right_domain.hyps[1].term,
            not(left_domain.hyps[1].term.clone())
        );
        assert_ne!(left_domain.claim, right_domain.claim);
        let Term::Infix(Op::And, len, elements) = &caller.hyps.last().unwrap().term else {
            panic!("{caller:?}")
        };
        assert_eq!(
            **len,
            eq(seq_len(caller.binders.last().unwrap().bv.var()), int(2))
        );
        assert!(matches!(
            elements.as_ref(),
            Term::Forall(_, Carrier::Int, _)
        ));
    }
}

#[test]
fn a_packed_observation_determines_the_other_digit_only_at_the_right_scale() {
    exercise(
        DECODE,
        &DECODE.replace("256 *", "128 *"),
        Class::Assert,
        Translation::ConcreteEncodings,
    );
}
