use super::*;
use crate::native_proof::replay_tests::generate;
use ukehi::term::{and, app1, nat, seq_len};

// Radix four makes all the boundaries visible in two cells. The value seven
// has one marked low digit (4 + 3) and one unmarked high digit (1).
const DIGITS: &str = r#"
spec fn power(b: int, n: int) -> int
    requires b > 0 && n >= 0
    decreases n
{ if n == 0 { 1 } else { b * power(b, n - 1) } }

spec fn marked(s: Seq<u8>, at: int, n: int, b: int, marker: int, v: int) -> bool
    requires b > 0 && n >= 0 && 0 <= at && at + n <= s.len()
    decreases n
{
    if n == 0 { true } else {
        s[at] == marker + v % b && marked(s, at + 1, n - 1, b, marker, v / b)
    }
}

spec fn length(v: int) -> int
    requires v >= 0
    decreases v
{ if v < 4 { 1 } else { 1 + length(v / 4) } }

spec fn shortest(s: Seq<u8>, at: int, v: int) -> bool
    requires v >= 0
    decreases v
{
    0 <= at < s.len() && (if v < 4 { s[at] == v } else {
        s[at] == 4 + v % 4 && shortest(s, at + 1, v / 4)
    })
}
fn main() {}
"#;

fn call(name: &str, args: Vec<Term>) -> Term {
    app(
        Term::SpecFn {
            module: "main".into(),
            name: name.into(),
        },
        args,
    )
}
fn cells(last: i128) -> Term {
    Term::ListLit(Carrier::Int, vec![int(7), int(last)])
}
fn count() -> Term {
    infix(Op::Sub, int(1), int(0))
}
fn marked(s: Term, v: Term) -> Term {
    call("marked", vec![s, int(0), count(), int(4), int(4), v])
}
fn shortest(s: Term, v: Term) -> Term {
    call("shortest", vec![s, int(0), v])
}
fn length(v: Term) -> Term {
    call("length", vec![v])
}
fn byte_cells(s: Term) -> Term {
    let i = Bv::new("i");
    let byte = seq_get(s.clone(), i.var());
    let body = imp(
        le(int(0), i.var()),
        imp(
            lt(i.var(), seq_len(s)),
            and(le(int(0), byte.clone()), le(byte, int(255))),
        ),
    );
    Term::Forall(i, Carrier::Int, Box::new(body))
}
fn goal(facts: Vec<Term>, claim: Term) -> Goal {
    Goal {
        binders: vec![],
        hyps: facts
            .into_iter()
            .map(|term| Hyp {
                term,
                origin: "fixture".into(),
            })
            .collect(),
        claim,
    }
}

#[test]
fn projection_needs_the_same_encoding_and_a_strict_upper_bound_for_one() {
    let (_, defs) = generate(DIGITS);
    let read = seq_get(cells(1), int(1));
    let one = imp(eq(count(), int(1)), eq(read.clone(), int(1)));
    let fixture = |bound| {
        goal(
            vec![
                marked(cells(1), int(3)),
                shortest(cells(1), int(7)),
                eq(length(int(7)), int(2)),
                bound,
            ],
            one.clone(),
        )
    };
    for (bound, expected) in [
        (lt(int(7), int(8)), true),
        (le(int(7), int(7)), true),
        (le(int(7), int(8)), false),
    ] {
        let mut g = fixture(bound);
        project(&mut g, &defs).unwrap();
        let adds = |t: &Term| g.hyps[4..].iter().any(|h| h.term == *t);
        assert!(adds(&lt(count(), length(int(7)))));
        assert!(adds(&imp(lt(int(0), count()), le(int(1), read.clone()))));
        assert_eq!(adds(&one), expected);
    }
    let mut g = fixture(lt(int(7), int(8)));
    g.hyps[1].term = shortest(cells(2), int(7));
    assert_eq!(project(&mut g, &defs), None);
    let (_, wrong) = generate(&DIGITS.replace("v / b", "v / 4"));
    assert_eq!(project(&mut fixture(lt(int(7), int(8))), &wrong), None);
}

fn encoding(s: Term, v: Term) -> (Term, Term) {
    (
        shortest(s, v.clone()),
        eq(length(v), infix(Op::Add, count(), int(1))),
    )
}

#[test]
fn finishing_a_write_preserves_length_but_requires_a_valid_final_digit() {
    let (_, defs) = generate(DIGITS);
    let power = call("power", vec![int(4), count()]);
    let digit = infix(Op::Div, int(7), power);
    let after = app(
        Term::Const("Makoto.Seq.update"),
        vec![cells(0), int(1), digit.clone()],
    );
    let (bytes, size) = encoding(after.clone(), int(7));
    let mut g = goal(
        vec![
            marked(cells(0), int(7)),
            eq(cells(1), after.clone()),
            byte_cells(after.clone()),
        ],
        and(bytes.clone(), size.clone()),
    );
    let laws = construction(&g, &defs).unwrap();
    let guard = [
        le(int(0), int(7)),
        le(int(0), int(0)),
        le(int(0), int(1)),
        lt(int(1), seq_len(cells(0))),
        le(int(0), digit.clone()),
        lt(digit.clone(), int(4)),
        imp(infix(Op::Gt, int(1), int(0)), infix(Op::Gt, digit, int(0))),
    ]
    .into_iter()
    .reduce(and)
    .unwrap();
    assert_eq!(laws.len(), 3);
    assert!(laws.contains(&imp(guard.clone(), bytes)));
    assert!(laws.contains(&imp(guard, size)));
    assert!(laws.contains(&imp(Term::True, eq(seq_len(after), seq_len(cells(0))))));
    let (_, wrong) = generate(&DIGITS.replace("b * power", "4 * power"));
    assert_eq!(construction(&g, &wrong), None);
    g.hyps[2].term = byte_cells(cells(0));
    assert_eq!(construction(&g, &defs), None);
}

#[test]
fn assembling_a_read_needs_alignment_capacity_and_the_exact_mask() {
    let (_, defs) = generate(DIGITS);
    let byte = seq_get(cells(1), int(1));
    let field = |mask| {
        app(
            Term::Const("Makoto.band"),
            vec![nat(8), Term::BFalse, byte.clone(), int(mask)],
        )
    };
    let shift = |bits| infix(Op::Mul, count(), int(bits));
    let high = |mask, bits| infix(Op::Mul, field(mask), app1("Makoto.pow2", shift(bits)));
    let packed = |mask, bits| {
        app(
            Term::Const("Makoto.bor"),
            vec![nat(8), Term::BFalse, int(3), high(mask, bits)],
        )
    };
    let capacity = lt(int(3), call("power", vec![int(4), count()]));
    let fixture = |mask, bits| {
        let (bytes, size) = encoding(cells(1), packed(mask, bits));
        goal(
            vec![
                marked(cells(1), int(3)),
                byte_cells(cells(1)),
                capacity.clone(),
            ],
            and(bytes, size),
        )
    };
    let mut g = fixture(3, 2);
    let laws = construction(&g, &defs).unwrap();
    let guard = [
        le(int(0), int(0)),
        le(int(0), int(1)),
        lt(int(1), seq_len(cells(1))),
        le(int(0), int(3)),
        capacity.clone(),
        le(int(0), byte.clone()),
        lt(byte.clone(), int(4)),
        imp(
            infix(Op::Ne, shift(2), int(0)),
            infix(Op::Ne, field(3), int(0)),
        ),
        le(shift(2), int(8)),
        lt(high(3, 2), int(256)),
    ]
    .into_iter()
    .reduce(and)
    .unwrap();
    let (bytes, size) = encoding(cells(1), packed(3, 2));
    assert_eq!(laws.len(), 2);
    assert!(laws.contains(&imp(guard.clone(), bytes)));
    assert!(laws.contains(&imp(guard, size)));
    assert_eq!(construction(&fixture(7, 2), &defs), None);
    assert_eq!(construction(&fixture(3, 1), &defs), None);
    g.hyps.pop();
    assert_eq!(construction(&g, &defs), None);
}

#[test]
fn terminal_write_rechecks_the_nonzero_guard_against_the_original_context() {
    use crate::native_proof::{kernel, search};
    let (_, defs) = generate(DIGITS);
    let s = Bv::new("bytes");
    let v = Bv::new("value");
    let power = call("power", vec![int(4), count()]);
    let digit = infix(Op::Div, v.var(), power);
    let after = app(
        Term::Const("Makoto.Seq.update"),
        vec![s.var(), int(1), digit.clone()],
    );
    let (bytes, size) = encoding(after.clone(), v.var());
    for minimum in [1, 0] {
        let mut g = goal(
            vec![
                marked(s.var(), v.var()),
                eq(
                    Term::ListLit(Carrier::Int, vec![int(7), digit.clone()]),
                    after.clone(),
                ),
                byte_cells(after.clone()),
                le(int(0), v.var()),
                lt(int(1), seq_len(s.var())),
                le(int(minimum), digit.clone()),
                lt(digit.clone(), int(4)),
            ],
            and(bytes.clone(), size.clone()),
        );
        g.binders = vec![
            ukehi::GoalBinder {
                bv: s.clone(),
                carrier: Carrier::List(Box::new(Carrier::Int)),
                source: "before".into(),
            },
            ukehi::GoalBinder {
                bv: v.clone(),
                carrier: Carrier::Int,
                source: "value".into(),
            },
        ];
        let rows = super::super::construction(&g, &defs);
        let accepted = rows.as_ref().is_some_and(|branches| {
            branches
                .iter()
                .all(|m| search::refute(m).is_some_and(|w| kernel::check(m, &w).unwrap()))
        });
        assert_eq!(accepted, minimum == 1, "{rows:?}");
    }
}
