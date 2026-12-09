use super::*;

const PROOFS: &str = r#"
lemma down(n: int)
    requires n >= 0
    ensures n + 1 > 0
    decreases n
{
    if n > 0 { down(n - 1); }
}
lemma use_down(o: Option<u8>)
    ensures true
{
    match o {
        Some(v) => {
            let n = v as int;
            down(n);
            assert n >= 0 by { assert n + 1 > 0; };
        },
        None => { assert true; },
    }
    assert true;
}
"#;
const REFINED: &str = r#"
type Digit = u8 where self < 10;
type Positive = Digit where self > 0;
fn digit(x: u16) -> Positive {
    let y: Digit = x as u8;
    y
}
fn trunc(x: u16) -> Positive {
    let y: Digit = x as% u8;
    y
}
fn main() {}
"#;
const LOOP: &str = r#"
fn scan(a: &mut [u8], flag: Option<u8>)
    ensures a.len() == old(a).len()
{
    let mut i: usize = 0;
    while i < a.len()
        invariant i <= a.len()
        decreases a.len() - i
    {
        let v = match flag {
            Some(x) => x,
            None => a[i],
        };
        if v > 0 { a[i] = v; }
        i = i + 1;
    }
}
fn main() {}
"#;
const QUANT: &str = r#"
spec fn ordered(s: Seq<u8>) -> bool {
    forall |i in 0..s.len(), j in i + 1..s.len()| s[i] <= s[j]
}
fn main() {}
"#;
#[test]
fn a_recursive_lemma_call_checks_descent_and_exports_only_guarded_conclusions() {
    let os = obligations("fn main() {}", PROOFS);
    let [step] = goals(&os, "main::down", Class::Termination)
        .try_into()
        .unwrap();
    let [n] = variables(step);
    assert_eq!(
        step.claim,
        and(
            le(int(0), n.clone()),
            lt(infix(Op::Sub, n.clone(), int(1)), n)
        )
    );
    let [pre] = goals(&os, "main::use_down", Class::Precondition)
        .try_into()
        .unwrap();
    let [outer, inner, none, joined] = goals(&os, "main::use_down", Class::Assert)
        .try_into()
        .unwrap();
    let [opt, payload, local] = variables(pre);
    let tag = eq(app1("Option.isSome", opt.clone()), Term::BTrue);
    assert_fact(pre, tag.clone());
    assert_fact(pre, eq(opt, app1("some", payload.clone())));
    assert_fact(pre, eq(local.clone(), payload));
    assert_eq!(pre.claim, infix(Op::Ge, local.clone(), int(0)));
    let conclusion = infix(Op::Gt, infix(Op::Add, local, int(1)), int(0));
    assert_eq!(inner.claim, conclusion);
    assert_eq!(outer.claim, pre.claim);
    assert_fact(outer, conclusion.clone());
    assert_fact(joined, imp(tag.clone(), conclusion.clone()));
    assert_fact(joined, imp(tag, outer.claim.clone()));
    for goal in [pre, none, joined] {
        assert!(!goal.hyps.iter().any(|h| h.term == conclusion));
    }
}

#[test]
fn wrapping_changes_the_cast_value_but_retains_each_refinement() {
    let os = obligations(REFINED, "");
    for (name, wrap) in [("main::digit", false), ("main::trunc", true)] {
        let [digit, positive, low, high] = goals(&os, name, Class::Refinement).try_into().unwrap();
        let [x, cast] = variables(digit);
        let overflow = goals(&os, name, Class::Overflow);
        let expected = if wrap {
            assert!(overflow.is_empty());
            infix(Op::Mod, x, int(256))
        } else {
            assert_eq!(overflow.len(), 1);
            assert_eq!(
                overflow[0].claim,
                and(le(int(0), x.clone()), le(x.clone(), int(255)))
            );
            x
        };
        assert_fact(digit, eq(cast.clone(), expected));
        assert_eq!(digit.claim, lt(cast, int(10)));
        let y = positive.binders.last().unwrap().bv.var();
        assert_eq!(positive.claim, infix(Op::Gt, y, int(0)));
        let returned = low.binders.last().unwrap().bv.var();
        assert_eq!(low.claim, lt(returned.clone(), int(10)));
        assert_eq!(high.claim, infix(Op::Gt, returned, int(0)));
    }
}

#[test]
fn the_loop_exit_keeps_the_length_frame_but_discards_body_only_values() {
    let os = obligations(LOOP, "");
    let [entry] = goals(&os, "main::scan", Class::InvariantEntry)
        .try_into()
        .unwrap();
    let [back] = goals(&os, "main::scan", Class::InvariantPreserved)
        .try_into()
        .unwrap();
    let [exit] = goals(&os, "main::scan", Class::Postcondition)
        .try_into()
        .unwrap();
    let [read, write] = goals(&os, "main::scan", Class::Bounds).try_into().unwrap();
    assert_eq!(read.claim, write.claim);
    let Term::Infix(Op::Lt, i, len) = &read.claim else {
        panic!()
    };
    let invariant = le(*i.clone(), *len.clone());
    assert_fact(exit, invariant.clone());
    assert_ne!(entry.claim, invariant);
    assert_ne!(back.claim, invariant);
    let old = seq_len(entry.binders[0].bv.var());
    assert_eq!(exit.claim, eq(*len.clone(), old));
    assert_fact(exit, exit.claim.clone());
    let flag = entry.binders[1].bv.var();
    let none = eq(app1("Option.isSome", flag), Term::BFalse);
    assert_fact(read, none.clone());
    for goal in [write, back, exit] {
        assert!(!goal.hyps.iter().any(|h| h.term == none));
    }
    let Term::Infix(Op::Le, next, after) = &back.claim else {
        panic!()
    };
    let Term::App(f, args) = after.as_ref() else {
        panic!()
    };
    assert_eq!(**f, Term::Const("Makoto.Seq.len"));
    for value in [next.as_ref(), &args[0]] {
        assert!(back.binders.iter().any(|b| b.bv.var() == *value));
        assert!(!exit.binders.iter().any(|b| b.bv.var() == *value));
    }
}

#[test]
fn the_second_quantifier_uses_the_first_index_in_its_lower_bound() {
    for op in ["forall", "exists"] {
        let os = obligations(&QUANT.replace("forall", op), "");
        let [first, second] = goals(&os, "main::ordered", Class::SpecWf)
            .try_into()
            .unwrap();
        let [s, i, j] = variables(first);
        let len = seq_len(s);
        assert_eq!(first.claim, in_range(i.clone(), len.clone()));
        assert_eq!(second.claim, in_range(j.clone(), len.clone()));
        assert_eq!(first.hyps, second.hyps);
        assert_fact(first, first.claim.clone());
        assert_fact(
            first,
            and(le(infix(Op::Add, i, int(1)), j.clone()), lt(j, len)),
        );
    }
}
