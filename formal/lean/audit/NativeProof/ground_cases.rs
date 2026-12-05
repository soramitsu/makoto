// Compile against Ukehi itself and print both sides through its actual term printer.
use ukehi::term::{
    and, app, eq, imp, infix, int, le, lt, nat, seq_get, seq_len, term_text, Bv, Carrier, Op, Term,
};
use ukehi::{DefinitionBodies, Goal, GoalBinder, Hyp};

fn call(name: &'static str, args: Vec<Term>) -> Term {
    app(Term::Const(name), args)
}

fn boolean(b: bool) -> Term {
    if b {
        Term::BTrue
    } else {
        Term::BFalse
    }
}

fn closed(t: &Term) -> Term {
    let mut goal = Goal {
        binders: vec![],
        hyps: vec![],
        claim: t.clone(),
    };
    DefinitionBodies::default().compute(&mut goal);
    goal.claim
}

fn word(name: &'static str, w: u32, signed: bool, a: i128, b: i128) -> Term {
    call(name, vec![nat(w), boolean(signed), int(a), int(b)])
}

fn observed(t: Term) {
    let result = closed(&t);
    assert_ne!(t, result, "closed term failed to evaluate");
    let source = term_text(&t).unwrap();
    let target = term_text(&result).unwrap();
    let proof = if source.starts_with("Makoto.Seq.len (List.replicate") {
        "by rw [Makoto.Seq.len, List.length_replicate]; decide"
    } else if source.starts_with("Makoto.Seq.get (List.replicate") {
        "by rw [←NativeProof.GroundValues.repeated_read]; decide"
    } else { "by decide" };
    println!("example : ({source}) = ({target}) := {proof}");
}

fn context(select: bool, rhs: Term, expected: i128, positive: bool) {
    let bv = Bv::new("x");
    let mut goal = Goal {
        binders: vec![GoalBinder {
            bv: bv.clone(),
            carrier: Carrier::Int,
            source: String::new(),
        }],
        hyps: vec![Hyp {
            term: eq(bv.var(), rhs),
            origin: String::new(),
        }],
        claim: eq(bv.var(), int(expected)),
    };
    let defs = DefinitionBodies::default();
    let progress = if select {
        defs.evaluate_encodings(&mut goal)
    } else {
        defs.evaluate_context(&mut goal)
    };
    assert!(progress);
    assert_eq!(goal.claim, if positive { Term::True } else { Term::False });
}

fn main() {
    for name in ["Makoto.band", "Makoto.bor", "Makoto.bxor"] {
        for (w, s, a, b) in [
            (0, true, -1, 1),
            (1, true, 1, 0),
            (7, false, -3, 34),
            (8, true, 128, 0),
            (35, true, -3, 42),
            (64, false, i128::MIN, i128::MAX),
            (64, true, 1i128 << 63, 15),
        ] {
            observed(word(name, w, s, a, b));
        }
    }
    for w in 0..=64 {
        for s in [false, true] {
            for a in [i128::MIN, -257, -1, 1, 128, i128::MAX] {
                for b in [-129i128, 0, 127, i128::MAX] {
                    let m = 1u128 << w;
                    for name in ["Makoto.band", "Makoto.bor", "Makoto.bxor"] {
                        let (x, y) = (a as u128, b as u128);
                        let raw = match name {
                            "Makoto.band" => x & y,
                            "Makoto.bor" => x | y,
                            _ => x ^ y,
                        } % m;
                        let signed = if s && w > 0 && raw >= m / 2 {
                            raw as i128 - m as i128
                        } else {
                            raw as i128
                        };
                        assert_eq!(closed(&word(name, w, s, a, b)), int(signed));
                    }
                }
            }
        }
    }
    for (a, b) in [(-7, -3), (-7, 3), (7, -3), (7, 0)] {
        for n in ["Int.tdiv", "Int.tmod"] {
            observed(call(n, vec![int(a), int(b)]));
        }
        for op in [Op::Div, Op::Mod] {
            observed(infix(op, int(a), int(b)));
        }
    }
    for k in [-30, 0, 4, 126] {
        observed(call("Makoto.pow2", vec![int(k)]));
    }
    let list = Term::ListLit(Carrier::Int, vec![int(7), int(8), int(9)]);
    for (lo, hi) in [(-9, 2), (4, -1), (1, 10), (1, 1)] {
        observed(call(
            "Makoto.Seq.subrange",
            vec![list.clone(), int(lo), int(hi)],
        ));
    }
    for offset in [-9, 0, 2, 3, 1i128 << 100] {
        observed(seq_get(list.clone(), int(offset)));
        observed(call(
            "Makoto.Seq.update",
            vec![list.clone(), int(offset), int(-8)],
        ));
    }
    observed(call("Makoto.Seq.push", vec![list.clone(), int(-1)]));
    observed(call("Makoto.Seq.concat", vec![list.clone(), list.clone()]));
    for n in [0, 3, 4095, 4096, 10_000] {
        let rep = call("List.replicate", vec![nat(n), int(-2)]);
        observed(seq_len(rep.clone()));
        for j in [-1, n - 1, n] {
            observed(seq_get(rep.clone(), int(j)));
        }
    }
    for select in [false, true] {
        context(select, word("Makoto.bor", 8, true, 128, 0), -128, true);
        context(select, word("Makoto.bor", 8, true, 128, 0), 128, false);
    }
    let failed = word("Makoto.bor", 65, false, 0, 1);
    assert_eq!(closed(&failed), failed);
    for t in [
        infix(Op::Add, int(i128::MAX), int(1)),
        call("Int.tmod", vec![int(i128::MIN), int(-1)]),
        infix(Op::Div, int(i128::MIN), int(-1)),
        call("Makoto.pow2", vec![int(127)]),
    ] {
        assert_eq!(closed(&t), t);
    }
    // Bounded integers have a false default outside the guard for ∃, true for ∀.
    for all in [false, true] {
        for (a, b, p, expected) in [(2, 2, 0, all), (0, 3, 2, true), (0, 3, -1, false)] {
            let x = Bv::new("i");
            let range = and(le(int(a), x.var()), lt(x.var(), int(b)));
            let predicate = if all {
                le(x.var(), int(p))
            } else {
                eq(x.var(), int(p))
            };
            let t = if all {
                Term::Forall(x, Carrier::Int, Box::new(imp(range, predicate)))
            } else {
                Term::Exists(x, Carrier::Int, Box::new(and(range, predicate)))
            };
            assert_eq!(closed(&t), if expected { Term::True } else { Term::False });
        }
    }
}
