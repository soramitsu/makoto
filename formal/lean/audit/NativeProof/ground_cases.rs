// Compile against Ukehi itself and print both sides through its actual term printer.
use ukehi::term::{
    and, app, eq, imp, infix, int, le, lt, nat, seq_get, seq_len, term_text, Bv, Carrier, Op, Term,
};
use ukehi::{Class, DefinitionBodies, Goal, GoalBinder, Hyp, Rules};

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

// Compare the production reducer with fully materialized vectors. This
// includes edits exactly at the two storage thresholds and on either side
// of clipped slice endpoints. No released term or assumption is generated.
fn edited_buffers() {
    let write = |s, i, x| call("Makoto.Seq.update", vec![s, int(i), int(x)]);
    let observe = |s: &Term, plain: &[i128], i: i128| {
        let expected = usize::try_from(i).ok().and_then(|u| plain.get(u)).copied().unwrap_or(0);
        assert_eq!(closed(&seq_get(s.clone(), int(i))), int(expected));
    };
    for n in [4096usize, 4097, 8193, 65535] {
        let end = n as i128;
        let mut plain = vec![-7; n];
        let mut s = call("List.replicate", vec![nat(n), int(-7)]);
        let mut seed = 1729u64;
        for j in 0..64 {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            let i = match j {
                0 => 0,
                1 => n - 1,
                2 => n / 2,
                _ => (seed >> 32) as usize % n,
            };
            plain[i] = if j % 11 == 4 { -7 } else { i128::from(j) + 100 };
            s = write(s, i as i128, plain[i]);
            for index in [-1, 0, i as i128, n as i128 / 2, end - 1, end] {
                observe(&s, &plain, index);
            }
        }
        for (a, b) in [(-9, 4), (end - 3, end + 1), (1, 4096), (1, 4097),
                       (17, end), (end, 0), (end / 2, end / 2 + 5)] {
            let part = call("Makoto.Seq.subrange", vec![s.clone(), int(a), int(b)]);
            let reference: Vec<_> = plain.iter().enumerate()
                .filter(|(i, _)| (a..b).contains(&(*i as i128))).map(|(_, &x)| x).collect();
            assert_eq!(closed(&seq_len(part.clone())), int(reference.len()));
            for i in [-1, 0, 1, 2, reference.len() as i128 - 1, reference.len() as i128] {
                observe(&part, &reference, i);
            }
        }
        let restored = write(write(s.clone(), 0, 1234), 0, plain[0]);
        assert_eq!(closed(&eq(s.clone(), restored)), Term::True);
        assert_eq!(closed(&eq(s.clone(), write(s, 0, 1234))), Term::False);
    }
}

// Contracts of BigInt and BigUint functions and closed examples of them. An
// exponent of 60 or 120 stands for that many zeros, and 597 for 59 zeros and
// a 7. The bounded evaluator alone refuses every claim with such a literal.
// The bodies are never proved here.
const EXACT: &str = "
pub fn quotient(x: BigInt, y: BigInt) -> BigInt ensures result == x / y;
example quotient(-7e60, 3e60) admits -3;
example quotient(7e60, -3e60) admits -2;
example quotient(-7e60, -3e60) admits 3;
example quotient(-7e60, 3e60) admits -2;
example quotient(1e60, 0) admits 0;
pub fn remainder(x: BigInt, y: BigInt) -> BigInt ensures result == x % y;
example remainder(-7e60, 3e60) admits 2e60;
example remainder(-7e60, -3e60) admits 2e60;
example remainder(-7e60, 3e60) admits -1e60;
pub fn sum(x: BigInt, y: BigInt) -> BigUint ensures result == x + y;
example sum(1e60, 7) admits 1e597;
example sum(1e60, 7) forbids 1e60;
pub fn difference(x: BigInt, y: BigInt) -> BigInt ensures result == x - y;
example difference(-7, 1e60) admits -1e597;
example difference(-7, 1e60) admits 1e597;
pub fn product(x: BigInt, y: BigInt) -> BigInt ensures result == x * y;
example product(1e60, -3e60) admits -3e120;
pub fn least(x: BigInt, y: BigInt) -> BigInt
    ensures result <= x && result <= y && (result == x || result == y);
example least(-1e60, 1e60) admits -1e60;
example least(-1e60, 1e60) forbids 1e60;
pub fn between(x: BigInt, y: BigInt) -> BigInt
    ensures result > x && result >= x && result < y && result != y;
example between(-1e60, 1e60) admits 0;
example between(-1e60, 1e60) forbids 1e60;
pub fn chosen(x: BigInt, y: BigInt) -> BigInt ensures result == if x < y { x } else { y };
example chosen(-1e60, 1e60) admits -1e60;
example chosen(1e60, 3) forbids 1e60;
";
const BODIES: &str = "
pub fn quotient(x: BigInt, y: BigInt) -> BigInt { x }
pub fn remainder(x: BigInt, y: BigInt) -> BigInt { x }
pub fn sum(x: BigInt, y: BigInt) -> BigUint { 0 }
pub fn difference(x: BigInt, y: BigInt) -> BigInt { x }
pub fn product(x: BigInt, y: BigInt) -> BigInt { x }
pub fn least(x: BigInt, y: BigInt) -> BigInt { x }
pub fn between(x: BigInt, y: BigInt) -> BigInt { x }
pub fn chosen(x: BigInt, y: BigInt) -> BigInt { x }
";

fn example_goals(spec: &str, body: &str) -> (DefinitionBodies, Vec<Goal>) {
    let zeros = |n| "0".repeat(n);
    let spec = spec.replace("e120", &zeros(120)).replace("e60", &zeros(60)).replace("e597", &(zeros(59) + "7"));
    let body = format!("fn main() {{}}\n{body}");
    let files = [("src/main.mkt", body.as_bytes()), ("src/main.spec.mkt", spec.as_bytes())];
    let checked = makoto_front::check_linked_package_as(
        makoto_front::LanguageProfile::V0_2, &files,
        &makoto_front::Options { package: "exact".into(), granted: Some(Default::default()) }, &[],
    ).unwrap_or_else(|d| panic!("{}", d.render(&makoto_front::source_map(&files))));
    let goals = ukehi::enumerate_with(&checked.program, Rules::V2).unwrap().list.into_iter()
        .filter(|o| o.class == Class::Example).map(|o| o.goal).collect();
    (DefinitionBodies::from_program(&checked.program).unwrap(), goals)
}

fn computed(defs: &DefinitionBodies, goal: &Goal) -> Term {
    let mut goal = goal.clone();
    defs.compute(&mut goal);
    goal.claim
}

fn exact_examples() {
    let (defs, goals) = example_goals(EXACT, BODIES);
    let mut refused = 0;
    for goal in goals {
        let source = term_text(&goal.claim).unwrap();
        // With a premise, or without the source example, only the bounded
        // evaluator runs.
        let bounded = computed(&DefinitionBodies::default(), &goal);
        let mut open = goal.clone();
        open.hyps.push(Hyp { term: eq(int(1), int(1)), origin: String::new() });
        assert_eq!(computed(&defs, &open), bounded, "{source}");
        if !source.contains(&"0".repeat(59)) {
            continue;
        }
        assert_eq!(bounded, goal.claim, "{source}");
        let result = computed(&defs, &goal);
        if result == goal.claim {
            refused += 1;
            continue;
        }
        assert!(matches!(result, Term::True | Term::False), "{result:?}");
        println!("example : ({source}) = ({}) := by decide +kernel", term_text(&result).unwrap());
    }
    assert_eq!(refused, 1, "only the zero divisor is outside the fold");
    // A claim about machine words must not reach the exact fold, even beside
    // a selected example and when its mathematical product leaves i128.
    let (defs, goals) = example_goals(
        "pub fn wide(x: u128) -> u128 ensures result * x > 0;
        example wide(170141183460469231731687303715884105728) admits 3;
        pub fn same(x: BigInt) -> BigInt ensures result == x;
        example same(5) admits 5;",
        "pub fn wide(x: u128) -> u128 { x }
        pub fn same(x: BigInt) -> BigInt { x }",
    );
    let words: Vec<_> = goals.into_iter()
        .filter(|g| term_text(&g.claim).unwrap().contains("170141183460469231731687303715884105728")).collect();
    assert_eq!(words.len(), 2, "one range claim and one contract claim");
    for goal in words {
        let result = computed(&defs, &goal);
        assert_eq!(result, computed(&DefinitionBodies::default(), &goal));
        assert!(!matches!(result, Term::True | Term::False), "{result:?}");
    }
}

fn main() {
    edited_buffers();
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
    exact_examples();
}
