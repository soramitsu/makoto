// Project the actual Ukehi tree and observed tagged result independently.
use ukehi::term::{app, infix, int, nat, term_text, Bv, Carrier, Op, Term};
use ukehi::{audit_raw_eval, DefinitionBodies, Goal};

fn kind(c: &Carrier) -> &'static str {
    match c {
        Carrier::Int => ".integer",
        Carrier::Bool => ".boolean",
        Carrier::Prop => ".proposition",
        Carrier::Unit => ".unit",
        Carrier::List(e) if **e == Carrier::Int => ".integers",
        _ => ".other",
    }
}

fn args(xs: &[Term]) -> String {
    xs.iter().map(raw).collect::<Vec<_>>().join(", ")
}

fn raw(t: &Term) -> String {
    match t {
        Term::Var(id) => format!("(.var {id})"),
        Term::Const(f) => format!("(.const {f:?})"),
        Term::Int(z) => format!("(.int ({z}))"),
        Term::Nat(n) => format!("(.nat ({n}))"),
        Term::True => "(.prop true)".into(),
        Term::False => "(.prop false)".into(),
        Term::BTrue => "(.bool true)".into(),
        Term::BFalse => "(.bool false)".into(),
        Term::Unit => ".unit".into(),
        Term::App(f, xs) => format!("(.app {} [{}])", raw(f), args(xs)),
        Term::ListLit(c, xs) => format!("(.list {} [{}])", kind(c), args(xs)),
        Term::Not(x) => format!("(.unary .notP {})", raw(x)),
        Term::BNot(x) => format!("(.unary .notB {})", raw(x)),
        Term::Neg(x) => format!("(.unary .neg {})", raw(x)),
        Term::Infix(op, a, b) => format!(
            "(.infixOp .{} {} {})",
            format!("{op:?}").to_lowercase(),
            raw(a),
            raw(b)
        ),
        Term::Let(b, c, r, t) => format!("(.letE {} {} {} {})", b.id, kind(c), raw(r), raw(t)),
        Term::Ite(c, a, b) => format!("(.ite .ordinary {} {} {})", raw(c), raw(a), raw(b)),
        Term::CIte(k, c, a, b) => format!(
            "(.ite (.typed {}) {} {} {})",
            kind(k),
            raw(c),
            raw(a),
            raw(b)
        ),
        Term::Dite(w, c, a, b) => format!(
            "(.ite (.dependent {}) {} {} {})",
            w.id,
            raw(c),
            raw(a),
            raw(b)
        ),
        Term::CDite(k, w, c, a, b) => format!(
            "(.ite (.typedDependent {} {}) {} {} {})",
            kind(k),
            w.id,
            raw(c),
            raw(a),
            raw(b)
        ),
        _ => ".unsupported".into(),
    }
}

fn tagged(t: &Term) -> String {
    match t {
        Term::Int(n) => format!("(.z ({n}))"),
        Term::Nat(n) => format!("(.n {n})"),
        Term::True => "(.p true)".into(),
        Term::False => "(.p false)".into(),
        Term::BTrue => "(.b true)".into(),
        Term::BFalse => "(.b false)".into(),
        Term::Unit => ".unitValue".into(),
        Term::ListLit(Carrier::Int, xs) => {
            let ints = xs
                .iter()
                .map(|x| match x {
                    Term::Int(n) => n.to_string(),
                    _ => "invalidElement".into(),
                })
                .collect::<Vec<_>>()
                .join(",");
            format!("(.xs [{ints}])")
        }
        _ => "outsideFragment".into(),
    }
}

fn record(t: Term, env: &[(u64, Term)]) {
    let result = audit_raw_eval(&t, env);
    let expected = result
        .as_ref()
        .map_or("none".into(), |v| format!("some {}", tagged(v)));
    let outer = env.iter().fold("(fun _ => none)".into(), |e, (i, v)| {
        format!("(assign {e} {i} {})", tagged(v))
    });
    let input = raw(&t);
    println!("example : machine (evaluator (hostInstruction (2^64))) 14 {input} {outer} = {expected} := by decide");
    if env.is_empty() && matches!(result, Some(Term::True | Term::False)) {
        let mut goal = Goal {
            binders: vec![],
            hyps: vec![],
            claim: t,
        };
        DefinitionBodies::default().compute(&mut goal);
        assert_eq!(Some(goal.claim), result);
    }
}

// A second check uses Ukehi's own printer. It addresses binder spellings and
// the generated source operations independently of this observer's AST projection.
fn printed(t: Term) {
    let Some(result) = audit_raw_eval(&t, &[]) else {
        return;
    };
    record(t.clone(), &[]);
    let src = term_text(&t).unwrap();
    let dst = term_text(&result).unwrap();
    let proof = if src.starts_with("Makoto.toBool") {
        "by simp [Makoto.toBool]"
    } else {
        "by first | decide | simp"
    };
    println!("set_option linter.unusedVariables false in\nexample : ({src}) = ({dst}) := {proof}");
}

fn bind(x: &Bv, ty: Carrier, a: Term, b: Term) -> Term {
    Term::Let(x.clone(), ty, a.into(), b.into())
}
fn op(name: &'static str, xs: Vec<Term>) -> Term {
    app(Term::Const(name), xs)
}

fn main() {
    println!("-- Generated from actual Ukehi syntax and Eval::run; each expected value is observed independently.");
    println!("import audit.NativeProof.RawGroundReify\nopen NativeProof.RawGround\nset_option maxRecDepth 4096\nset_option maxHeartbeats 1000000");
    let x = Bv::new("duplicateName");
    let y = Bv::new("duplicateName");
    let w = Bv::witness();
    for t in [
        Term::True,
        Term::False,
        Term::BTrue,
        Term::BFalse,
        Term::Unit,
        int(-72),
        nat(7),
        Term::Hole,
        int(i128::MIN),
        Term::Nat((-1).into()),
    ] {
        record(t, &[]);
    }
    for op in [
        Op::Add,
        Op::Sub,
        Op::Mul,
        Op::Div,
        Op::Mod,
        Op::Eq,
        Op::Ne,
        Op::Lt,
        Op::Le,
        Op::Gt,
        Op::Ge,
        Op::And,
        Op::Or,
        Op::Imp,
        Op::Iff,
    ] {
        record(infix(op, int(-7), int(3)), &[]);
        record(infix(op, Term::False, Term::True), &[]);
    }
    for t in [
        infix(Op::Add, int(i128::MAX), int(1)),
        Term::Neg(int(i128::MIN).into()),
        Term::Neg(int(32).into()),
        Term::BNot(Term::BFalse.into()),
        Term::Not(Term::False.into()),
        Term::Not(Term::BFalse.into()),
        infix(Op::Eq, Term::True, Term::BTrue),
        infix(Op::And, Term::False, Term::Hole),
        infix(Op::Or, Term::True, Term::Hole),
        infix(Op::Imp, Term::False, Term::Hole),
        infix(Op::Imp, Term::True, Term::Hole),
        infix(Op::And, Term::BFalse, Term::Hole),
        Term::Ite(Term::True.into(), int(3).into(), Term::Hole.into()),
        Term::CIte(
            Carrier::Bool,
            Term::True.into(),
            int(4).into(),
            Term::BTrue.into(),
        ),
        Term::Ite(Term::BTrue.into(), int(1).into(), int(2).into()),
        Term::Dite(w.clone(), Term::False.into(), w.var().into(), int(6).into()),
        Term::CDite(
            Carrier::Int,
            w.clone(),
            Term::True.into(),
            w.var().into(),
            int(5).into(),
        ),
        Term::CDite(
            Carrier::Int,
            w,
            Term::True.into(),
            int(15).into(),
            int(6).into(),
        ),
        bind(&x, Carrier::Int, int(5), x.var()),
        bind(&x, Carrier::Prop, Term::BTrue, x.var()),
        bind(
            &x,
            Carrier::Int,
            int(5),
            bind(&x, Carrier::Int, int(8), x.var()),
        ),
        bind(&x, Carrier::Int, x.var(), x.var()),
        bind(
            &x,
            Carrier::Int,
            int(6),
            bind(&y, Carrier::Int, x.var(), y.var()),
        ),
        infix(Op::Add, bind(&x, Carrier::Int, int(1), x.var()), x.var()),
        infix(
            Op::Add,
            bind(&x, Carrier::Int, int(1), x.var()),
            bind(&x, Carrier::Int, int(4), x.var()),
        ),
        app(int(3), vec![int(1)]),
        op("missing", vec![int(1)]),
        op("Makoto.Seq.len", vec![]),
        op("Int.tmod", vec![int(-5), int(3)]),
        op("Int.tdiv", vec![int(-5), int(3)]),
        op("decide", vec![Term::True]),
        op("Makoto.toBool", vec![Term::BTrue]),
        op("Makoto.pow2", vec![int(12)]),
        Term::ListLit(Carrier::Int, vec![Term::BFalse]),
        Term::ListLit(Carrier::Int, vec![]),
        op("List.replicate", vec![nat(3), int(-4)]),
    ] {
        record(t, &[]);
    }
    record(x.var(), &[(x.id, int(-8))]);
    record(y.var(), &[(x.id, int(-8))]);
    record(
        bind(&y, Carrier::Int, infix(Op::Sub, x.var(), int(5)), y.var()),
        &[(x.id, int(3))],
    );
    record(bind(&x, Carrier::Int, int(0), x.var()), &[(x.id, int(12))]);
    for name in ["Makoto.band", "Makoto.bor", "Makoto.bxor"] {
        record(op(name, vec![nat(8), Term::BTrue, int(-1), int(130)]), &[]);
        record(op(name, vec![int(8), Term::BTrue, int(-1), int(130)]), &[]);
        record(op(name, vec![nat(65), Term::BTrue, int(-1), int(130)]), &[]);
    }
    let local = Bv::new("inner");
    let witness = Bv::witness();
    for t in [
        bind(
            &x,
            Carrier::Int,
            int(7),
            bind(
                &local,
                Carrier::Int,
                infix(Op::Sub, x.var(), int(2)),
                infix(Op::Mul, local.var(), x.var()),
            ),
        ),
        infix(Op::Eq, bind(&x, Carrier::Int, int(5), x.var()), int(7)),
        Term::Ite(Term::False.into(), int(-7).into(), int(3).into()),
        Term::Dite(
            witness.clone(),
            Term::True.into(),
            int(5).into(),
            int(3).into(),
        ),
        Term::CIte(
            Carrier::Int,
            Term::False.into(),
            int(7).into(),
            int(4).into(),
        ),
        Term::CDite(
            Carrier::Int,
            witness,
            Term::True.into(),
            int(-1).into(),
            int(8).into(),
        ),
        op("Makoto.toBool", vec![infix(Op::Lt, int(-9), int(-7))]),
        op("Makoto.bxor", vec![nat(7), Term::BTrue, int(-2), int(19)]),
        Term::Neg(int(18).into()),
        Term::BNot(Term::BTrue.into()),
        op(
            "Makoto.Seq.get",
            vec![Term::ListLit(Carrier::Int, vec![int(-42)]), int(-4)],
        ),
        op(
            "Makoto.Seq.subrange",
            vec![
                Term::ListLit(Carrier::Int, vec![int(17), int(3)]),
                int(1),
                int(9),
            ],
        ),
    ] {
        printed(t);
    }
    let s = Term::ListLit(Carrier::Int, vec![int(2), int(9)]);
    for (name, tail) in [
        ("Makoto.Seq.len", vec![]),
        ("Makoto.Seq.get", vec![int(-1)]),
        ("Makoto.Seq.get", vec![int(1)]),
        ("Makoto.Seq.update", vec![int(0), int(-5)]),
        ("Makoto.Seq.update", vec![int(0), Term::BTrue]),
        ("Makoto.Seq.subrange", vec![int(-7), int(2)]),
        ("Makoto.Seq.push", vec![int(7)]),
        ("Makoto.Seq.concat", vec![s.clone()]),
    ] {
        let mut vs = vec![s.clone()];
        vs.extend(tail);
        record(op(name, vs), &[]);
    }
}
