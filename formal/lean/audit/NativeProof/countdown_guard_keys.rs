// Inserted into the original private descent module by countdown_guard_keys.py.
// Serialize source syntax and stored nodes independently. Binder IDs are
// alpha-renamed to formal positions in both projections.
fn relation(op: Op) -> &'static str {
    match op {
        Op::Le => "le", Op::Lt => "lt", Op::Ge => "ge", Op::Gt => "gt",
        Op::Eq => "equal", Op::Ne => "unequal", _ => panic!("unexpected relation"),
    }
}

fn formal(id: Bid, params: &[Bv]) -> usize {
    params.iter().position(|b| b.id == id).expect("fixture formal")
}

fn node_text(node: &Symbol, params: &[Bv]) -> String {
    node_with(node, &|id| formal(id, params))
}

fn node_with(node: &Symbol, name: &dyn Fn(Bid) -> usize) -> String {
    match node {
        Symbol::Var(id) => format!(".var {}", name(*id)),
        Symbol::Int(n) => format!(".integer ({n})"),
        Symbol::Len(s) => format!(".length {s}"),
        Symbol::Not(p) => format!(".neg {p}"),
        Symbol::Bin(Op::And, a, b) => format!(".both {a} {b}"),
        Symbol::Bin(op, a, b) if matches!(op, Op::Lt | Op::Le | Op::Gt | Op::Ge | Op::Eq | Op::Ne) =>
            format!(".compare .{} {a} {b}", relation(*op)),
        _ => ".other".into(),
    }
}

fn raw_text(t: &Term, params: &[Bv]) -> String {
    raw_with(t, &|id| formal(id, params))
}

fn raw_with(t: &Term, name: &dyn Fn(Bid) -> usize) -> String {
    let sub = |t: &Term| raw_with(t, name);
    match t {
        Term::Var(id) => format!("(.var {})", name(*id)),
        Term::Int(n) => format!("(.int ({n}))"),
        Term::BTrue => "(.bool true)".into(),
        Term::BFalse => "(.bool false)".into(),
        Term::Not(p) => format!("(.unary .notP {})", sub(p)),
        Term::App(head, args) => match (&**head, args.as_slice()) {
            (Term::Const("Makoto.Seq.len"), [s]) => format!("(.app (.const \"Makoto.Seq.len\") [{}])", sub(s)),
            _ => panic!("unexpected fixture head"),
        },
        Term::Infix(op, a, b) => {
            let raw = match op { Op::Eq => "eq", Op::Ne => "ne", Op::And => "and", Op::Sub => "sub", Op::Div => "div", _ => relation(*op) };
            format!("(.infixOp .{raw} {} {})", sub(a), sub(b))
        }
        _ => panic!("unexpected fixture term"),
    }
}

fn observation(t: &Term, params: &[Bv], own: &QName) -> String {
    let mut state = Descent::new(own, Measure::Scalar(0), params);
    let root = state.walk(t, 0).unwrap();
    let nodes = state.nodes.iter().map(|n| node_text(n, params)).collect::<Vec<_>>().join(",");
    let mut facts = |polarity| {
        state.facts.clear();
        state.assume(root, polarity, 0).unwrap();
        state.facts.iter().map(|(op, a, b)| format!("(.{},{a},{b})", relation(*op))).collect::<Vec<_>>().join(",")
    };
    format!("⟨[{nodes}],{root},{},[{}],[{}]⟩", raw_text(t, params), facts(true), facts(false))
}

pub fn guard_observations() {
    use ukehi::term::{infix, int, seq_len};
    let own = QName::new("fixture", "count");
    let params = [Bv::new("n"), Bv::new("xs")];
    let n = params[0].var();
    let len = seq_len(params[1].var());
    let mut accepted: Vec<Term> = [Op::Lt, Op::Le, Op::Gt, Op::Ge, Op::Eq, Op::Ne]
        .into_iter().map(|op| infix(op, n.clone(), len.clone())).collect();
    let nonnegative = Term::Not(Box::new(infix(Op::Lt, n.clone(), int(0))));
    let nonempty = infix(Op::Ne, len, int(0));
    accepted.push(infix(Op::And, nonnegative.clone(), nonempty));
    accepted.push(infix(Op::And, nonnegative.clone(), nonnegative));
    let refused = [infix(Op::Eq, Term::BTrue, Term::BFalse), infix(Op::Lt, int(0), seq_len(n))];
    for (name, terms) in [("observations", accepted.as_slice()), ("refusals", refused.as_slice())] {
        let cases = terms.iter().map(|t| observation(t, &params, &own)).collect::<Vec<_>>().join(",\n    ");
        println!("def {name} : List Observation :=\n  [{cases}]\n");
    }
}
