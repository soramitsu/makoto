// Compiled beside the production term, hypothesis and whole-goal visitors.
use ukehi::term::Bv;
use ukehi::Hyp;

const VISIT_LIMIT: &str = "native proof limit: term count or depth";

fn fixture(k: usize, xs: &Bv, i: &Bv) -> Term {
    let x = Bv::new("x");
    let y = Bv::new("y");
    let list = Carrier::List(Box::new(Carrier::Int));
    let unsupported = || Term::Const("outside-the-fragment");
    let bind = |rhs, body| Term::Let(x.clone(), list.clone(), Box::new(rhs), Box::new(body));
    match k {
        0 => xs.var(),
        1 => bind(xs.var(), x.var()),
        2 => bind(xs.var(), unsupported()),
        3 => bind(
            xs.var(),
            Term::Let(y, Carrier::Int, Box::new(i.var()), Box::new(x.var())),
        ),
        4 => Term::Let(x, Carrier::Int, Box::new(xs.var()), Box::new(i.var())),
        5 => bind(unsupported(), i.var()),
        _ => unreachable!(),
    }
}

fn observe(k: usize, count: usize, depth: usize) {
    let xs = Bv::new("xs");
    let i = Bv::new("i");
    let mut ctx = Lowering {
        width: 3,
        bound: BTreeMap::from([
            (xs.id, (1, Sort::List(&Carrier::Int))),
            (i.id, (0, Sort::Int)),
        ]),
        locals: BTreeMap::new(),
        columns: BTreeMap::new(),
        length_facts: vec![],
        formulas: vec![],
        interned: HashMap::new(),
        terms: count,
    };
    let status = match ctx.term(&fixture(k, &xs, &i), depth) {
        Ok(Value::Sequence { .. }) => 1,
        Err(LowerError::InvalidOrLimit(VISIT_LIMIT)) => -3,
        Err(LowerError::InvalidOrLimit(TYPE)) => -2,
        Err(LowerError::Unsupported(_)) => -1,
        _ => panic!("unexpected term result"),
    };
    assert!(ctx.locals.is_empty());
    let mut order: Vec<_> = ctx
        .columns
        .iter()
        .map(|(pos, (col, _))| (col, pos))
        .collect();
    order.sort_unstable();
    let used: Vec<_> = order.iter().map(|(_, p)| p).collect();
    println!(
        "({}, {:?}, {:?}, {})",
        ctx.terms, used, ctx.length_facts, status
    );
}

fn balanced(height: usize) -> Term {
    if height == 0 {
        return Term::True;
    }
    let side = balanced(height - 1);
    ukehi::term::and(side.clone(), side)
}

fn nested(depth: usize) -> Term {
    (0..depth).fold(Term::True, |a, _| Term::Not(Box::new(a)))
}

fn goal(claim: Term, premises: Vec<Term>) {
    let g = Goal {
        claim,
        binders: vec![],
        hyps: premises
            .into_iter()
            .map(|term| Hyp {
                term,
                origin: String::new(),
            })
            .collect(),
    };
    let search = lower_with_notes(&g);
    let replay = replay_cuts(&g, &[]);
    let status = match (search, replay) {
        (Ok((s, notes)), Ok(r)) if s == r => {
            if notes.is_some() {
                "omitted"
            } else {
                "complete"
            }
        }
        (Err(s), Err(r)) if s == VISIT_LIMIT && r == s => "limit",
        (s, r) => panic!("inconsistent translation or unexpected diagnostic: {s:?} {r:?}"),
    };
    println!("{status}");
}

pub fn exercise(cases: &[(usize, usize, usize)]) {
    for &(k, count, depth) in cases {
        observe(k, count, depth);
    }
    // Each balanced tree has 4095 visited nodes but only twelve interned gates.
    goal(balanced(11), vec![Term::True]);
    goal(balanced(11), vec![Term::Const("outside-the-fragment")]);
    goal(
        balanced(11),
        vec![Term::True, Term::Const("outside-the-fragment")],
    );
    goal(
        balanced(11),
        vec![Term::Const("outside-the-fragment"), Term::True],
    );
    goal(Term::True, vec![balanced(11)]);
    goal(nested(128), vec![]);
    goal(nested(129), vec![]);
    goal(Term::True, vec![nested(129)]);
    // A whole equality premise uses its own root visit and starts each operand at depth one.
    let eq = |d| {
        let left = (0..d).fold(Term::BTrue, |a, _| Term::BNot(Box::new(a)));
        ukehi::term::infix(Op::Eq, left, Term::BTrue)
    };
    goal(Term::True, vec![eq(127)]);
    goal(Term::True, vec![eq(128)]);
}
