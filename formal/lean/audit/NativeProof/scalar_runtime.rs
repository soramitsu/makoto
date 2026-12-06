// Included in each pristine or mutated production lowering module.
pub(super) fn agrees() -> bool {
    use ukehi::term::{and, app1, eq, infix, int, not, Bv};
    let a = Bv::new("a");
    let b = Bv::new("b");
    let p = Bv::new("p");
    let q = Bv::new("q");
    let local = Bv::new("t");
    let ctx = || Lowering {
        width: 5,
        bound: BTreeMap::from([
            (a.id, (0, Sort::Int)),
            (b.id, (1, Sort::Int)),
            (p.id, (2, Sort::Bool)),
            (q.id, (3, Sort::Prop)),
        ]),
        locals: BTreeMap::new(),
        columns: BTreeMap::new(),
        length_facts: vec![],
        formulas: vec![],
        interned: HashMap::new(),
        terms: 0,
    };
    let mut lower = ctx();
    let mut integer = Vec::new();
    let mut truth = Vec::new();
    for op in [
        Op::Add,
        Op::Sub,
        Op::Eq,
        Op::Ne,
        Op::Lt,
        Op::Le,
        Op::Gt,
        Op::Ge,
    ] {
        let v = lower.term(&infix(op, a.var(), b.var()), 0).unwrap();
        match v {
            Value::Int(r) => integer.push((op, r)),
            Value::Prop(k) => truth.push((op, k)),
            _ => return false,
        }
    }
    let bp = eq(p.var(), Term::BTrue);
    let taut = infix(Op::Or, bp.clone(), not(bp.clone()));
    let two = infix(Op::Mul, a.var(), int(2));
    let three = infix(Op::Mul, int(3), b.var());
    let scoped = Term::Let(
        local.clone(),
        Carrier::Int,
        Box::new(three),
        Box::new(infix(Op::Le, infix(Op::Add, local.var(), two), int(0))),
    );
    let entries = [
        taut,
        infix(Op::Or, bp.clone(), q.var()),
        infix(Op::Imp, q.var(), bp.clone()),
        infix(Op::Iff, bp.clone(), q.var()),
        scoped,
        eq(
            app1("Makoto.toBool", q.var()),
            Term::BNot(Box::new(p.var())),
        ),
        and(not(not(q.var())), not(not(q.var()))),
        eq(Term::Neg(Box::new(a.var())), b.var()),
    ]
    .map(|term| lower.term(&term, 0).unwrap().prop().unwrap());
    if lower.term(&local.var(), 0).is_ok()
        || lower
            .term(
                &Term::Let(a.clone(), Carrier::Int, Box::new(int(1)), Box::new(a.var())),
                0,
            )
            .is_ok()
        || lower
            .term(
                &Term::Let(local, Carrier::Bool, Box::new(int(1)), Box::new(p.var())),
                0,
            )
            .is_ok()
        || lower.term(&infix(Op::Mul, a.var(), b.var()), 0).is_ok()
        || lower.term(&infix(Op::Add, p.var(), a.var()), 0).is_ok()
        || lower.term(&Term::Neg(Box::new(int(i128::MIN))), 0).is_ok()
        || lower
            .term(&infix(Op::Add, int(i128::MAX), int(1)), 0)
            .is_ok()
    {
        return false;
    }
    if lower
        .interned
        .iter()
        .any(|(node, id)| lower.formulas.get(*id) != Some(node))
    {
        return false;
    }
    for x in [-5i128, -1, 0, 2, 5] {
        for y in [-5i128, -1, 0, 2, 5] {
            for z in [false, true] {
                for w in [false, true] {
                    let args = [x, y, if z { 0 } else { -1 }, if w { 0 } else { -1 }];
                    let mut columns = vec![1i128; 5];
                    for (&pos, (col, _)) in &lower.columns {
                        columns[*col] = args[pos];
                    }
                    let row = |r: &Row| r.iter().zip(&columns).map(|(a, b)| a * b).sum::<i128>();
                    let mut vals = Vec::<bool>::new();
                    for f in &lower.formulas {
                        let v = match *f {
                            Formula::Constant(t) => t,
                            Formula::Nonnegative(ref r) => row(r) >= 0,
                            Formula::Not(k) => !vals[k],
                            Formula::And(i, j) => vals[i] && vals[j],
                            Formula::Or(i, j) => vals[i] || vals[j],
                            Formula::Iff(i, j) => vals[i] == vals[j],
                        };
                        vals.push(v);
                    }
                    for (op, r) in &integer {
                        if row(r)
                            != match op {
                                Op::Add => x + y,
                                Op::Sub => x - y,
                                _ => unreachable!(),
                            }
                        {
                            return false;
                        }
                    }
                    for (op, id) in &truth {
                        if vals[*id]
                            != match op {
                                Op::Eq => x == y,
                                Op::Ne => x != y,
                                Op::Lt => x < y,
                                Op::Le => x <= y,
                                Op::Gt => x > y,
                                Op::Ge => x >= y,
                                _ => unreachable!(),
                            }
                        {
                            return false;
                        }
                    }
                    if entries.map(|k| vals[k])
                        != [
                            true,
                            z || w,
                            !w || z,
                            z == w,
                            3 * y + 2 * x <= 0,
                            w != z,
                            w,
                            -x == y,
                        ]
                    {
                        return false;
                    }
                }
            }
        }
    }
    partial_sequence_roots()
}

// A direct premise can allocate a length atom before its unsupported right
// operand drops the entire premise. Only the true length fact survives.
fn partial_sequence_roots() -> bool {
    use ukehi::term::{and, eq, infix, int, seq_get, seq_len, Bv};

    let n = Bv::new("n");
    let left = Bv::new("left");
    let right = Bv::new("right");
    let mut ctx = Lowering {
        width: 4,
        bound: BTreeMap::from([
            (left.id, (0, Sort::List(&Carrier::Bool))),
            (n.id, (1, Sort::Int)),
            (right.id, (2, Sort::List(&Carrier::Int))),
        ]),
        locals: BTreeMap::new(),
        columns: BTreeMap::new(),
        length_facts: vec![],
        formulas: vec![],
        interned: HashMap::new(),
        terms: 0,
    };
    let claim = infix(Op::Ge, n.var(), int(2));
    let original_claim = ctx.term(&claim, 0).unwrap().prop().unwrap();
    let unsupported_read = eq(seq_get(right.var(), int(0)), int(5));
    for binder in [&right, &left, &right] {
        let guard = infix(Op::Le, seq_len(binder.var()), n.var());
        let hyp = and(guard, unsupported_read.clone());
        if !matches!(ctx.hypothesis(&hyp), Err(LowerError::Unsupported(_))) {
            return false;
        }
    }
    if ctx.term(&claim, 0).unwrap().prop().unwrap() != original_claim || ctx.length_facts.len() != 2
    {
        return false;
    }
    // n, right and left are encountered in that order. Each atom refers to
    // the first-use column of its actual binder, including on a cache hit.
    let basis = [[0, 0, 1, 0], [0, 0, 0, 1]];
    for (&gate, expected) in ctx.length_facts.iter().zip(basis) {
        if !matches!(ctx.formulas.get(gate), Some(Formula::Nonnegative(row)) if row == &expected) {
            return false;
        }
    }
    matches!(ctx.formulas.get(original_claim), Some(Formula::Nonnegative(row)) if row == &[-2, 1, 0, 0])
}
