use ukehi::term::{eq, infix, int, Bv, Carrier, Op, Term};
use ukehi::{Goal, GoalBinder, Hyp};

fn example(min: i128, double: bool) -> Goal {
    let names = ["x", "y", "z", "w"].map(Bv::new);
    let [x, y, z, w] = names.each_ref().map(Bv::var);
    let disjunction = |var: Term| infix(Op::Or, eq(var.clone(), int(3)), eq(var, int(5)));
    let mut terms = vec![
        infix(Op::Ge, x.clone(), int(0)),
        infix(Op::Ge, y.clone(), int(0)),
        disjunction(z),
    ];
    if double {
        terms.push(disjunction(w));
    }
    Goal {
        binders: names
            .into_iter()
            .take(if double { 4 } else { 3 })
            .map(|bv| GoalBinder {
                bv,
                carrier: Carrier::Int,
                source: String::new(),
            })
            .collect(),
        hyps: terms
            .into_iter()
            .map(|term| Hyp {
                term,
                origin: String::new(),
            })
            .collect(),
        claim: infix(Op::Ge, infix(Op::Add, x, y), int(min)),
    }
}

/// `prepare` adds no lifted products. These receipts have none to add either,
/// since the lifted translation refuses a goal without a nonlinear product.
fn without_products() {
    let defs = ukehi::DefinitionBodies::default();
    let lifted = |goal: &Goal| lifted::matrices(goal, &defs).map(|(branches, _)| branches);
    for (min, double) in [(0, false), (1, false), (0, true)] {
        assert_eq!(lifted(&example(min, double)).unwrap_err(), "no nonlinear product");
    }
    let mut square = example(0, false);
    let x = square.binders[0].bv.var();
    square.claim = infix(Op::Ge, infix(Op::Mul, x.clone(), x), int(0));
    // On an actual product the two translations differ.
    let refuted = |rows: &[Vec<Vec<i128>>]| rows.iter().all(|b| search::refute(b).is_some());
    assert!(refuted(&lifted(&square).unwrap()));
    let prepared = abstraction::prepare(&square, &defs).unwrap();
    assert!(!refuted(&lower::find_cuts(&prepared).unwrap().1));
}

fn raw(t: &Term) -> String {
    match t {
        Term::Var(id) => format!("(.var {id})"),
        Term::Int(z) => format!("(.int ({z}))"),
        Term::True => "(.prop true)".into(),
        Term::Infix(op, a, b) => {
            let op = match op {
                Op::Add => "add",
                Op::Ge => "ge",
                Op::Le => "le",
                Op::Eq => "eq",
                Op::Or => "or",
                _ => panic!("unexpected prepared operator {op:?}"),
            };
            format!("(.infixOp .{op} {} {})", raw(a), raw(b))
        }
        _ => panic!("unexpected prepared source {t:?}"),
    }
}

fn emit_goal(label: &str, g: &Goal) {
    let ids = g
        .binders
        .iter()
        .map(|b| {
            assert_eq!(b.carrier, Carrier::Int);
            format!("({},.int)", b.bv.id)
        })
        .collect::<Vec<_>>();
    println!(
        "def {label}Ds : List MixedDeclarations.Decl := [{}]",
        ids.join(",")
    );
    println!("def {label}Claim : RawGround.Raw := {}", raw(&g.claim));
    println!(
        "def {label}Hyps : List RawGround.Raw := [{}]",
        g.hyps
            .iter()
            .map(|h| raw(&h.term))
            .collect::<Vec<_>>()
            .join(",")
    );
}

fn main() {
    let source = example(0, false);
    let accepted = abstraction::prepare(&source, &ukehi::DefinitionBodies::default()).unwrap();
    emit_goal("source", &source);
    emit_goal("prepared", &accepted);
    let (cuts, rows) = lower::find_cuts(&accepted).unwrap();
    assert_eq!(cuts, vec![1]);
    assert_eq!(lower::replay_cuts(&accepted, &cuts).unwrap(), rows);
    let weights = rows
        .iter()
        .map(|b| search::refute(b).unwrap())
        .collect::<Vec<_>>();
    println!("def rows : List (List (List Int)) := {:?}", rows);
    println!("def weights : List EvidenceReplay.Weights := {:?}", weights);
    let false_claim = lower::replay_cuts(&example(1, false), &[1]).unwrap();
    assert!(false_claim.iter().any(|b| search::refute(b).is_none()));
    let initial_clash = Goal {
        binders: vec![],
        hyps: vec![],
        claim: Term::True,
    };
    assert!(lower::replay_cuts(&initial_clash, &[]).is_ok());
    assert!(lower::replay_cuts(&initial_clash, &[1]).is_err());
    let bad: &[&[u32]] = &[&[0], &[1, 1], &[2, 1], &[1, 2], &[u32::MAX]];
    assert!(bad
        .iter()
        .all(|cs| lower::replay_cuts(&accepted, cs).is_err()));
    assert!(lower::replay_cuts(&accepted, &(1..=129).collect::<Vec<_>>()).is_err());
    let two = lower::replay_cuts(&example(0, true), &[2, 3]).unwrap();
    println!("def twoCuts : List (List (List Int)) := {:?}", two);
    without_products();
}
