// Compiled beside the production lowerer to observe its test-only graph export.
mod audit {
    use super::lower::Formula;
    use std::cell::RefCell;
    use ukehi::Goal;

    #[derive(Default)]
    pub(super) struct Trace {
        pub roots: Vec<(usize, bool)>,
        pub included: Vec<bool>,
        pub columns: Vec<usize>,
        pub positions: Vec<usize>,
        pub terms: usize,
    }

    thread_local! { static LAST: RefCell<Trace> = RefCell::default(); }

    pub(super) fn roots(pending: &[(usize, bool)]) -> Option<Vec<(usize, bool)>> {
        Some(pending.to_vec())
    }

    pub(super) fn dag(_: &Goal, _: &[Formula], roots: &[(usize, bool)], included: &[bool],
        columns: &[usize], positions: impl Iterator<Item = usize>, _: &[Vec<Vec<i128>>], terms: usize) {
        LAST.replace(Trace {
            roots: roots.to_vec(), included: included.to_vec(),
            columns: columns.to_vec(), positions: positions.collect(), terms,
        });
    }

    pub(super) fn call(_: &[makoto_interp::Value; 3]) {
        // The production checker runs normally; this observer needs its verdict.
    }

    pub(super) fn take() -> Trace {
        LAST.take()
    }
}

mod search {
    // These fixtures call translate with Cuts::None. A heuristic search here
    // would mean that the observer exercised a different execution path.
    pub(super) fn refute(_: &[Vec<i128>]) -> Option<Vec<u32>> { unreachable!() }
}

fn sparse_goals() {
    use ukehi::term::{and, eq, infix, int, seq_get, seq_len, Bv, Carrier, Op, Term};
    use ukehi::{Goal, GoalBinder, Hyp};
    let xs = Bv::new("xs");
    let n = Bv::new("n");
    let list = Carrier::List(Box::new(Carrier::Int));
    let decl = |bv, carrier| GoalBinder { bv, carrier, source: String::new() };
    let hyp = |term| Hyp { term, origin: String::new() };
    let mut goal = Goal {
        binders: vec![decl(xs.clone(), list), decl(Bv::new("unused"), Carrier::Bool),
                      decl(Bv::new("unused"), Carrier::Int), decl(n.clone(), Carrier::Int)],
        hyps: vec![
            hyp(and(infix(Op::Le, seq_len(xs.var()), n.var()), eq(seq_get(xs.var(), int(0)), int(0)))),
            hyp(infix(Op::Ge, n.var(), infix(Op::Add, seq_len(xs.var()), int(1)))),
        ],
        claim: Term::False,
    };
    for limit in [1, 2] {
        goal.claim = infix(Op::Ge, n.var(), int(limit));
        let (rows, reason) = lower::lower_with_notes(&goal).unwrap();
        assert!(reason.is_some(), "omission diagnostic");
        let t = audit::take();
        assert_eq!(t.roots, [(3, true), (1, true), (0, false)], "signed roots");
        assert_eq!(t.included, [false, true], "retained premise");
        assert_eq!(t.positions, [0, 3], "source positions");
        assert_eq!(t.columns, [0, 2, 1], "column order");
        assert_eq!(rows, [[[limit-1, 0, -1], [0, 1, 0], [-1, -1, 1]]], "projected matrix");
    }
    goal.hyps.push(hyp(Term::BTrue));
    assert!(lower::lower_with_notes(&goal).is_err(), "invalid premise was omitted");
}

// Match MixedGoal.Cases.observe. The claim first reads position 3 and then
// position 0. Both unused formal positions remain in the original row width.
fn mixed_goals() {
    use ukehi::term::{infix, int, Bv, Carrier, Op, Term};
    use ukehi::{Goal, GoalBinder, Hyp};

    let x = Bv::new("x");
    let y = Bv::new("y");
    let delta = Bv::new("delta");
    let ordered = Bv::new("ordered");
    let decl = |bv| GoalBinder { bv, carrier: Carrier::Int, source: String::new() };
    for c in [1, -1] {
        let bound = Term::Let(delta.clone(), Carrier::Int,
            Box::new(infix(Op::Sub, x.var(), y.var())),
            Box::new(infix(Op::Add, infix(Op::Mul, int(2), delta.var()), int(c))));
        let premise = Term::Let(ordered.clone(), Carrier::Prop,
            Box::new(infix(Op::Ge, x.var(), y.var())), Box::new(ordered.var()));
        let goal = Goal {
            binders: vec![decl(y.clone()), decl(Bv::new("unused1")), decl(Bv::new("unused2")), decl(x.clone())],
            hyps: vec![Hyp { term: premise, origin: String::new() }],
            claim: infix(Op::Ge, bound, int(0)),
        };
        let (rows, omitted) = lower::lower_with_notes(&goal).unwrap();
        assert!(omitted.is_none());
        let trace = audit::take();
        assert_eq!(trace.included, [true]);
        assert_eq!(trace.positions, [0,3]);
        assert_eq!(trace.columns, [0,2,1]);
        let verdicts: Vec<bool> = rows.iter().map(|branch|
            kernel::check(branch, &vec![1; branch.len()]).unwrap()).collect();
        println!("{{\"c\":{c},\"width\":{},\"rows\":{rows:?},\"verdicts\":{verdicts:?}}}",
                 trace.columns.len() - 1);
    }
}

fn product_goals() {
    use ukehi::term::{infix, int, Bv, Carrier, Op};
    use ukehi::{Goal, GoalBinder, Hyp};

    let names = ["z", "b", "x", "a", "unused"].map(Bv::new);
    let [z, b, x, a, _] = &names;
    let binders = names
        .iter()
        .map(|bv| GoalBinder {
            bv: bv.clone(),
            carrier: Carrier::Int,
            source: String::new(),
        })
        .collect::<Vec<_>>();
    for case in 0..6 {
        let factor = match case {
            // This is a constant *row* computed after reading a variable.
            3 => infix(Op::Sub, a.var(), a.var()),
            // Scaling this row by four exceeds signed 128-bit arithmetic.
            4 => infix(Op::Mul, int(1i128 << 126), a.var()),
            _ => a.var(),
        };
        let other = if case == 4 {
            int(4)
        } else if case == 5 {
            int(2)
        } else {
            b.var()
        };
        let product = infix(Op::Ge, infix(Op::Mul, factor, other), z.var());
        let useful = infix(Op::Ge, x.var(), int(1));
        let premises = match case {
            0 => vec![useful, product],
            2 => vec![product],
            _ => vec![product, useful],
        };
        let goal = Goal {
            binders: binders.clone(),
            hyps: premises
                .into_iter()
                .map(|term| Hyp {
                    term,
                    origin: String::new(),
                })
                .collect(),
            claim: infix(Op::Ge, x.var(), int(if case == 1 { 2 } else { 0 })),
        };
        let run = lower::lower_with_notes(&goal);
        if case == 4 {
            assert_eq!(
                run.err().as_deref(),
                Some("integer coefficient outside the native proof range"),
                "product overflow must reject"
            );
            assert!(
                lower::replay_cuts(&goal, &[]).is_err(),
                "product overflow replay"
            );
            println!("{{\"product\":{case},\"result\":null}}");
            continue;
        }
        let (rows, omitted) = run.unwrap();
        assert_eq!(
            omitted.as_deref(),
            (case < 3).then_some("unsupported nonlinear integer product"),
            "nonlinear product omission"
        );
        let trace = audit::take();
        if case < 3 {
            assert_eq!(trace.positions, [1, 2, 3], "unvisited comparison operand");
        }
        assert_eq!(
            lower::replay_cuts(&goal, &[]).unwrap(),
            rows,
            "product replay"
        );
        let width = trace.columns.len() - 1;
        let ones: Vec<bool> = rows
            .iter()
            .map(|r| kernel::check(r, &vec![1; r.len()]).unwrap())
            .collect();
        // In the two linear products, the middle row constrains a different variable.
        let selected: Vec<bool> = rows
            .iter()
            .map(|r| {
                let weights = if case == 3 || case == 5 {
                    vec![1, 0, 1]
                } else {
                    vec![1; r.len()]
                };
                kernel::check(r, &weights).unwrap()
            })
            .collect();
        assert_eq!(
            selected,
            [matches!(case, 0 | 3 | 5)],
            "product certificate verdict"
        );
        let included = trace.included;
        let columns = &trace.columns[1..];
        let positions = trace.positions;
        let terms = trace.terms;
        println!(
            "{{\"product\":{case},\"width\":{width},\"included\":{included:?},\
                  \"positions\":{positions:?},\"columns\":{columns:?},\"rows\":{rows:?},\
                  \"verdicts\":{ones:?},\"selected\":{selected:?},\"terms\":{terms}}}"
        );
    }
}

fn product_visit_limits() {
    use ukehi::term::{infix, int, Bv, Carrier, Op, Term};
    use ukehi::{Goal, GoalBinder, Hyp};

    let names = ["z", "b", "x", "a", "unused"].map(Bv::new);
    let [z, b, x, a, _] = &names;
    let negations = |count, term| (0..count).fold(term, |t, _| Term::Neg(Box::new(t)));
    let hypothesis = |count| {
        let factor = negations(count, a.var());
        let comparison = infix(
            Op::Ge,
            infix(Op::Mul, factor, b.var()),
            negations(160, z.var()),
        );
        Hyp {
            term: comparison,
            origin: String::new(),
        }
    };
    for case in 0..4 {
        let hyps = if case < 2 {
            // 3 claim visits, 127 * 32 visits, then 29 or 30 visits.
            let mut ps = (0..127).map(|_| hypothesis(28)).collect::<Vec<_>>();
            ps.push(hypothesis(25 + case));
            ps
        } else {
            // The first factor starts at depth 2. The deeper RHS is never visited.
            vec![hypothesis(124 + case)]
        };
        let goal = Goal {
            binders: names
                .iter()
                .map(|bv| GoalBinder {
                    bv: bv.clone(),
                    carrier: Carrier::Int,
                    source: String::new(),
                })
                .collect(),
            hyps,
            claim: infix(Op::Ge, x.var(), int(0)),
        };
        let run = lower::lower_with_notes(&goal);
        let replay = lower::replay_cuts(&goal, &[]);
        if case % 2 == 0 {
            assert!(
                run.is_ok(),
                "product visit limit rejected its inclusive boundary"
            );
            let (rows, reason) = run.unwrap();
            assert_eq!(
                reason.as_deref(),
                Some("unsupported nonlinear integer product")
            );
            assert_eq!(replay.unwrap(), rows);
            let trace = audit::take();
            assert_eq!(trace.positions, [1, 2, 3], "unvisited comparison operand");
            println!("{{\"budget\":{case},\"terms\":{}}}", trace.terms);
        } else {
            let expected = "native proof limit: term count or depth";
            assert_eq!(run.err().as_deref(), Some(expected), "product visit limit");
            assert_eq!(
                replay.err().as_deref(),
                Some(expected),
                "product replay visit limit"
            );
            println!("{{\"budget\":{case},\"terms\":null}}");
        }
    }
}

fn main() {
    sparse_goals();
    mixed_goals();
    product_goals();
    product_visit_limits();
}
