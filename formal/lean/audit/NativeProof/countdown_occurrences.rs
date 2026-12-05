// The observation points in the original walk run after the condition has
// returned its key and immediately before checking the recursive application.
use std::cell::RefCell;
enum Seen {
    Guard {
        key: usize,
        raw: String,
        annotation: String,
    },
    Call {
        site: String,
        facts: String,
        argument: String,
    },
}

thread_local! {
    static TRACE: RefCell<(Vec<Bv>, Vec<Seen>)> = const { RefCell::new((Vec::new(), Vec::new())) };
}

fn guard_shape(nodes: &[Symbol], k: usize) -> String {
    match nodes[k] {
        Symbol::Not(a) => format!("(.neg {})", guard_shape(nodes, a)),
        Symbol::Bin(Op::And, a, b) => format!(
            "(.both {} {})",
            guard_shape(nodes, a),
            guard_shape(nodes, b)
        ),
        Symbol::Bin(op, a, b) => format!("(.compare .{} {a} {b})", relation(op)),
        _ => panic!("unsupported fixture guard"),
    }
}
fn record_guard(state: &Descent, t: &Term, key: usize) {
    TRACE.with_borrow_mut(|(params, seen)| {
        seen.push(Seen::Guard {
            key,
            raw: raw_with(t, &|id| original_id(id, params)),
            annotation: guard_shape(&state.nodes, key),
        })
    });
}
fn original_id(id: Bid, params: &[Bv]) -> usize {
    assert!(params.iter().any(|p| p.id == id));
    usize::try_from(id).expect("Ukehi formal fits host index")
}

fn record_site(state: &Descent, args: &[usize], syntax: &[Term]) {
    let Measure::Scalar(i) = state.measure else {
        panic!("scalar fixture")
    };
    let facts = state
        .facts
        .iter()
        .map(|(op, a, b)| format!("(.{},{a},{b})", relation(*op)))
        .collect::<Vec<_>>()
        .join(",");
    TRACE.with_borrow_mut(|(params, seen)| {
        seen.push(Seen::Call {
            site: format!("(.scalar {} {})", state.params[i], args[i]),
            facts,
            argument: raw_with(&syntax[i], &|id| original_id(id, params)),
        })
    });
}

fn skeleton(t: &Term, own: &QName, seen: &mut std::slice::Iter<Seen>) -> String {
    match t {
        Term::Var(_) => "(.leaf .variable)".into(),
        Term::True => "(.leaf .truth)".into(),
        Term::False => "(.leaf .falsity)".into(),
        Term::Int(_) => "(.leaf .integer)".into(),
        Term::Infix(_, a, b) => format!(
            "(.infixE {} {})",
            skeleton(a, own, seen),
            skeleton(b, own, seen)
        ),
        Term::Not(a) => format!("(.unary .not {})", skeleton(a, own, seen)),
        Term::Ite(c, a, b)
        | Term::Dite(_, c, a, b)
        | Term::CIte(_, c, a, b)
        | Term::CDite(_, _, c, a, b) => {
            let tag = match t {
                Term::Ite(..) => "ite",
                Term::Dite(..) => "dite",
                Term::CIte(..) => "cite",
                _ => "cdite",
            };
            let work = skeleton(c, own, seen);
            let Some(Seen::Guard { annotation, .. }) = seen.next() else {
                panic!("expected guard")
            };
            format!(
                "(.cond .{tag} {annotation} {work} {} {})",
                skeleton(a, own, seen),
                skeleton(b, own, seen)
            )
        }
        Term::App(head, args) => {
            let Term::SpecFn { module, name } = &**head else {
                panic!("unexpected fixture app")
            };
            assert_eq!((&own.module, &own.name), (module, name));
            let xs = args
                .iter()
                .map(|t| skeleton(t, own, seen))
                .collect::<Vec<_>>()
                .join(",");
            let Some(Seen::Call { site, .. }) = seen.next() else {
                panic!("expected call")
            };
            format!("(.app {site} (.specFn own) [{xs}])")
        }
        _ => panic!("unsupported emitted declaration {t:?}"),
    }
}

enum Right { Subtract, Divide, Unchanged }

fn program(right: Right) -> makoto_core::Program {
    use makoto_core::Ty;
    use makoto_validate::build::*;
    let mut p = ProgramBuilder::new("countdown_occurrence");
    let id = p.reserve_spec_fn();
    let mut f = SpecFnBuilder::new("model", "count", Ty::MathInt);
    let parameter = f.param("n", Ty::MathInt);
    let n = f.var(parameter);
    f.decreases(n.clone());
    f.requires(s_ge(n.clone(), s_int(0)));
    let left = s_call(id, vec![s_sub(n.clone(), s_int(2))], Ty::MathInt);
    let right = s_call(
        id,
        vec![match right {
            Right::Subtract => s_sub(n.clone(), s_int(1)),
            Right::Divide => s_div(n.clone(), s_int(2)),
            Right::Unchanged => n.clone(),
        }],
        Ty::MathInt,
    );
    let body = s_if(s_lt(n, s_int(1)), left, right);
    p.define_spec_fn(id, f.finish(Some(id), body));
    let entry = p.add_fn(FnBuilder::new("main", "main", Ty::Unit).finish(vec![ret_unit()]));
    p.set_entry(entry);
    let built = p.finish();
    makoto_validate::validate(&built).unwrap();
    built
}

fn emit_arguments(state: &Descent, params: &[Bv], name: &str) {
    let Measure::Scalar(i) = state.measure else { panic!("scalar fixture") };
    println!("def {name}Formal : Nat := {}", params[i].id);
    let symbols = state.nodes.iter().map(|q| match q {
        Symbol::Bin(Op::Sub, a, b) => format!(".step .subtract {a} {b}"),
        Symbol::Bin(Op::Div, a, b) => format!(".step .divide {a} {b}"),
        _ => format!(".symbol ({})", node_with(q, &|id| original_id(id, params))),
    }).collect::<Vec<_>>().join(",");
    println!("def {name}Keys : List CountdownArguments.Key := [{symbols}]");
    TRACE.with_borrow(|(_, seen)| {
        let rows = seen.iter().filter_map(|e| match e {
            Seen::Call {site,facts,argument} => Some(format!("({site},[{facts}],{argument})")),
            _ => None,
        }).collect::<Vec<_>>().join(",\n    ");
        println!("def {name}Calls : List (Call × List Triple × RawGround.Raw) :=\n  [{rows}]");
    });
}

pub fn occurrence_observations() {
    let good = program(Right::Subtract);
    let own = QName::new("model", "count");
    assert!(ukehi::Countdowns::from_program(&good)
        .unwrap()
        .contains(&own.module, &own.name));
    let (params, body) = ukehi::countdown_audit_definition(&good, 0);
    TRACE.with_borrow_mut(|trace| *trace = (params.to_vec(), vec![]));
    let mut state = Descent::new(&own, Measure::Scalar(0), &params);
    state.walk(&body, 0).unwrap();
    assert_eq!(state.calls, 2);
    emit_arguments(&state,&params,"original");
    let nodes = state
        .nodes
        .iter()
        .map(|q| node_with(q, &|id| original_id(id, &params)))
        .collect::<Vec<_>>()
        .join(",");
    println!("def nodes : Nodes := [{nodes}]");
    TRACE.with_borrow(|(_, seen)| {
        let mut stream = seen.iter();
        println!("def term : Input := {}", skeleton(&body, &own, &mut stream));
        assert!(stream.next().is_none());
        let events = seen
            .iter()
            .map(|event| match event {
                Seen::Guard { key, raw, .. } => format!(".guard {key} {raw}"),
                Seen::Call { site, facts, .. } => format!(".site {site} [{facts}]"),
            })
            .collect::<Vec<_>>()
            .join(",\n    ");
        println!("def log : List Event :=\n  [{events}]");
    });
    let quotient = program(Right::Divide);
    assert!(ukehi::Countdowns::from_program(&quotient).unwrap().contains(&own.module, &own.name));
    let (vars, body) = ukehi::countdown_audit_definition(&quotient, 0);
    TRACE.with_borrow_mut(|trace| *trace = (vars.clone(), vec![]));
    let mut divided = Descent::new(&own, Measure::Scalar(0), &vars);
    divided.walk(&body, 0).unwrap();
    assert_eq!(divided.calls, 2);
    emit_arguments(&divided,&vars,"dividing");
    let edited = program(Right::Unchanged);
    let bad = ukehi::Countdowns::from_program(&edited).unwrap();
    let (vars, body) = ukehi::countdown_audit_definition(&edited, 0);
    TRACE.with_borrow_mut(|trace| *trace = (vars.clone(), vec![]));
    let mut changed = Descent::new(&own, Measure::Scalar(0), &vars);
    assert_eq!(
        changed.walk(&body, 0),
        Err("recursive integer argument does not strictly decrease")
    );
    assert_eq!(
        bad.blocked_reason(&own.module, &own.name),
        Some("recursive integer argument does not strictly decrease")
    );
    println!(
        "def editedRefused : Bool := {}",
        !bad.contains(&own.module, &own.name)
    );
}
