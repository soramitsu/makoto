use makoto_core::HostOp;
use makoto_front::{check_linked_package_as, source_map, LanguageProfile, Options};
use serde_json::{json, Value};
use std::{env, fs, path::PathBuf};
use ukehi::term::{Bid, Carrier, Op, Pat, Spelling, Term};

fn carrier(c: &Carrier) -> Value {
    match c {
        Carrier::Int => json!("Int"),
        Carrier::Bool => json!("Bool"),
        Carrier::List(t) => json!(["list", carrier(t)]),
        Carrier::Vector(t) => json!(["vector", carrier(t)]),
        Carrier::Option(t) => json!(["option", carrier(t)]),
        Carrier::Named { module, name } => json!(["named", module, name]),
        _ => panic!("unsupported carrier {c:?}"),
    }
}

// Replace allocation-dependent binder identities with declaration positions.
// Never derive an occurrence from a printed name.
fn term(t: &Term, ids: &[Bid]) -> Value {
    match t {
        Term::Var(i) => json!([
            "var",
            ids.iter().position(|id| i == id).expect("free variable")
        ]),
        Term::Int(n) => json!(["int", n.to_string()]),
        Term::True => json!(["truth", true]),
        Term::False => json!(["truth", false]),
        Term::BTrue => json!(["bool", true]),
        Term::BFalse => json!(["bool", false]),
        Term::Not(t) => json!(["not", term(t, ids)]),
        Term::BNot(t) => json!(["bnot", term(t, ids)]),
        Term::Neg(t) => json!(["neg", term(t, ids)]),
        Term::App(f, args) if matches!(**f, Term::Const("decide")) => {
            let [a] = args.as_slice() else {
                panic!("invalid decide arity");
            };
            json!(["decide", term(a, ids)])
        }
        Term::App(f, args) => {
            let Term::Const(name) = &**f else {
                panic!("unsupported function {f:?}");
            };
            let xs: Vec<_> = args.iter().map(|x| term(x, ids)).collect();
            json!(["app", name, xs])
        }
        Term::Forall(b, c, body) => {
            assert!(matches!(b.spelling, Spelling::Fixed(_)));
            assert!(!ids.contains(&b.id));
            let mut inner = ids.to_vec();
            inner.push(b.id);
            json!(["forall", b.spelling(), carrier(c), term(body, &inner)])
        }
        Term::Match(scrutinee, arms) => {
            let [(Pat::Some(Some(b)), yes), (Pat::None, no)] = arms.as_slice() else {
                panic!("unsupported match {arms:?}");
            };
            assert!(matches!(b.spelling, Spelling::Fixed(_)));
            assert!(!ids.contains(&b.id));
            let mut inner = ids.to_vec();
            inner.push(b.id);
            json!(["optionMatch", term(scrutinee, ids), b.spelling(), term(yes, &inner), term(no, ids)])
        }
        Term::Proj(x, field) => json!(["proj", term(x, ids), field]),
        Term::StructUpdate(x, field, v) => json!(["update", term(x, ids), field, term(v, ids)]),
        Term::Ite(c, l, r) => json!(["ite", term(c, ids), term(l, ids), term(r, ids)]),
        Term::Infix(op, l, r) => {
            let name = match op {
                Op::Add => "add",
                Op::Sub => "sub",
                Op::Mul => "mul",
                Op::Eq => "eq",
                Op::Ne => "ne",
                Op::Lt => "lt",
                Op::Le => "le",
                Op::Gt => "gt",
                Op::Ge => "ge",
                Op::And => "and",
                Op::Or => "or",
                Op::Imp => "imp",
                Op::Iff => "iff",
                _ => panic!("unsupported operator {op:?}"),
            };
            json!([name, term(l, ids), term(r, ids)])
        }
        _ => panic!("unsupported term {t:?}"),
    }
}

fn main() {
    let mut args = env::args_os().skip(1);
    let out = PathBuf::from(args.next().unwrap());
    let dir = PathBuf::from(args.next().unwrap());
    let flag = args.next();
    let missing = flag.as_deref() == Some(std::ffi::OsStr::new("--heap-missing"));
    let (flow, aggregate) = match flag {
        None => (false, false),
        Some(_) if missing => (false, false),
        Some(flag) if flag == "--flow" => (true, false),
        Some(flag) if flag == "--aggregate" => (true, true),
        Some(flag) => panic!("unsupported observer argument {flag:?}"),
    };
    assert!(args.next().is_none());
    let records: Vec<_> = HostOp::ALL
        .iter()
        .map(|op| {
            let params: Vec<_> = op.params().iter().map(|p| p.formal()).collect();
            json!({
                "variant": op, "name": op.name(), "params": params,
                "result": op.return_type(), "effect": op.effect().map(|e| e.name()),
            })
        })
        .collect();
    fs::write(
        out.join("hosts.json"),
        serde_json::to_vec(&records).unwrap(),
    )
    .unwrap();
    let src = fs::read(dir.join("main.mkt")).unwrap();
    let spec = fs::read(dir.join("main.spec.mkt")).unwrap();
    let files = [("src/main.mkt", &src[..]), ("src/main.spec.mkt", &spec[..])];
    let checked = check_linked_package_as(
        LanguageProfile::V0_2,
        &files,
        &Options {
            package: "arith".into(),
            granted: None,
        },
        &[],
    )
    .unwrap_or_else(|ds| panic!("{}", ds.render(&source_map(&files))));
    let p = &checked.program;
    makoto_validate::validate(p).unwrap();
    if missing {
        let Err(ds) = ukehi::enumerate_with(p, ukehi::Rules::V2) else {
            panic!("an undeclared heap operation passed rules 2")
        };
        for d in ds {
            println!("{}", json!([d.code, d.message, d.notes]));
        }
        return;
    }
    let obs = ukehi::enumerate_with(p, ukehi::Rules::V2).unwrap();
    assert_eq!(obs.rules.number(), 2);
    assert!(obs.ledger.is_empty());
    let bundle = ukehi::emit_with_jobs(p, &obs, 1).unwrap();
    fs::write(out.join("core.json"), p.to_canonical_json().unwrap()).unwrap();
    fs::write(out.join("definitions.txt"), bundle.defs).unwrap();
    assert_eq!(obs.list.len(), bundle.goal_names.len());
    let mut goals = vec![];
    for (o, g) in obs.list.iter().zip(&bundle.goal_names) {
        assert!(o.depends_on.is_empty());
        assert_eq!(o.id, g.id);
        let mut ids = vec![];
        let mut names = vec![];
        let mut carriers = vec![];
        for binder in &o.goal.binders {
            carriers.push(match &binder.carrier {
                Carrier::Int => json!("Int"),
                Carrier::Bool if flow => json!("Bool"),
                c if aggregate => carrier(c),
                _ => panic!("unsupported binder carrier {:?}", binder.carrier),
            });
            assert!(matches!(binder.bv.spelling, Spelling::Fixed(_)));
            assert!(!ids.contains(&binder.bv.id));
            ids.push(binder.bv.id);
            names.push(binder.bv.spelling());
        }
        let hypotheses: Vec<_> = o.goal.hyps.iter().map(|h| term(&h.term, &ids)).collect();
        goals.push(json!({
            "id": o.id, "class": o.class.as_str(), "binders": names, "carriers": carriers,
            "hyps": hypotheses,
            "claim": term(&o.goal.claim, &ids), "statement": g.statement, "digest": g.digest.to_string(),
        }));
    }
    let inventory = json!({"rules": obs.rules.number(), "core": p.digest().unwrap().to_string(), "goals": goals});
    fs::write(
        out.join("inventory.json"),
        serde_json::to_vec(&inventory).unwrap(),
    )
    .unwrap();
}
