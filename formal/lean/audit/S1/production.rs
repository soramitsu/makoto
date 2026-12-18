use makoto_core::HostOp;
use makoto_front::{check_linked_package_as, source_map, LanguageProfile, Options};
use serde_json::{json, Value};
use std::{env, fs, path::PathBuf};
use ukehi::term::{Bid, Carrier, Op, Spelling, Term};

// Replace allocation-dependent binder identities with declaration positions.
// Never derive an occurrence from a printed name.
fn term(t: &Term, ids: &[Bid]) -> Value {
    match t {
        Term::Var(i) => json!([
            "var",
            ids.iter().position(|id| i == id).expect("free variable")
        ]),
        Term::Int(n) => json!(["int", n.to_string()]),
        Term::Not(t) => json!(["not", term(t, ids)]),
        Term::Infix(op, l, r) => {
            let name = match op {
                Op::Add => "add",
                Op::Sub => "sub",
                Op::Mul => "mul",
                Op::Eq => "eq",
                Op::Le => "le",
                Op::And => "and",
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
        for binder in &o.goal.binders {
            assert_eq!(binder.carrier, Carrier::Int);
            assert!(matches!(binder.bv.spelling, Spelling::Fixed(_)));
            assert!(!ids.contains(&binder.bv.id));
            ids.push(binder.bv.id);
            names.push(binder.bv.spelling());
        }
        let hypotheses: Vec<_> = o.goal.hyps.iter().map(|h| term(&h.term, &ids)).collect();
        goals.push(json!({
            "id": o.id, "class": o.class.as_str(), "binders": names, "hyps": hypotheses,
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
