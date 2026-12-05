//! Record independently reified expressions from the public one-step API.
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::path::Path;
use ukehi::term::{app, Bid, Bv, Carrier, Op, Term};

fn reify(t: &Term, ids: &BTreeMap<Bid, usize>) -> Value {
    match t {
        Term::Var(v) => json!([
            "var",
            ids.get(v).expect("variable outside actual caller frame")
        ]),
        Term::Int(n) => json!(["int", n.to_string()]),
        Term::Nat(n) => json!(["nat", n.to_string()]),
        Term::BTrue | Term::BFalse => json!(["bool", matches!(t, Term::BTrue)]),
        Term::True | Term::False => json!(["prop", matches!(t, Term::True)]),
        Term::Const("Makoto.bxor") => json!(["bxor"]),
        Term::Const("Makoto.pow2") => json!(["pow2"]),
        Term::SpecFn { module, name } => json!(["function", module, name]),
        Term::Infix(op, x, y) => {
            let tag = match op {
                Op::Add => "add",
                Op::Mul => "mul",
                Op::Div => "div",
                Op::Mod => "mod",
                Op::Lt => "lt",
                Op::Le => "le",
                Op::And => "and",
                Op::Sub => "sub",
                Op::Eq => "eq",
                _ => panic!("unsupported operator {op:?}"),
            };
            json!(["op", tag, reify(x, ids), reify(y, ids)])
        }
        Term::App(f, args) => json!([
            "app",
            reify(f, ids),
            args.iter().map(|a| reify(a, ids)).collect::<Vec<_>>()
        ]),
        Term::Ite(c, t, f) | Term::CIte(_, c, t, f) => {
            json!(["ite", reify(c, ids), reify(t, ids), reify(f, ids)])
        }
        _ => panic!("unexpected instantiated term {t:?}"),
    }
}

fn main() {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let [package, declarations, observed] = args.as_slice() else {
        panic!("package definitions observation")
    };
    let pkg = kamotsu::package::load(Path::new(package)).unwrap();
    let defs = ukehi::DefinitionBodies::from_program(pkg.program()).unwrap();
    let mut rows = Vec::new();
    for f in &pkg.program().spec_fns {
        let (m, n) = (&f.name.module, &f.name.name);
        let (params, ret) = defs.datatypes().signature(m, n).unwrap();
        assert!(params.iter().all(|c| c == &Carrier::Int) && ret == &Carrier::Int);
        let vars: Vec<_> = params.iter().map(|_| Bv::new("pointwise_arg")).collect();
        let ids = vars.iter().enumerate().map(|(i, v)| (v.id, i)).collect();
        let term = app(
            Term::SpecFn {
                module: m.clone(),
                name: n.clone(),
            },
            vars.iter().map(Bv::var).collect(),
        );
        let body = defs
            .observed_body(&term, &vars.iter().map(|x| x.id).collect())
            .expect("supported declaration");
        rows.push(json!({"module":m,"name":n,"arity":vars.len(),"body":reify(&body,&ids)}));
    }
    let emitted = kamotsu::prove::generate_goals(&pkg).unwrap();
    std::fs::write(declarations, emitted.bundle.defs).unwrap();
    std::fs::write(observed, serde_json::to_vec(&rows).unwrap()).unwrap();
}
