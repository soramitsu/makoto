//! Lossless Ukehi syntax for the independent source-statement printer audit.
use serde_json::{json, Value};
use std::{
    fs::File,
    io::{BufWriter, Write},
    path::PathBuf,
};
use ukehi::term::{Bv, Carrier, Pat, Spelling, Term};

fn binder(b: &Bv) -> Value {
    let spelling = match &b.spelling {
        Spelling::Fixed(name) => json!(["Fixed", name]),
        Spelling::Witness => json!(["Witness"]),
        Spelling::MatchLet => json!(["MatchLet"]),
    };
    json!([b.id, spelling])
}

fn carrier(k: &Carrier) -> Value {
    match k {
        Carrier::Unit => json!(["Unit"]),
        Carrier::Bool => json!(["Bool"]),
        Carrier::Int => json!(["Int"]),
        Carrier::Prop => json!(["Prop"]),
        Carrier::List(elem) => json!(["List", carrier(elem)]),
        Carrier::Vector(elem) => json!(["Vector", carrier(elem)]),
        Carrier::Map(k, v) => json!(["Map", carrier(k), carrier(v)]),
        Carrier::Set(e) => json!(["Set", carrier(e)]),
        Carrier::Option(elem) => json!(["Option", carrier(elem)]),
        Carrier::Named { module, name } => json!(["Named", module, name]),
    }
}

fn pattern(p: &Pat) -> Value {
    match p {
        Pat::Some(b) => json!(["Some", b.as_ref().map(binder)]),
        Pat::None => json!(["None"]),
        Pat::Ctor {
            module,
            ty,
            variant,
        } => json!(["Ctor", module, ty, variant]),
        Pat::Wild => json!(["Wild"]),
    }
}

fn term(t: &Term) -> Value {
    match t {
        Term::Var(id) => json!(["Var", id]),
        Term::Const(name) => json!(["Const", name]),
        Term::Hole => json!(["Hole"]),
        Term::Ctor {
            module,
            ty,
            variant,
        } => json!(["Ctor", module, ty, variant]),
        Term::SpecFn { module, name } => json!(["SpecFn", module, name]),
        Term::Int(n) => json!(["Int", n.to_string()]),
        Term::Nat(n) => json!(["Nat", n.to_string()]),
        Term::True => json!(["True"]),
        Term::False => json!(["False"]),
        Term::BTrue => json!(["BTrue"]),
        Term::BFalse => json!(["BFalse"]),
        Term::Unit => json!(["Unit"]),
        Term::Type(k) => json!(["Type", carrier(k)]),
        Term::App(f, args) => json!(["App", term(f), terms(args)]),
        Term::Infix(op, a, b) => json!(["Infix", format!("{op:?}"), term(a), term(b)]),
        Term::Not(a) => json!(["Not", term(a)]),
        Term::Neg(a) => json!(["Neg", term(a)]),
        Term::BNot(a) => json!(["BNot", term(a)]),
        Term::Forall(b, k, body) => json!(["Forall", binder(b), carrier(k), term(body)]),
        Term::Exists(b, k, body) => json!(["Exists", binder(b), carrier(k), term(body)]),
        Term::Let(b, k, value, body) => {
            json!(["Let", binder(b), carrier(k), term(value), term(body)])
        }
        Term::Ite(p, a, b) => json!(["Ite", term(p), term(a), term(b)]),
        Term::Dite(w, p, a, b) => json!(["Dite", binder(w), term(p), term(a), term(b)]),
        Term::CIte(k, p, a, b) => json!(["CIte", carrier(k), term(p), term(a), term(b)]),
        Term::CDite(k, w, p, a, b) => {
            json!(["CDite", carrier(k), binder(w), term(p), term(a), term(b)])
        }
        Term::Match(v, cases) => json!([
            "Match",
            term(v),
            cases
                .iter()
                .map(|(p, body)| json!([pattern(p), term(body)]))
                .collect::<Vec<_>>()
        ]),
        Term::Proj(v, field) => json!(["Proj", term(v), field]),
        Term::StructLit(k, fields) => json!([
            "StructLit",
            carrier(k),
            fields
                .iter()
                .map(|(name, v)| json!([name, term(v)]))
                .collect::<Vec<_>>()
        ]),
        Term::StructUpdate(v, field, value) => json!(["StructUpdate", term(v), field, term(value)]),
        Term::ListLit(k, xs) => json!(["ListLit", carrier(k), terms(xs)]),
        Term::NoneLit(k) => json!(["NoneLit", carrier(k)]),
    }
}

fn terms(ts: &[Term]) -> Vec<Value> {
    ts.iter().map(term).collect()
}

pub(super) fn export() {
    let package = PathBuf::from(std::env::var_os("MAKOTO_AUDIT_PACKAGE").unwrap());
    let output = PathBuf::from(std::env::var_os("MAKOTO_AUDIT_TRACE").unwrap());
    let pkg = crate::package::load(&package)
        .unwrap_or_else(|e| panic!("{}", e.diagnostics.render(&e.map)));
    let generated = crate::prove::generate_goals(&pkg).unwrap();
    // A signed package has thousands of goals. Keep only one additional syntax tree in memory.
    let mut out = BufWriter::new(File::create(output).unwrap());
    out.write_all(br#"{"definitions":"#).unwrap();
    serde_json::to_writer(&mut out, &generated.bundle.defs).unwrap();
    out.write_all(br#","goals":["#).unwrap();
    for (i, ob) in generated.obligations.list.iter().enumerate() {
        if i > 0 {
            out.write_all(b",").unwrap();
        }
        let g = &ob.goal;
        let declarations: Vec<_> = g
            .binders
            .iter()
            .map(|b| json!([binder(&b.bv), carrier(&b.carrier)]))
            .collect();
        let hypotheses: Vec<_> = g.hyps.iter().map(|h| term(&h.term)).collect();
        let (statement, names) = super::original_statement(g);
        serde_json::to_writer(
            &mut out,
            &json!([
                ob.id,
                declarations,
                hypotheses,
                term(&g.claim),
                statement,
                names
            ]),
        )
        .unwrap();
    }
    out.write_all(b"]}").unwrap();
    out.flush().unwrap();
}

mod controls;

#[test]
#[ignore = "maintainer audit of every Ukehi printer constructor and scope"]
fn export_printer_controls() {
    controls::export();
}
