// Included by the optional, externally compiled radix audit adapter.
use serde_json::{json, Value as Json};
use std::collections::BTreeMap;
use ukehi::term::{Bid, Printer};

struct Scope<'a> {
    params: &'a [Bv],
    ids: BTreeMap<Bid, (usize, bool)>,
    next: usize,
    guards: Vec<String>,
}

impl Scope<'_> {
    // Only the marked predicate's extra domain conjuncts are uninterpreted. The
    // actual Ukehi printer closes this proposition in the same fresh arguments;
    // Lean checks its resulting semantics against the emitted declaration.
    fn guard(&mut self, t: &Term, count: &Term) -> String {
        if t == count {
            return self.expr(t);
        }
        if let Term::Infix(Op::And, a, b) = t {
            return format!(
                "(.bin .conj {} {})",
                self.guard(a, count),
                self.guard(b, count)
            );
        }
        let mut printer = Printer::new();
        for (i, p) in self.params.iter().enumerate() {
            assert_eq!(printer.open(p), format!("arg{i}"));
        }
        printer
            .term(t)
            .expect("abstract guard with unbound identifier");
        let tag = self.guards.len();
        self.guards.push(printer.finish());
        format!("(.other {tag})")
    }

    fn expr(&mut self, t: &Term) -> String {
        match t {
            Term::Var(v) => {
                let (id, seq) = self.ids.get(v).expect("unbound observed variable");
                format!("(.{} {id})", if *seq { "s" } else { "i" })
            }
            Term::Int(n) => format!("(.num ({n}))"),
            Term::True => ".yes".into(),
            Term::False => ".no".into(),
            Term::Ite(p, a, b) => {
                format!("(.ite {} {} {})", self.expr(p), self.expr(a), self.expr(b))
            }
            Term::Infix(op, a, b) => {
                let code = match op {
                    Op::Add => "add",
                    Op::Sub => "sub",
                    Op::Mul => "mul",
                    Op::Div => "div",
                    Op::Mod => "mod",
                    Op::Ge => "ge",
                    Op::Gt => "gt",
                    Op::Le => "le",
                    Op::Lt => "lt",
                    Op::Eq => "eq",
                    Op::And => "conj",
                    Op::Imp => "imp",
                    _ => panic!("unexpected operation in checked schema: {op:?}"),
                };
                format!("(.bin .{code} {} {})", self.expr(a), self.expr(b))
            }
            Term::Forall(b, Carrier::Int, body) => {
                let n = self.next;
                self.next += 1;
                assert!(self.ids.insert(b.id, (n, false)).is_none());
                let result = self.expr(body);
                self.ids.remove(&b.id);
                format!("(.allI {n} {result})")
            }
            Term::App(f, args) => {
                let head = match (f.as_ref(), args.len()) {
                    (Term::SpecFn { module, name }, n @ (1 | 2 | 3 | 6)) => {
                        format!(".call{n} ({module:?},{name:?})")
                    }
                    (Term::Const("Makoto.Seq.len"), 1) => ".len".into(),
                    (Term::Const("Makoto.Seq.get"), 2) => ".bin .get".into(),
                    _ => panic!("unexpected call in checked schema: {f:?}"),
                };
                let args: Vec<_> = args.iter().map(|x| self.expr(x)).collect();
                format!("({head} {})", args.join(" "))
            }
            _ => panic!("unexpected expression in checked schema: {t:?}"),
        }
    }
}

pub fn publications(defs: &DefinitionBodies, pkg: &kamotsu::Package) -> Vec<Json> {
    let mut entries = Vec::new();
    for decl in &pkg.program().spec_fns {
        let (module, name) = (&decl.name.module, &decl.name.name);
        let head = Term::SpecFn {
            module: module.clone(),
            name: name.clone(),
        };
        let Some(recognized) = form(defs, &head) else {
            continue;
        };
        let (carriers, result) = defs.datatypes().signature(module, name).unwrap();
        let vars: Vec<_> = carriers
            .iter()
            .enumerate()
            .map(|(i, _)| Bv::new(format!("arg{i}")))
            .collect();
        let actuals: Vec<_> = vars.iter().map(Bv::var).collect();
        let args = app(head.clone(), actuals.clone());
        let observed = defs
            .observed_body(&args, &vars.iter().map(|v| v.id).collect())
            .unwrap();
        assert_eq!(
            classify(&head, carriers, result, &actuals, &observed),
            Some(recognized)
        );
        let lists: Vec<_> = carriers
            .iter()
            .map(|c| matches!(c, Carrier::List(_)))
            .collect();
        let ids = vars
            .iter()
            .enumerate()
            .map(|(i, v)| (v.id, (i, lists[i])))
            .collect();
        let mut scope = Scope {
            params: &vars,
            ids,
            next: vars.len(),
            guards: Vec::new(),
        };
        let body = match (&recognized, &observed) {
            (Form::Marked, Term::Ite(d, yes, no)) => {
                let count = infix(Op::Ge, actuals[2].clone(), int(0));
                format!(
                    "(.ite {} {} {})",
                    scope.guard(d, &count),
                    scope.expr(yes),
                    scope.expr(no)
                )
            }
            _ => scope.expr(&observed),
        };
        let (form, radix) = match recognized {
            Form::Power => ("power", 0),
            Form::Marked => ("marked", 0),
            Form::Length(r) => ("width", r),
            Form::Shortest(r) => ("shortest", r),
        };
        entries.push(
            json!({"module":module,"name":name,"form":form,"radix":radix,
                            "lists":lists,"body":body,"guards":scope.guards}),
        );
    }
    entries
}
