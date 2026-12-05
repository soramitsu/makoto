// Compiled in the same module as the private production term and hypothesis visitors.
use serde_json::{json, Value as Json};
use ukehi::term::Bv;

fn value(v: &Value) -> Json {
    match v {
        Value::Int(row) => json!(["int", row]),
        Value::Bool(id) => json!(["bool", id]),
        Value::Prop(id) => json!(["prop", id]),
        Value::Sequence { element, length } => {
            let tag = match element {
                Carrier::Int => 0,
                Carrier::Bool => 1,
                _ => panic!("unexpected fixture element kind"),
            };
            json!(["list", tag, length])
        }
    }
}

fn let_expr(id: &Bv, carrier: Carrier, rhs: Term, body: Term) -> Term {
    Term::Let(id.clone(), carrier, Box::new(rhs), Box::new(body))
}

pub(super) fn observe(build: impl FnOnce(&[Bv; 9]) -> Vec<(bool, Term)>) -> Json {
    // Distinct IDs have the same printed spelling. Two unrelated integer
    // parameters occupy declaration positions 0 and 5.
    let ids: [Bv; 9] = std::array::from_fn(|_| Bv::new("x"));
    let kinds = [
        Sort::Int,
        Sort::List(&Carrier::Int),
        Sort::List(&Carrier::Int),
        Sort::Bool,
        Sort::Prop,
        Sort::Int,
    ];
    let mut ctx = Lowering {
        width: kinds.len() + 1,
        bound: kinds
            .into_iter()
            .enumerate()
            .map(|(i, k)| (ids[i].id, (i, k)))
            .collect(),
        locals: BTreeMap::new(),
        columns: BTreeMap::new(),
        length_facts: vec![],
        formulas: vec![],
        interned: HashMap::new(),
        terms: 0,
    };
    ctx.locals.insert(ids[6].id, Value::Int(ctx.constant(9)));
    let mut steps = vec![];
    for (premise, expr) in build(&ids) {
        let evaluated = if premise {
            ctx.hypothesis(&expr).map(Value::Prop)
        } else {
            ctx.term(&expr, 0)
        };
        let outcome = match evaluated {
            Ok(v) => json!(["ok", value(&v)]),
            Err(LowerError::InvalidOrLimit(_)) => json!(["invalid"]),
            Err(LowerError::Unsupported(_)) => json!(["unsupported"]),
        };
        let mut positions: Vec<_> = ctx.columns.iter().map(|(p, (col, _))| (*col, *p)).collect();
        positions.sort_unstable();
        let used: Vec<_> = positions
            .iter()
            .enumerate()
            .map(|(i, (col, p))| {
                assert_eq!(*col, i + 1);
                p
            })
            .collect();
        let cache: Vec<_> = (0..kinds.len())
            .map(|i| ctx.columns.get(&i).map(|(_, v)| value(v)))
            .collect();
        let locals: Vec<_> = ids
            .iter()
            .map(|id| ctx.locals.get(&id.id).map(value))
            .collect();
        let graph: Vec<_> = ctx
            .formulas
            .iter()
            .map(|node| match node {
                Formula::Nonnegative(row) => json!(["atom", row]),
                Formula::And(i, j) => json!(["conj", i, j]),
                Formula::Constant(b) => json!(["literal", b]),
                _ => panic!("unexpected node for scoped fixture"),
            })
            .collect();
        steps.push(json!([
            outcome,
            used,
            cache,
            locals,
            ctx.length_facts,
            graph
        ]));
    }
    json!(steps)
}
