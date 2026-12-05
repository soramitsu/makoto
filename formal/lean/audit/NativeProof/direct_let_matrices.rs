use serde_json::{json, Value};
use ukehi::term::{Bv, Carrier, Term};
use ukehi::{Goal, GoalBinder, Hyp};

pub(super) fn observe() -> Value {
    let ids: [Bv; 6] = std::array::from_fn(|_| Bv::new("x"));
    let list = Carrier::List(Box::new(Carrier::Int));
    let binders: Vec<_> = ids
        .iter()
        .enumerate()
        .map(|(pos, bv)| GoalBinder {
            bv: bv.clone(),
            carrier: match pos {
                2 => list.clone(),
                5 => Carrier::Prop,
                _ => Carrier::Int,
            },
            source: String::new(),
        })
        .collect();
    let goal = |carrier: Carrier, include_claim: bool| {
        let scoped = Term::Let(
            Bv::new("x"),
            carrier,
            Box::new(ids[2].var()),
            Box::new(Term::Const("unrecognized")),
        );
        let mut terms = vec![scoped];
        if include_claim {
            terms.push(ids[5].var());
        }
        Goal {
            binders: binders.clone(),
            hyps: terms
                .into_iter()
                .map(|term| Hyp {
                    term,
                    origin: String::new(),
                })
                .collect(),
            claim: ids[5].var(),
        }
    };
    let mut observed = Vec::new();
    for keep_claim in [true, false] {
        let g = goal(list.clone(), keep_claim);
        let (rows, omitted) = super::lower::lower_with_notes(&g).unwrap();
        assert!(omitted.is_some(), "missing unsupported-premise diagnostic");
        assert_eq!(super::lower::replay_cuts(&g, &[]).unwrap(), rows);
        observed.push(json!(rows));
    }
    let err = super::lower::lower_with_notes(&goal(Carrier::Int, true)).unwrap_err();
    assert!(err.contains("invalid operand or carrier"), "{err}");
    observed.push(Value::Null);
    Value::Array(observed)
}
