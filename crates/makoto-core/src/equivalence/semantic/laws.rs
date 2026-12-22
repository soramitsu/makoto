//! Check relations on arbitrary pairs/triples of values in one BDD arena.
//! Initial arguments are fixed across the entire triple. Reduced roots
//! identify extensional duplicates even across distinct predicate bodies.
use super::{predicate, witness, Bit, Checker, Value, ONE, ZERO};
use crate::{
    refinement::{Laws, Plan, Predicate},
    FnId, Program, Ty,
};
use serde_json::{json, Value as Json};
use std::collections::BTreeMap;

fn domain(
    cx: &mut Checker,
    p: &Program,
    pre: &[Value],
    ty: &Ty,
    objectives: &[&Predicate],
    laws: Laws,
) -> Option<Result<(), String>> {
    let x = cx.fresh(p, ty, 0)?;
    let y = cx.fresh(p, ty, 0)?;
    let z = cx.fresh(p, ty, 0)?;
    let mut inputs = pre.to_vec();
    inputs.extend([x.clone(), y.clone(), z.clone()]);
    cx.stats.input_coordinates = cx.inputs;
    let mut roots = BTreeMap::new();
    for pred in objectives {
        let f = &p.func(pred.id).name;
        let holds = |cx: &mut Checker, a: &Value, b: &Value| {
            let mut args = if pred.with_inputs {
                cx.charge(pre.len())?;
                pre.to_vec()
            } else {
                vec![]
            };
            args.extend([a.clone(), b.clone()]);
            predicate::evaluate(cx, p, pred.id, ONE, &args)
        };
        let xy = holds(cx, &x, &y)?;
        if let Some(other) = roots.insert(xy, f) {
            return Some(Err(format!(
                "duplicate Pareto objectives {other} and {f} agree on every input and outcome pair"
            )));
        }
        if laws == Laws::None {
            continue;
        }
        let failure = |cx: &mut Checker, law: &str, bad: Bit| {
            Some(Err(format!(
                "{f} fails {law} (shared inputs followed by x, y, z){}",
                witness::explain(cx, bad, &inputs)
            )))
        };
        let xx = holds(cx, &x, &x)?;
        if xx != ONE {
            let bad = cx.bdd.not(xx)?;
            return failure(cx, "reflexivity", bad);
        }
        let yz = holds(cx, &y, &z)?;
        let xz = holds(cx, &x, &z)?;
        let premise = cx.bdd.and(xy, yz)?;
        let no = cx.bdd.not(xz)?;
        let bad = cx.bdd.and(premise, no)?;
        if bad != ZERO {
            return failure(cx, "transitivity", bad);
        }
        if laws != Laws::Preorder {
            let yx = holds(cx, &y, &x)?;
            if matches!(laws, Laws::PartialOrder | Laws::TotalOrder) {
                let tied = cx.bdd.and(xy, yx)?;
                let same = cx.equal_guard(tied, &x, &y)?;
                let bad = cx.bdd.xor(tied, same)?;
                if bad != ZERO {
                    return failure(cx, "antisymmetry", bad);
                }
            }
            if matches!(laws, Laws::TotalOrder | Laws::TotalPreorder) {
                let comparable = cx.bdd.or(xy, yx)?;
                if comparable != ONE {
                    let bad = cx.bdd.not(comparable)?;
                    return failure(cx, "totality", bad);
                }
            }
        }
    }
    Some(Ok(()))
}

pub(crate) fn check_laws(
    p: &Program,
    entry: FnId,
    plan: &Plan,
    laws: Laws,
) -> Result<Json, String> {
    if laws == Laws::None && plan.predicates.len() < 2 {
        return Ok(Json::Null);
    }
    let mut cx = Checker::new();
    let f = p.func(entry);
    let unsupported = "unable to check relation laws or distinguish objectives on the full domain";
    let pre = f
        .params
        .iter()
        .map(|arg| cx.fresh(p, &f.locals[arg.local.index()].ty, 0))
        .collect::<Option<Vec<_>>>()
        .ok_or(unsupported)?;
    if !plan.predicates.is_empty() {
        domain(
            &mut cx,
            p,
            &pre,
            &f.ret,
            &plan.predicates.iter().collect::<Vec<_>>(),
            laws,
        )
        .ok_or(unsupported)??;
    }
    if laws != Laws::None {
        for (i, pred) in &plan.states {
            let ty = &f.locals[f.params[*i].local.index()].ty;
            domain(&mut cx, p, &pre, ty, &[pred], laws).ok_or(unsupported)??;
        }
    }
    Ok(
        json!({"domain":"all","distinct_result_relations":plan.predicates.len(),"decision_nodes":cx.bdd.nodes()}),
    )
}
