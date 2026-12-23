//! Accept a second function as a guide only if it takes the same inputs and
//! cannot reach the objective, whose calls must all be counted.
use makoto_core::{Block, Callee, FnId, Func, Program, QName, StmtKind, Ty};
use std::collections::BTreeSet;

pub(super) fn load(p: &Program, objective: FnId, name: &QName) -> Result<FnId, String> {
    let fail = |e: String| format!("--guide: {e}");
    let id = super::fit::measurable(p, name).map_err(fail)?;
    let (a, b) = (p.func(objective), p.func(id));
    let signature = |f: &Func| -> Vec<_> {
        let params = f.params.iter();
        params
            .map(|v| (v.mode, f.locals[v.local.index()].ty.clone()))
            .collect()
    };
    if signature(a) != signature(b) {
        return Err(fail(format!("{name} needs the parameters of {}", a.name)));
    }
    if !matches!(b.ret, Ty::Int(_) | Ty::BigInt | Ty::BigUint) {
        return Err(fail(format!("{name} needs a single integer result")));
    }
    if !b.requires.is_empty() {
        return Err(fail(format!("{name} cannot have a precondition")));
    }
    let mut waiting = vec![id];
    let mut seen = BTreeSet::from([id]);
    while let Some(id) = waiting.pop() {
        if id == objective {
            return Err(fail(format!("{name} evaluates {}", a.name)));
        }
        let mut found = Vec::new();
        p.func(id).body.iter().for_each(|b| calls(b, &mut found));
        waiting.extend(found.into_iter().filter(|f| seen.insert(*f)));
    }
    Ok(id)
}

fn calls(block: &Block, found: &mut Vec<FnId>) {
    for stmt in block {
        match &stmt.kind {
            StmtKind::Call { callee, .. } => {
                let Callee::Fn(f) = callee;
                found.push(*f);
            }
            StmtKind::If {
                then_block,
                else_block,
                ..
            } => {
                calls(then_block, found);
                calls(else_block, found);
            }
            StmtKind::Switch { arms, .. } => arms.iter().for_each(|a| calls(&a.body, found)),
            StmtKind::While { head, body, .. } => {
                calls(head, found);
                calls(body, found);
            }
            _ => {}
        }
    }
}
