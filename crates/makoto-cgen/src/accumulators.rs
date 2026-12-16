//! Keep a loop-local record in registers across calls to a bounded update
//! function. Only the private implementation receives the release hint.
use crate::counted_calls::charge;
use crate::walk::walk_block;
use makoto_core::*;

const MAX_SITES: usize = 12;
const MAX_BODY_COST: usize = 512;

#[derive(Default)]
struct Calls {
    total: usize,
    production: usize,
    loop_local: bool,
}

fn eligible(p: &Program, f: &Func) -> bool {
    if f.inline_always || !f.effects.is_empty() || !f.decreases.is_empty() || !f.ret.is_scalar(p) {
        return false;
    }
    let mut params = f
        .params
        .iter()
        .filter(|a| a.mode != ParamMode::Ghost)
        .peekable();
    let Some(first) = params.next() else {
        return false;
    };
    if first.mode != ParamMode::RefMut
        || !matches!(f.locals[first.local.index()].ty, Ty::Struct(_))
        || params.peek().is_none()
        || !params.all(|a| a.mode == ParamMode::Value && f.locals[a.local.index()].ty.is_scalar(p))
    {
        return false;
    }
    let mut budget = MAX_BODY_COST;
    f.body
        .as_ref()
        .is_some_and(|body| charge(p, body, &mut budget).is_some())
}

pub(crate) fn infer(p: &Program) -> Vec<bool> {
    let mut calls: Vec<_> = p.fns.iter().map(|_| Calls::default()).collect();
    for caller in &p.fns {
        let Some(body) = &caller.body else { continue };
        // Count Core call sites before guarded loops split into two C paths.
        // Tests still contribute to the expansion limit.
        walk_block(body, false, &mut |stmt, _, in_loop| {
            if let StmtKind::Call {
                callee: Callee::Fn(id),
                args,
                ..
            } = &stmt.kind
            {
                let c = &mut calls[id.index()];
                c.total += 1;
                if !caller.test {
                    c.production += 1;
                    c.loop_local = in_loop
                        && matches!(args.first(), Some(Arg::Mut(place))
                        if place.proj.is_empty() && place.local.index() >= caller.params.len());
                }
            }
            Some(())
        });
    }
    calls
        .iter()
        .zip(&p.fns)
        .map(|(c, f)| c.production == 1 && c.loop_local && c.total <= MAX_SITES && eligible(p, f))
        .collect()
}
