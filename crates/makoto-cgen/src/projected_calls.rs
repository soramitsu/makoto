//! Inline a pure array producer at a call that consumes a single literal lane.
//! Estimate the removable arithmetic by tracing each output lane backwards.
use crate::walk::{inputs, operand, walk};
use makoto_core::*;
use std::cell::OnceCell;
use std::collections::BTreeSet;

const MAX_LANES: u32 = 8;
const MAX_BODY: usize = 8192;
const MAX_LEAF: usize = 32;
const MAX_SITES: usize = 4;
const MAX_EXPANSION: usize = 32_768;
const MIN_SAVED: usize = 8;

fn scalar_expr(rv: &Rvalue) -> Option<usize> {
    match rv {
        Rvalue::Use(_) | Rvalue::Coerce(_) => Some(0),
        Rvalue::Unary { .. } | Rvalue::Binary { .. } | Rvalue::Cast { .. } => Some(1),
        _ => None,
    }
}

// Only look through small by-value scalar leaf calls. Expanding an opaque
// call might duplicate a loop, recursion or observable work.
fn leaf_cost(p: &Program, f: &Func) -> Option<usize> {
    let body = f.body.as_ref()?;
    if body.len() > MAX_LEAF
        || !f.effects.is_empty()
        || !f.ret.is_scalar(p)
        || f.params.iter().any(|a| {
            a.mode != ParamMode::Ghost
                && (a.mode != ParamMode::Value || !f.locals[a.local.index()].ty.is_scalar(p))
        })
    {
        return None;
    }
    let (ret, stmts) = body.split_last()?;
    if !matches!(ret.kind, StmtKind::Return { value: Some(_) }) {
        return None;
    }
    let mut cost = 0;
    for stmt in stmts {
        match &stmt.kind {
            StmtKind::Let { rv, .. } => cost += scalar_expr(rv)?,
            StmtKind::Ghost(_) => {}
            _ => return None,
        }
    }
    Some(cost)
}

struct Producer {
    profitable: u8,
    expansion: usize,
}

fn producer(p: &Program, f: &Func, leaves: &[Option<usize>]) -> Option<Producer> {
    let Ty::Array(elem, lanes @ 2..=MAX_LANES) = &f.ret else {
        return None;
    };
    if !elem.is_scalar(p)
        || !f.effects.is_empty()
        || f.inline_always
        || f.params.iter().any(|a| a.mode == ParamMode::RefMut)
    {
        return None;
    }
    let body = f.body.as_ref()?;
    if body.len() > MAX_BODY {
        return None;
    }
    let [stmts @ .., make, ret] = body.as_slice() else {
        return None;
    };
    let StmtKind::Let {
        dst,
        rv: Rvalue::Array(values),
    } = &make.kind
    else {
        return None;
    };
    let StmtKind::Return {
        value: Some(Operand::Copy(returned) | Operand::Move(returned)),
    } = ret.kind
    else {
        return None;
    };
    if *dst != returned {
        return None;
    }

    let mut needed = vec![0u8; f.locals.len()];
    for (i, value) in values.iter().enumerate() {
        operand(value, &mut |id, _| needed[id.index()] |= 1 << i);
    }
    let mut saved = [0; MAX_LANES as usize];
    let mut work = 0;
    let mut expansion = body.len();
    for s in stmts.iter().rev() {
        let (dst, cost) = match &s.kind {
            StmtKind::BoundsCheck { dst, .. } => (*dst, 0),
            StmtKind::Let { dst, rv } if f.locals[dst.index()].ty.is_scalar(p) => (
                *dst,
                if matches!(rv, Rvalue::Load(_) | Rvalue::Len(_)) {
                    0
                } else {
                    scalar_expr(rv)?
                },
            ),
            StmtKind::Call {
                dst: Some(dst),
                callee: Callee::Fn(id),
                ..
            } => {
                let cost = leaves[id.index()]?;
                expansion += p.func(*id).body.as_ref()?.len();
                if expansion > MAX_EXPANSION {
                    return None;
                }
                (*dst, cost)
            }
            StmtKind::Ghost(_) => continue,
            _ => return None,
        };
        let mask = std::mem::take(&mut needed[dst.index()]);
        if mask != 0 {
            inputs(s, |id, _| needed[id.index()] |= mask);
            work += cost;
            for (i, count) in saved[..*lanes as usize].iter_mut().enumerate() {
                if mask & (1 << i) == 0 {
                    *count += cost;
                }
            }
        }
    }
    let mut profitable = 0;
    for (i, cost) in saved[..*lanes as usize].iter().enumerate() {
        if *cost >= MIN_SAVED && *cost * 4 >= work {
            profitable |= 1 << i;
        }
    }
    (profitable != 0).then_some(Producer {
        profitable,
        expansion,
    })
}

// A source binding commonly copies the fresh call temporary before the check.
// Whole-function use counts close the chain against extra reads on another path.
fn projection(mut root: LocalId, mut rest: &[Stmt], reads: &[u8]) -> Option<u32> {
    while let [Stmt {
        kind:
            StmtKind::Let {
                dst,
                rv: Rvalue::Use(Operand::Copy(id) | Operand::Move(id)),
            },
        ..
    }, tail @ ..] = rest
    {
        if *id != root || reads[root.index()] != 1 {
            return None;
        }
        root = *dst;
        rest = tail;
    }
    let [check, load, ..] = rest else { return None };
    let StmtKind::BoundsCheck {
        dst,
        index: Operand::Const(index),
        place: p,
    } = &check.kind
    else {
        return None;
    };
    let StmtKind::Let {
        rv: Rvalue::Load(q),
        ..
    } = &load.kind
    else {
        return None;
    };
    if reads[root.index()] != 2
        || p.local != root
        || !p.proj.is_empty()
        || q.local != root
        || q.proj != [Proj::Index(*dst)]
    {
        return None;
    }
    index.as_int()?.0.try_into().ok()
}

#[derive(Default)]
pub(crate) struct Plan {
    producers: BTreeSet<FnId>,
    sites: BTreeSet<(FnId, Site)>,
}

impl Plan {
    pub(crate) fn analyze(p: &Program, reuse: &crate::predicate_reuse::Reuse) -> Self {
        let mut plan = Self::default();
        let leaves: Vec<_> = p.fns.iter().map(|f| leaf_cost(p, f)).collect();
        let producers: Vec<_> = p
            .fns
            .iter()
            .enumerate()
            .map(|(i, f)| {
                if reuse.slots(i).is_empty() {
                    producer(p, f, &leaves)
                } else {
                    None
                }
            })
            .collect();
        if producers.iter().all(Option::is_none) {
            return plan;
        }
        let mut groups = vec![Vec::new(); p.fns.len()];
        for (caller, f) in p.fns.iter().enumerate() {
            let Some(body) = &f.body else { continue };
            let reads = OnceCell::new();
            walk(body, &mut |s, rest| {
                if let StmtKind::Call {
                    dst: Some(dst),
                    callee: Callee::Fn(callee),
                    ..
                } = s.kind
                {
                    if let Some(candidate) = &producers[callee.index()] {
                        let counts = reads.get_or_init(|| {
                            let mut counts = vec![0u8; f.locals.len()];
                            walk(body, &mut |stmt, _| {
                                inputs(stmt, |id, _| {
                                    counts[id.index()] = counts[id.index()].saturating_add(1)
                                });
                                Some(())
                            });
                            counts
                        });
                        if projection(dst, rest, counts).is_some_and(|lane| {
                            lane < MAX_LANES && candidate.profitable & (1 << lane) != 0
                        }) {
                            let group = &mut groups[callee.index()];
                            if group.len() <= MAX_SITES {
                                group.push((FnId(caller as u32), s.site));
                            }
                        }
                    }
                }
                Some(())
            });
        }
        for (id, (group, producer)) in groups.into_iter().zip(producers).enumerate() {
            let Some(producer) = producer else { continue };
            if !group.is_empty()
                && group.len() <= MAX_SITES
                && group.len() * producer.expansion <= MAX_EXPANSION
            {
                plan.producers.insert(FnId(id as u32));
                plan.sites.extend(group);
            }
        }
        plan
    }

    pub(crate) fn body(&self, id: FnId) -> bool {
        self.producers.contains(&id)
    }

    pub(crate) fn direct(&self, caller: FnId, site: Site) -> bool {
        self.sites.contains(&(caller, site))
    }
}
