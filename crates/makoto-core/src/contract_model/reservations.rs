//! The strict pass only removes reservations which must succeed without
//! consulting the allocator. The conditional pass assumes success in
//! BOTH checked executions. Never use the conditional pass for strict equality.
//! A successful VecTryReserve preserves length and elements. Its result
//! is true and its capacity effect is private when no reachable code
//! observes capacity. The source checker separately establishes space at
//! each push. No push, argument calculation, or capacity check is erased.
use super::{Ids, Model, Slots, Table};
use crate::{
    Arg, Block, Callee, FnId, HeapOp, Intrinsic, LocalId, Operand, Rvalue, Stmt, StmtKind, Ty, UnOp,
};

pub(super) fn normalize(m: &mut Model) -> Option<usize> {
    simplify(m, false)
}

/// Keep all potentially fallible calls and their entire failure paths.
pub(super) fn elide_redundant(m: &mut Model) -> Option<usize> {
    simplify(m, true)
}

fn simplify(m: &mut Model, strict: bool) -> Option<usize> {
    let mut ids = Ids::preserving(m)?;
    let mut reserve = Vec::new();
    let mut pushes = Vec::new();
    for f in &m.fns {
        pushes.push(f.intrinsic == Some(Intrinsic::Heap(HeapOp::VecPush)));
        if !strict && f.intrinsic == Some(Intrinsic::Heap(HeapOp::VecCapacity)) {
            return None;
        }
        reserve.push(f.intrinsic == Some(Intrinsic::Heap(HeapOp::VecTryReserve)));
    }
    let mut removed = 0;
    for f in &mut m.fns {
        let mut trace = Slots(
            (0..u32::try_from(f.locals.len()).ok()?)
                .map(|i| Some(LocalId(i)))
                .collect(),
            Some(Default::default()),
        );
        let mut uses = vec![0usize; f.locals.len()];
        for p in &f.params {
            uses[p.local.index()] += 1;
        }
        ids.block(&mut trace, &mut f.body)?;
        for id in trace.1? {
            uses[id.index()] += 1;
        }
        let pass = Pass {
            uses: &uses,
            types: &f.locals,
            reserve: &reserve,
        };
        removed += if strict {
            pass.strict(&mut f.body, &pushes)?
        } else {
            pass.block(&mut f.body)?
        };
    }
    if removed > 0 {
        // A differently placed reserve can change the first-discovery
        // order of all later callees. Rebuild just the reachable function
        // table, retaining types, constants, recursion and sharing.
        ids.fns = Table::default();
        ids.fns.intern(0)?;
        let mut old = std::mem::take(&mut m.fns)
            .into_iter()
            .map(Some)
            .collect::<Vec<_>>();
        while let Some(&id) = ids.fns.order.get(m.fns.len()) {
            let mut f = old.get_mut(id as usize)?.take()?;
            let mut slots = Slots(
                (0..u32::try_from(f.locals.len()).ok()?)
                    .map(|i| Some(LocalId(i)))
                    .collect(),
                None,
            );
            ids.block(&mut slots, &mut f.body)?;
            m.fns.push(f);
        }
    }
    Some(removed)
}

struct Pass<'a> {
    uses: &'a [usize],
    types: &'a [Ty],
    reserve: &'a [bool],
}

impl Pass<'_> {
    // Recognize a single-use chain from the call through the optional
    // source binding to the failure guard. Requiring exactly the binding
    // and its one consumer excludes shared slots and later observations.
    fn failure_guard(&self, mut flag: LocalId, tail: &[Stmt]) -> Option<usize> {
        let private =
            |id: LocalId| self.types[id.index()] == Ty::Bool && self.uses[id.index()] == 2;
        if !private(flag) {
            return None;
        }
        let mut i = 0;
        if let StmtKind::Let {
            dst,
            rv: Rvalue::Use(Operand::Copy(id)),
        } = &tail.first()?.kind
        {
            if *id != flag || !private(*dst) {
                return None;
            }
            flag = *dst;
            i += 1;
        }
        let StmtKind::Let {
            dst,
            rv:
                Rvalue::Unary {
                    op: UnOp::Not,
                    arg: Operand::Copy(id),
                },
        } = &tail.get(i)?.kind
        else {
            return None;
        };
        if *id != flag || !private(*dst) {
            return None;
        }
        let StmtKind::If {
            cond: Operand::Copy(cond),
            else_block,
            ..
        } = &tail.get(i + 1)?.kind
        else {
            return None;
        };
        (*cond == *dst && else_block.is_empty()).then_some(i + 2)
    }

    // A successful reserve guarantees at least n spare slots. Only
    // pushes on that vector may consume the credit between calls.
    // Never transfer facts across block boundaries or assume a growth
    // factor. Keep every possible failure path.
    fn strict(&self, block: &mut Block, pushes: &[bool]) -> Option<usize> {
        let mut removed = 0;
        let mut credit: Option<(LocalId, u64)> = None;
        let mut input = std::mem::take(block).into_iter();
        while let Some(mut s) = input.next() {
            match &mut s.kind {
                StmtKind::Call {
                    dst: Some(flag),
                    callee: Callee::Fn(FnId(i)),
                    args,
                    ..
                } if *self.reserve.get(*i as usize)? => {
                    if let [Arg::Mut(place), Arg::Value(Operand::Const(crate::ConstVal::Int {
                        value,
                        ty: crate::IntTy::Usize,
                    }))] = args.as_slice()
                    {
                        if place.proj.is_empty()
                            && matches!(self.types[place.local.index()], Ty::Vec(_))
                        {
                            let n = value.parse::<u64>().ok()?;
                            if let Some(guard) = self.failure_guard(*flag, input.as_slice()) {
                                let known = credit
                                    .filter(|(v, _)| *v == place.local)
                                    .map_or(0, |(_, n)| n);
                                if n <= known {
                                    input.nth(guard - 1)?;
                                    removed += 1;
                                    continue;
                                }
                                // Only the success path may reach the next statement.
                                if matches!(&input.as_slice()[guard-1].kind,
                                    StmtKind::If{then_block,..} if matches!(then_block.last().map(|s|&s.kind),Some(StmtKind::Return{..})))
                                {
                                    credit = Some((place.local, n));
                                    block.push(s);
                                    block.extend(input.by_ref().take(guard));
                                    continue;
                                }
                            }
                        }
                    }
                    credit = None;
                }
                StmtKind::Call {
                    callee: Callee::Fn(FnId(i)),
                    args,
                    ..
                } if *pushes.get(*i as usize)? => {
                    credit = credit.and_then(|(v, n)| match args.as_slice() {
                        [Arg::Mut(place), Arg::Value(_)]
                            if place.proj.is_empty() && place.local == v =>
                        {
                            Some((v, n.checked_sub(1)?))
                        }
                        _ => None,
                    });
                }
                StmtKind::If {
                    then_block,
                    else_block,
                    ..
                } => {
                    removed +=
                        self.strict(then_block, pushes)? + self.strict(else_block, pushes)?;
                    credit = None;
                }
                StmtKind::While { head, body, .. } => {
                    removed += self.strict(head, pushes)? + self.strict(body, pushes)?;
                    credit = None;
                }
                StmtKind::Switch { arms, .. } => {
                    for arm in arms {
                        removed += self.strict(&mut arm.body, pushes)?;
                    }
                    credit = None;
                }
                _ => credit = None,
            }
            block.push(s);
        }
        Some(removed)
    }

    fn block(&self, block: &mut Block) -> Option<usize> {
        let mut removed = 0;
        let mut input = std::mem::take(block).into_iter();
        while let Some(mut s) = input.next() {
            match &mut s.kind {
                StmtKind::Call {
                    dst,
                    callee: Callee::Fn(FnId(i)),
                    args,
                    ..
                } if *self.reserve.get(*i as usize)? => {
                    let [Arg::Mut(v), Arg::Value(Operand::Const(_) | Operand::Copy(_))] =
                        args.as_slice()
                    else {
                        return None;
                    };
                    if !v.proj.is_empty() || !matches!(self.types[v.local.index()], Ty::Vec(_)) {
                        return None;
                    }
                    let count = self.failure_guard((*dst)?, input.as_slice())?;
                    input.nth(count - 1)?;
                    removed += 1;
                    continue;
                }
                StmtKind::If {
                    then_block,
                    else_block,
                    ..
                } => {
                    removed += self.block(then_block)? + self.block(else_block)?;
                }
                StmtKind::While { head, body, .. } => {
                    removed += self.block(head)? + self.block(body)?;
                }
                StmtKind::Switch { arms, .. } => {
                    for arm in arms {
                        removed += self.block(&mut arm.body)?;
                    }
                }
                _ => {}
            }
            block.push(s);
        }
        Some(removed)
    }
}
