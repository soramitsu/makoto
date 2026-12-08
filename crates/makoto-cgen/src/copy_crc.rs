//! Carry one disjoint byte copy through intervening helpers to a checksum reader.
//!
//! A specialization tracks a single slice loan through helper calls. The copy
//! source must descend exclusively through shared loans from an immutable
//! parameter of the pair's caller. Both pointers therefore stay live, and the
//! source stays unchanged until the caller drains the pending write. No pointer
//! to a callee's temporary slice descriptor is retained. Core loan checking
//! excludes other aliases of the mutable output. Every operation that can
//! observe its bytes either forwards the same loan or drains the write first.
//! All ordinary entry points keep their original calling convention.

use crate::{crc_loop::CrcRange, parallel_loops::LoopPlan, predicate_reuse::Reuse, Mode};
use makoto_core::*;
use std::collections::BTreeSet;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(crate) struct Route {
    pub dst: LocalId,
    // Some for the copy producer, None for the checksum consumer.
    pub src: Option<LocalId>,
}

/// Unrelated scalar helpers can still terminate a checked execution. Pass
/// the pending write to their fault sites so it is visible before exit.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(crate) enum Path {
    Loan(Route),
    OnFault,
}

impl Path {
    pub fn name(self, id: FnId) -> String {
        match self {
            Self::Loan(r) => r.name(id),
            Self::OnFault => format!("mk_pending_fault_{}", id.0),
        }
    }
}

impl Route {
    fn name(self, id: FnId) -> String {
        match self.src {
            Some(src) => format!("mk_pending_copy_{}_{}_{}", id.0, self.dst.0, src.0),
            None => format!("mk_pending_read_{}_{}", id.0, self.dst.0),
        }
    }

    fn supported(self, f: &Func) -> bool {
        matches!(f.locals[self.dst.index()].ty, Ty::Slice(_))
            && f.params.iter().any(|p| {
                p.local == self.dst && matches!(p.mode, ParamMode::Ref | ParamMode::RefMut)
            })
            && self.src.is_none_or(|src| src != self.dst && shared(f, src))
    }

    // A second loan of the output would escape our observation barriers.
    fn through(self, f: &Func, args: &[Arg]) -> Option<Self> {
        let actual = |id| {
            let n = f
                .params
                .iter()
                .filter(|p| p.mode != ParamMode::Ghost)
                .position(|p| p.local == id)?;
            args.get(n)
        };
        let (Arg::Mut(out) | Arg::Shared(out)) = actual(self.dst)? else {
            return None;
        };
        if !out.proj.is_empty() || args.iter().filter(|a| borrows(a, out.local)).count() != 1 {
            return None;
        }
        let src = if let Some(id) = self.src {
            let Arg::Shared(input) = actual(id)? else {
                return None;
            };
            Some(input.local)
        } else {
            None
        };
        Some(Self {
            dst: out.local,
            src,
        })
    }
}

fn shared(f: &Func, id: LocalId) -> bool {
    f.params
        .iter()
        .any(|p| p.local == id && p.mode == ParamMode::Ref)
}

pub(crate) fn borrows(a: &Arg, id: LocalId) -> bool {
    matches!(a, Arg::Shared(p) | Arg::Mut(p) if p.local == id)
}

pub(crate) struct Routes(Vec<BTreeSet<Route>>);

impl Routes {
    pub fn analyze(p: &Program, crc: &[Option<CrcRange>], reuse: &Reuse, mode: Mode) -> Self {
        let mut paths = Self(vec![BTreeSet::new(); p.fns.len()]);
        if crc.iter().all(Option::is_none) {
            return paths;
        }
        // Only parameter roots cross a call boundary. This finite fixed point
        // also handles recursive helpers without expanding their call trees.
        let mut edges = vec![];
        for (i, f) in p.fns.iter().enumerate() {
            if !reuse.slots(i).is_empty() || crate::utf8_words::recognize(p, FnId(i as u32)) {
                continue;
            }
            if let Some(c) = &crc[i] {
                paths.0[i].insert(Route {
                    dst: c.data,
                    src: None,
                });
                continue;
            }
            let Some(body) = &f.body else { continue };
            let mut blocks = vec![body];
            while let Some(block) = blocks.pop() {
                for s in block {
                    match &s.kind {
                        StmtKind::If {
                            then_block,
                            else_block,
                            ..
                        } => blocks.extend([then_block, else_block]),
                        StmtKind::Switch { arms, .. } => {
                            blocks.extend(arms.iter().map(|a| &a.body))
                        }
                        StmtKind::Call {
                            callee: Callee::Fn(id),
                            args,
                            ..
                        } => edges.push((i, *id, args)),
                        StmtKind::While {
                            head, cond, body, ..
                        } => {
                            if let Some((dst, src)) = LoopPlan::analyze(f, head, cond, body, mode, None)
                                .and_then(|plan| plan.byte_copy())
                            {
                                let r = Route {
                                    dst,
                                    src: Some(src),
                                };
                                if r.supported(f) {
                                    paths.0[i].insert(r);
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        loop {
            let mut changed = false;
            for &(i, id, args) in &edges {
                let mapped: Vec<_> = paths.mapped(p, id, args).map(|(_, outer)| outer).collect();
                for r in mapped {
                    if r.supported(&p.fns[i]) {
                        changed |= paths.0[i].insert(r);
                    }
                }
            }
            if !changed {
                return paths;
            }
        }
    }

    fn mapped<'a>(
        &'a self,
        p: &'a Program,
        id: FnId,
        args: &'a [Arg],
    ) -> impl Iterator<Item = (Route, Route)> + 'a {
        self.0[id.index()]
            .iter()
            .filter_map(move |&inner| Some((inner, inner.through(&p.fns[id.index()], args)?)))
    }

    pub fn forward(&self, p: &Program, id: FnId, args: &[Arg], outer: Route) -> Option<Route> {
        self.mapped(p, id, args)
            .find_map(|(inner, r)| (r == outer).then_some(inner))
    }

    /// Carry the loan through a mutable helper between the copy and checksum.
    /// Shared helpers may have specialized readers, so those require a known
    /// checksum route or materialize the write at the call site.
    pub fn through_mutable(f: &Func, args: &[Arg], outer: Route) -> Option<Route> {
        if outer.src.is_some() || args.iter().filter(|a| borrows(a, outer.dst)).count() != 1 {
            return None;
        }
        let (param, _) = f.params.iter().filter(|p| p.mode != ParamMode::Ghost).zip(args)
            .find(|(p, arg)| p.mode == ParamMode::RefMut
                && matches!(arg, Arg::Mut(place) if place.local == outer.dst && place.proj.is_empty()))?;
        Some(Route {
            dst: param.local,
            src: None,
        })
    }

    /// Collect successive calls on a single mutable output, starting at a
    /// recognized producer and ending at a recognized checksum consumer.
    pub fn group(
        &self,
        p: &Program,
        f: &Func,
        reuse: &Reuse,
        statements: &[Stmt],
    ) -> Option<Vec<Route>> {
        fn call(stmt: &Stmt) -> Option<(FnId, &[Arg])> {
            match &stmt.kind {
                StmtKind::Call {
                    callee: Callee::Fn(id),
                    args,
                    ..
                } => Some((*id, args)),
                _ => None,
            }
        }
        let (first, rest) = statements.split_first()?;
        let (id, args) = call(first)?;
        for (produce, outer) in self.mapped(p, id, args) {
            if outer.src.is_none() || !outer.supported(f) {
                continue;
            }
            let loan = Route {
                dst: outer.dst,
                src: None,
            };
            let mut group = vec![produce];
            for stmt in rest {
                let Some((callee, args)) = call(stmt) else {
                    break;
                };
                if let Some(consume) = self.forward(p, callee, args, loan) {
                    group.push(consume);
                    return Some(group);
                }
                let callee_fn = &p.fns[callee.index()];
                if !callee_fn.effects.is_empty()
                    || callee_fn.intrinsic.is_some()
                    || !reuse.slots(callee.index()).is_empty()
                {
                    break;
                }
                let Some(relay) = Self::through_mutable(callee_fn, args, loan) else {
                    break;
                };
                group.push(relay);
            }
        }
        None
    }
}
