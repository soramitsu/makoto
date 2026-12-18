//! Definite initialization of the root versions used by the loop cut
//! (ch. 04 §§2.6 and 9.7). Projected drops leave the root version in
//! scope. The validator checks the holes within that version separately.

use makoto_core::*;
use std::collections::BTreeMap;

/// Per local, a path either preserves the incoming bit (absent), sets
/// it to true or sets it to false. These three maps are closed under
/// sequencing and pointwise intersection.
#[derive(Clone, Default)]
pub(super) struct Mask(BTreeMap<LocalId, bool>);

impl Mask {
    fn generate(&mut self, l: LocalId) {
        self.0.insert(l, true);
    }

    fn kill(&mut self, l: LocalId) {
        self.0.insert(l, false);
    }

    fn then(mut self, next: Self) -> Self {
        self.0.extend(next.0);
        self
    }

    fn meet(mut self, other: Self) -> Self {
        // false dominates, true survives only when both paths set it.
        self.0
            .retain(|l, bit| !*bit || other.0.get(l) == Some(&true));
        self.0.extend(other.0.into_iter().filter(|(_, bit)| !bit));
        self
    }

    pub(super) fn keeps(&self, l: LocalId) -> bool {
        self.0.get(&l) != Some(&false)
    }
}

#[derive(Clone, Copy, Ord, PartialOrd, Eq, PartialEq)]
enum Jump {
    Break(u32),
    Continue(u32),
}

impl Jump {
    fn outward(self) -> Self {
        match self {
            Self::Break(d) => Self::Break(d - 1),
            Self::Continue(d) => Self::Continue(d - 1),
        }
    }
}

type Jumps = BTreeMap<Jump, Mask>;

fn record(jumps: &mut Jumps, jump: Jump, mask: Mask) {
    let all = match jumps.remove(&jump) {
        Some(prior) => prior.meet(mask),
        None => mask,
    };
    jumps.insert(jump, all);
}

struct Round {
    pre: Mask,
    exit: Option<Mask>,
    outer: Jumps,
}

fn summarize(head: &[Stmt], body: &[Stmt]) -> Round {
    let mut jumps = Jumps::new();
    // A valid condition is Copy (Bool), so reading it cannot consume a local.
    if let Some(after_head) = block(head, Mask::default(), &mut jumps) {
        if let Some(end) = block(body, after_head.clone(), &mut jumps) {
            record(&mut jumps, Jump::Continue(0), end);
        }
        record(&mut jumps, Jump::Break(0), after_head);
    }
    // Entry meets every back edge, including all continues to this depth.
    // One round suffices. The result is either identity or kill per bit,
    // so repeating the same intersection cannot change it.
    let pre = Mask::default().meet(jumps.remove(&Jump::Continue(0)).unwrap_or_default());
    let exit = jumps.remove(&Jump::Break(0));
    Round {
        pre,
        exit,
        outer: jumps,
    }
}

pub(super) fn pre_head(head: &[Stmt], body: &[Stmt]) -> Mask {
    summarize(head, body).pre
}

fn mv(o: &Operand, init: &mut Mask) {
    if let Operand::Move(l) = o {
        init.kill(*l);
    }
}

fn block(b: &[Stmt], mut init: Mask, jumps: &mut Jumps) -> Option<Mask> {
    fn ghost(k: &GhostKind, init: &mut Mask) {
        match k {
            GhostKind::Let { dst, .. } => {
                init.generate(*dst);
            }
            GhostKind::If {
                then_steps,
                else_steps,
                ..
            } => {
                let mut a = init.clone();
                then_steps.iter().for_each(|g| ghost(&g.kind, &mut a));
                let mut b = init.clone();
                else_steps.iter().for_each(|g| ghost(&g.kind, &mut b));
                *init = a.meet(b);
            }
            GhostKind::Match { arms, .. } => {
                let mut acc: Option<Mask> = None;
                for arm in arms {
                    let mut a = init.clone();
                    arm.steps.iter().for_each(|g| ghost(&g.kind, &mut a));
                    acc = Some(match acc {
                        None => a,
                        Some(x) => x.meet(a),
                    });
                }
                if let Some(a) = acc {
                    *init = a;
                }
            }
            _ => {}
        }
    }
    for s in b {
        match &s.kind {
            StmtKind::Let { dst, rv } => {
                match rv {
                    Rvalue::Use(o) | Rvalue::Coerce(o) | Rvalue::Some(o) => mv(o, &mut init),
                    Rvalue::Unary { arg, .. } | Rvalue::Cast { arg, .. } => mv(arg, &mut init),
                    Rvalue::Binary { lhs, rhs, .. } => {
                        mv(lhs, &mut init);
                        mv(rhs, &mut init);
                    }
                    Rvalue::Struct { fields: xs, .. } | Rvalue::Array(xs) => {
                        xs.iter().for_each(|o| mv(o, &mut init))
                    }
                    Rvalue::Repeat { elem, .. } => mv(elem, &mut init),
                    Rvalue::Variant { fields: xs, .. } => xs.iter().for_each(|o| mv(o, &mut init)),
                    Rvalue::Unbox(o) | Rvalue::Unpack(o) => mv(o, &mut init),
                    Rvalue::Load(_) | Rvalue::Len(_) | Rvalue::None | Rvalue::Tag(_) => {}
                }
                init.generate(*dst);
            }
            StmtKind::BoundsCheck { dst, index, .. } => {
                mv(index, &mut init);
                init.generate(*dst);
            }
            StmtKind::Assign { place, src } => {
                mv(src, &mut init);
                if place.proj.is_empty() {
                    init.generate(place.local);
                }
            }
            StmtKind::Call { dst, args, .. } => {
                for a in args {
                    if let Arg::Value(o) = a {
                        mv(o, &mut init);
                    }
                }
                if let Some(d) = dst {
                    init.generate(*d);
                }
            }
            StmtKind::If {
                then_block,
                else_block,
                ..
            } => {
                let a = block(then_block, init.clone(), jumps);
                let b2 = block(else_block, init, jumps);
                init = match (a, b2) {
                    (Some(a), Some(b2)) => a.meet(b2),
                    (Some(a), None) | (None, Some(a)) => a,
                    (None, None) => return None,
                };
            }
            StmtKind::Switch { scrutinee, arms } => {
                mv(scrutinee, &mut init);
                let mut acc: Option<Mask> = None;
                for arm in arms {
                    let mut start = init.clone();
                    if let Pattern::Some(Some(l)) = arm.pattern {
                        start.generate(l);
                    }
                    if let Pattern::Bind { binds, .. } = &arm.pattern {
                        for l in binds.iter().flatten() {
                            start.generate(*l);
                        }
                    }
                    if let Some(a) = block(&arm.body, start, jumps) {
                        acc = Some(match acc {
                            None => a,
                            Some(x) => x.meet(a),
                        });
                    }
                }
                init = acc?;
            }
            StmtKind::While { head, body, .. } => {
                let nested = summarize(head, body);
                // An outer exit from inside this loop can follow any number
                // of rounds. Apply the nested pre-head before that edge.
                let pre = init.then(nested.pre);
                for (jump, effect) in nested.outer {
                    record(jumps, jump.outward(), pre.clone().then(effect));
                }
                init = pre.then(nested.exit?);
            }
            StmtKind::Return { .. } | StmtKind::Unreachable => return None,
            StmtKind::Ghost(k) => ghost(k, &mut init),
            StmtKind::Break { depth } => {
                record(jumps, Jump::Break(*depth), init);
                return None;
            }
            StmtKind::Continue { depth } => {
                record(jumps, Jump::Continue(*depth), init);
                return None;
            }
            StmtKind::VariantCheck { .. } => {}
            StmtKind::RangeCheck {
                lo,
                hi,
                lo_dst,
                hi_dst,
                ..
            } => {
                mv(lo, &mut init);
                mv(hi, &mut init);
                init.generate(*lo_dst);
                init.generate(*hi_dst);
            }
            StmtKind::Drop { place } => {
                if place.proj.is_empty() {
                    init.kill(place.local);
                }
            }
            StmtKind::Spawn { dst, args, .. } => {
                args.iter().for_each(|o| mv(o, &mut init));
                init.generate(*dst);
            }
            StmtKind::WithLock { dst, args, .. } => {
                for a in args {
                    if let Arg::Value(o) = a {
                        mv(o, &mut init);
                    }
                }
                if let Some(d) = dst {
                    init.generate(*d);
                }
            }
        }
    }
    Some(init)
}
