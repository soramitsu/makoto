//! Infer release hints for small unsigned counting loops. A literal range is
//! local to its function. Parameterized ranges require a closed set of calls.
use crate::literal_inputs::LiteralInputs;
use crate::walk::walk;
use makoto_core::*;

const MAX_CALLS: usize = 4;
const MAX_TRIP: usize = 64;
const MAX_TOTAL_TRIPS: usize = 128;
const MAX_BODY_COST: usize = 192;
const MAX_LITERAL_BODY_COST: usize = 32;
const MAX_EXPANDED_COST: usize = 16_384;

enum Bound {
    Literal(u64),
    Parameter(usize),
}

impl Bound {
    fn from_operand(f: &Func, op: &Operand) -> Option<Self> {
        match op {
            Operand::Const(c) => Some(Self::Literal(c.as_int()?.0.try_into().ok()?)),
            Operand::Copy(id) => f
                .params
                .iter()
                .filter(|p| p.mode != ParamMode::Ghost)
                .position(|p| p.local == *id && p.mode == ParamMode::Value)
                .map(Self::Parameter),
            _ => None,
        }
    }

    fn at_call(&self, args: &[Arg], caller: &LiteralInputs<'_>) -> Option<u64> {
        match self {
            Self::Literal(n) => Some(*n),
            Self::Parameter(i) => {
                let Arg::Value(op) = args.get(*i)? else {
                    return None;
                };
                caller.literal(op)
            }
        }
    }
}

struct Candidate {
    site: Site,
    start: Bound,
    end: Bound,
    body_cost: usize,
    calls: usize,
    total_trips: usize,
}

impl Candidate {
    fn parameterized(&self) -> bool {
        !matches!(
            (&self.start, &self.end),
            (Bound::Literal(_), Bound::Literal(_))
        )
    }

    fn observe(&mut self, args: &[Arg], caller: &LiteralInputs<'_>) -> Option<()> {
        let trips = self
            .end
            .at_call(args, caller)?
            .checked_sub(self.start.at_call(args, caller)?)?;
        if trips > MAX_TRIP as u64 {
            return None;
        }
        self.calls += 1;
        self.total_trips += trips as usize;
        (self.calls <= MAX_CALLS
            && self.total_trips <= MAX_TOTAL_TRIPS
            && self.total_trips * self.body_cost <= MAX_EXPANDED_COST)
            .then_some(())
    }
}

/// Count even ordinary callees as if they were fully inlined. A loop, recursive
/// call or opaque operation anywhere in this expansion disqualifies the helper.
pub(super) fn charge(p: &Program, block: &[Stmt], budget: &mut usize) -> Option<()> {
    walk(block, &mut |s, _| {
        let cost = match &s.kind {
            StmtKind::Ghost(_) => return Some(()),
            StmtKind::While { .. } => return None,
            StmtKind::Let {
                rv: Rvalue::Array(xs) | Rvalue::Struct { fields: xs, .. },
                ..
            } => 1 + xs.len(),
            StmtKind::Let {
                rv: Rvalue::Repeat { len, .. },
                ..
            } => (*len as usize).saturating_add(1),
            StmtKind::Switch { arms, .. } => 1 + arms.len(),
            _ => 1,
        };
        *budget = budget.checked_sub(cost)?;
        if let StmtKind::Call {
            callee: Callee::Fn(id),
            ..
        } = &s.kind
        {
            let callee = p.func(*id);
            if !callee.effects.is_empty() || !callee.decreases.is_empty() {
                return None;
            }
            charge(p, callee.body.as_ref()?, budget)?;
        }
        Some(())
    })
}

fn recognize(p: &Program, f: &Func) -> Option<Candidate> {
    if !f.effects.is_empty() || !f.decreases.is_empty() {
        return None;
    }
    let body = f.body.as_ref()?;
    let at = body
        .iter()
        .position(|s| matches!(s.kind, StmtKind::While { .. }))?;
    let (before, rest) = body.split_at(at);
    let (stmt, after) = rest.split_first()?;
    if before.len() + after.len() > 16
        || !before
            .iter()
            .all(|s| matches!(s.kind, StmtKind::Let { .. } | StmtKind::Ghost(_)))
        || !after.iter().all(|s| {
            matches!(
                s.kind,
                StmtKind::Let { .. } | StmtKind::Return { .. } | StmtKind::Ghost(_)
            )
        })
    {
        return None;
    }
    let mut setup_budget = 128;
    charge(p, before, &mut setup_budget)?;
    charge(p, after, &mut setup_budget)?;
    let StmtKind::While {
        head, cond, body, ..
    } = &stmt.kind
    else {
        return None;
    };
    let [test] = head.as_slice() else { return None };
    let StmtKind::Let {
        dst,
        rv:
            Rvalue::Binary {
                op: BinOp::Lt,
                lhs: Operand::Copy(i),
                rhs: limit,
            },
    } = &test.kind
    else {
        return None;
    };
    let Ty::Int(ty) = f.locals[i.index()].ty else {
        return None;
    };
    if ty.signed() || *cond != Operand::Copy(*dst) {
        return None;
    }
    let (init_site, init) = before.iter().find_map(|s| match &s.kind {
        StmtKind::Let {
            dst,
            rv: Rvalue::Use(op),
        } if dst == i => Some((s.site, op)),
        _ => None,
    })?;
    let start = Bound::from_operand(f, init)?;
    let end = Bound::from_operand(f, limit)?;

    let one = Operand::Const(ConstVal::int(1, ty));
    let work = crate::parallel_loops::before_increment(body, *i, &one)?;
    // Value parameters and the private cursor must keep their bindings until
    // the trailing increment, including through either arm of a branch.
    let protected =
        |id: LocalId| id == *i || *init == Operand::Copy(id) || *limit == Operand::Copy(id);
    // Setup contains only lets and ghost steps. Only the loop initializer may
    // define a protected local. Assignments, calls and loans before the loop
    // have already been excluded.
    if before.iter().any(|s| {
        s.site != init_site && matches!(s.kind, StmtKind::Let { dst, .. } if protected(dst))
    }) {
        return None;
    }
    walk(work, &mut |s, _| {
        let safe = match &s.kind {
            StmtKind::Let { dst, .. } | StmtKind::BoundsCheck { dst, .. } => !protected(*dst),
            StmtKind::Assign { place, .. } => !protected(place.local),
            StmtKind::Call { dst, args, .. } => !dst.is_some_and(protected)
                && !args.iter().any(
                    |a| matches!(a, Arg::Mut(place) | Arg::Shared(place) if protected(place.local)),
                ),
            StmtKind::If { .. } | StmtKind::Ghost(_) => true,
            _ => false,
        };
        safe.then_some(())
    })?;
    let max_cost = match (&start, &end) {
        (Bound::Literal(start), Bound::Literal(end)) => {
            if !(1..=MAX_TRIP as u64).contains(&end.checked_sub(*start)?) {
                return None;
            }
            MAX_LITERAL_BODY_COST
        }
        _ if f.public || f.test => return None,
        _ => MAX_BODY_COST,
    };
    let mut budget = max_cost;
    charge(p, body, &mut budget)?;
    Some(Candidate {
        site: stmt.site,
        start,
        end,
        body_cost: max_cost - budget,
        calls: 0,
        total_trips: 0,
    })
}

#[derive(Clone, Copy)]
pub(crate) struct Hint {
    pub site: Site,
    pub inline: bool,
}

pub(crate) fn infer(p: &Program) -> Vec<Option<Hint>> {
    let mut candidates: Vec<_> = p.fns.iter().map(|f| recognize(p, f)).collect();
    if candidates.iter().flatten().any(Candidate::parameterized) {
        for func in &p.fns {
            let Some(body) = &func.body else { continue };
            let caller = LiteralInputs::new(func, body);
            walk(body, &mut |s, _| {
                if let StmtKind::Call {
                    callee: Callee::Fn(id),
                    args,
                    ..
                } = &s.kind
                {
                    let slot = &mut candidates[id.index()];
                    if slot
                        .as_mut()
                        .is_some_and(|c| c.parameterized() && c.observe(args, &caller).is_none())
                    {
                        *slot = None;
                    }
                }
                Some(())
            });
        }
    }
    candidates
        .into_iter()
        .map(|c| {
            let c = c?;
            let inline = c.parameterized();
            (!inline || (c.calls > 0 && c.total_trips > 0)).then_some(Hint {
                site: c.site,
                inline,
            })
        })
        .collect()
}
