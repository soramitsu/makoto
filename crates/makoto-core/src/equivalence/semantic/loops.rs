//! Induction over the pre-head state of two checked loops. A trial executes
//! a complete guard and body with arbitrary loop-carried values. Nested
//! loops return their own terminal paths to the caller. Only an accepted
//! outer summary may discharge unreachable choices in the entry proof.
use super::{Bit, Checker, Flow, Frame, Path, Relation, Value, ZERO};
use crate::{Arg, BinOp, Block, LocalId, Operand, Program, Rvalue, StmtKind, Ty};
use std::collections::BTreeSet;

struct Loop<'a> {
    stmt: &'a StmtKind,
    head: &'a Block,
    cond: &'a Operand,
    body: &'a Block,
    writes: BTreeSet<LocalId>,
}

impl<'a> Loop<'a> {
    fn read(cx: &mut Checker, frame: &Frame<'_>, stmt: &'a StmtKind) -> Option<Self> {
        let StmtKind::While {
            head, cond, body, ..
        } = stmt
        else {
            return None;
        };
        let mut writes = BTreeSet::new();
        // A root introduced within the loop (e.g. an inner counter) is
        // reinitialized there. It becomes carried at the inner cut only.
        let mut changed = |id: LocalId| {
            if frame.get(id).is_some() {
                writes.insert(id);
            }
        };
        let mut todo = vec![head, body];
        while let Some(block) = todo.pop() {
            cx.charge(block.len())?;
            for instruction in block {
                match &instruction.kind {
                    StmtKind::Let { dst, .. } | StmtKind::BoundsCheck { dst, .. } => changed(*dst),
                    StmtKind::Assign { place, .. } => changed(place.local),
                    StmtKind::Call { dst, args, .. } => {
                        cx.charge(args.len())?;
                        if let Some(dst) = dst {
                            changed(*dst);
                        }
                        // Any projection loan may change its whole root's
                        // observable value, including through a contract.
                        for arg in args {
                            if let Arg::Mut(place) = arg {
                                changed(place.local);
                            }
                        }
                    }
                    StmtKind::If {
                        then_block,
                        else_block,
                        ..
                    } => todo.extend([then_block, else_block]),
                    StmtKind::Switch { arms, .. } => {
                        cx.charge(arms.len())?;
                        for arm in arms {
                            // Pattern bindings are fresh by Core validation.
                            todo.push(&arm.body);
                        }
                    }
                    StmtKind::While { head, body, .. } => todo.extend([head, body]),
                    StmtKind::Ghost(_)
                    | StmtKind::Break { .. }
                    | StmtKind::Continue { .. }
                    | StmtKind::Return { .. }
                    | StmtKind::Unreachable => (),
                    _ => return None,
                }
            }
        }
        Some(Self {
            stmt,
            head,
            cond,
            body,
            writes,
        })
    }
}

type Pair<'a> = [Frame<'a>; 2];
type OrderTest = ((usize, Operand), BinOp, (usize, Operand));

fn copy_pair<'a>(cx: &mut Checker, pair: &Pair<'a>) -> Option<Pair<'a>> {
    cx.charge(pair.iter().map(Frame::size).sum())?;
    Some(pair.clone())
}

fn compare(cx: &mut Checker, a: &Value, op: BinOp, b: &Value) -> Option<Bit> {
    let (x, y) = (a.word(&mut cx.bdd)?, b.word(&mut cx.bdd)?);
    let (answer, _) = x.binary(&mut cx.bdd, op, y)?;
    Value::Bits(answer).boolean(cx)
}

fn holds(cx: &mut Checker, live: Bit, test: Bit) -> Option<bool> {
    Some(cx.bdd.and(live, test)? == live)
}

enum Fact {
    // Share a symbolic value for equality, including arrays and records.
    // Recheck that equality on every backedge before accepting the trial.
    Equal(LocalId, LocalId),
    Order(OrderTest),
}

impl Fact {
    fn test(&self, cx: &mut Checker, frames: &Pair<'_>, live: Bit) -> Option<Bit> {
        match self {
            Self::Equal(x, y) => cx.equal_guard(live, frames[0].get(*x)?, frames[1].get(*y)?),
            Self::Order(((i, x), op, (j, y))) => {
                compare(cx, &frames[*i].read(x)?, *op, &frames[*j].read(y)?)
            }
        }
    }

    fn infer(
        cx: &mut Checker,
        pair: &Pair<'_>,
        live: Bit,
        left: (usize, Operand),
        right: (usize, Operand),
        facts: &mut Vec<Self>,
    ) -> Option<()> {
        // A guard can also depend on temporaries computed by its head.
        // Only operands already defined before that head can be invariants.
        let (Some(x), Some(y)) = (pair[left.0].read(&left.1), pair[right.0].read(&right.1)) else {
            return Some(());
        };
        let (Some(mut x), Some(mut y)) = (x.word(&mut cx.bdd), y.word(&mut cx.bdd)) else {
            return Some(());
        };
        x.bits.fill(ZERO);
        y.bits.fill(ZERO);
        if x == y {
            for op in [BinOp::Le, BinOp::Ge] {
                let fact = Self::Order((left.clone(), op, right.clone()));
                let test = fact.test(cx, pair, live)?;
                if holds(cx, live, test)? {
                    facts.push(fact);
                }
            }
        }
        Some(())
    }
}

fn generalize<'a>(
    cx: &mut Checker,
    p: &Program,
    loops: &[Loop<'a>; 2],
    initial: &Pair<'a>,
    live: Bit,
) -> Option<(Pair<'a>, Vec<Fact>)> {
    let mut pair = copy_pair(cx, initial)?;
    for (frame, lp) in pair.iter_mut().zip(loops) {
        for &id in &lp.writes {
            let ty = &frame.locals.get(id.index())?.ty;
            frame.set(id, cx.fresh(p, ty, 0)?)?;
        }
    }
    let mut facts = Vec::new();
    // Slot order only proposes correspondences. No such correspondence
    // survives without a base case and a step proof.
    for (&a, &b) in loops[0].writes.iter().zip(&loops[1].writes) {
        if initial[0].locals.get(a.index())?.ty != initial[1].locals.get(b.index())?.ty {
            continue;
        }
        let same = Fact::Equal(a, b);
        if same.test(cx, initial, live)? == live {
            facts.push(same);
        }
        Fact::infer(
            cx,
            initial,
            live,
            (0, Operand::Copy(a)),
            (1, Operand::Copy(b)),
            &mut facts,
        )?;
    }
    for (side, lp) in loops.iter().enumerate() {
        for stmt in lp.head {
            if let StmtKind::Let {
                rv:
                    Rvalue::Binary {
                        op: BinOp::Lt | BinOp::Gt | BinOp::Le | BinOp::Ge | BinOp::Ne | BinOp::Eq,
                        lhs,
                        rhs,
                    },
                ..
            } = &stmt.kind
            {
                Fact::infer(
                    cx,
                    initial,
                    live,
                    (side, lhs.clone()),
                    (side, rhs.clone()),
                    &mut facts,
                )?;
            }
        }
    }
    Some((pair, facts))
}

// Each pending loop retains its own branch worklists. A fragment runs to
// completion (including all nested loops) before consuming its guard or
// inspecting its backedges. This keeps nesting on the heap, and preserves
// the depth-first order of fresh replies and evidence statistics.
struct Induction<'p, 'a> {
    p: &'p Program,
    loops: [Loop<'a>; 2],
    initial: Path<'a>,
    todo: Vec<Path<'a>>,
    done: Vec<Path<'a>>,
    exits: Vec<Path<'a>>,
}

struct Trial<'a> {
    enter: Bit,
    cutoff: u32,
    arbitrary: Pair<'a>,
    facts: Vec<Fact>,
    saved: super::Stats,
    before: Pair<'a>,
}

enum Phase<'a> {
    InitialHead,
    TrialHead(Box<Trial<'a>>),
    TrialBody(Box<Trial<'a>>),
    FinalHead {
        enter: Bit,
        cutoff: u32,
        positive: Vec<Path<'a>>,
    },
    CountedHead(usize),
    CountedBody(usize),
}

struct Heads<'a> {
    take: Vec<Path<'a>>,
    exit: Vec<Path<'a>>,
}

impl<'p, 'a> Induction<'p, 'a> {
    fn start(
        cx: &mut Checker,
        p: &'p Program,
        mut initial: Path<'a>,
        [a, b]: [&'a StmtKind; 2],
        exact: bool,
        depth: usize,
    ) -> Option<(Self, Phase<'a>)> {
        let loops = [
            Loop::read(cx, &initial.frames[0], a)?,
            Loop::read(cx, &initial.frames[1], b)?,
        ];
        cx.stats.loop_depth = cx.stats.loop_depth.max(depth);
        for frame in &mut initial.frames {
            frame.consume()?;
        }
        let start = Path {
            frames: copy_pair(cx, &initial.frames)?,
            live: initial.live,
            costs: initial.costs,
            flow: Flow::Next,
        };
        let mut proof = Self {
            p,
            loops,
            initial,
            todo: vec![],
            done: vec![],
            exits: vec![],
        };
        let phase = if exact {
            cx.stats.counted_loops += 1;
            cx.charge(1)?;
            Phase::CountedHead(1)
        } else {
            cx.stats.loops += 1;
            Phase::InitialHead
        };
        proof.fragment(vec![start], &phase);
        Some((proof, phase))
    }

    fn fragment(&mut self, paths: Vec<Path<'a>>, phase: &Phase<'a>) {
        let blocks = self.loops.each_ref().map(|lp| match phase {
            Phase::TrialBody(_) | Phase::CountedBody(_) => lp.body,
            _ => lp.head,
        });
        self.todo = paths;
        for path in &mut self.todo {
            for (frame, block) in path.frames.iter_mut().zip(blocks) {
                frame.stack.clear();
                frame.stack.push(block);
            }
        }
    }

    // A false guard may itself have changed mutable arguments. Retain
    // those writes, including on a zero-trip execution. Each evaluation
    // introduces its own fresh replies, independent of earlier calls.
    fn heads(
        &mut self,
        cx: &mut Checker,
        relation: &mut Option<Relation<'_>>,
    ) -> Option<Heads<'a>> {
        let mut take = vec![];
        let mut exit = vec![];
        for mut path in self.done.drain(..) {
            for (cost, lp) in path.costs.iter_mut().zip(&self.loops) {
                cost.charge(self.p, lp.stmt, relation)?;
            }
            if !matches!(path.flow, Flow::Next) {
                exit.push(path);
                continue;
            }
            let a = path.frames[0].read(self.loops[0].cond)?.boolean(cx)?;
            let b = path.frames[1].read(self.loops[1].cond)?.boolean(cx)?;
            let diff = cx.bdd.xor(a, b)?;
            if cx.bdd.and(path.live, diff)? != ZERO {
                return None;
            }
            let yes = cx.bdd.and(path.live, a)?;
            let no = cx.bdd.xor(path.live, yes)?;
            if no != ZERO {
                if yes == ZERO {
                    exit.push(path);
                    continue;
                }
                exit.push(Path {
                    frames: copy_pair(cx, &path.frames)?,
                    live: no,
                    costs: path.costs,
                    flow: Flow::Next,
                });
            }
            path.live = yes;
            take.push(path);
        }
        Some(Heads { take, exit })
    }

    // A single finite-width ranking variable must progress in one
    // direction along every continuing branch, including nested exits.
    fn progresses(&self, cx: &mut Checker, before: &Pair<'_>, steps: &[Path<'_>]) -> Option<()> {
        if steps.is_empty() {
            return Some(());
        }
        for (side, lp) in self.loops.iter().enumerate() {
            for &id in &lp.writes {
                if !matches!(
                    before[side].locals.get(id.index())?.ty,
                    Ty::Int(_) | Ty::Bool
                ) {
                    continue;
                }
                'direction: for op in [BinOp::Lt, BinOp::Gt] {
                    for path in steps {
                        cx.charge(1)?;
                        let test =
                            compare(cx, before[side].get(id)?, op, path.frames[side].get(id)?)?;
                        if !holds(cx, path.live, test)? {
                            continue 'direction;
                        }
                    }
                    return Some(());
                }
            }
        }
        None
    }

    fn restore(&self, cx: &mut Checker, initial: &Pair<'a>, path: &mut Path<'a>) -> Option<()> {
        let mut frames = copy_pair(cx, initial)?;
        for (side, lp) in self.loops.iter().enumerate() {
            for &id in &lp.writes {
                frames[side].set(id, path.frames[side].get(id)?.clone())?;
            }
        }
        path.frames = frames;
        Some(())
    }

    fn round(&mut self) -> (Vec<Path<'a>>, Vec<Path<'a>>) {
        let mut steps = vec![];
        let mut exits = vec![];
        for mut path in self.done.drain(..) {
            match path.flow {
                Flow::Next | Flow::Continue(0) => {
                    path.flow = Flow::Next;
                    steps.push(path);
                }
                _ => exits.push(path),
            }
        }
        (steps, exits)
    }

    fn trial(
        &mut self,
        cx: &mut Checker,
        enter: Bit,
        cutoff: u32,
        arbitrary: Pair<'a>,
        facts: Vec<Fact>,
    ) -> Option<Phase<'a>> {
        cx.charge(facts.len() + 1)?;
        let saved = cx.stats.clone();
        let mut before = copy_pair(cx, &arbitrary)?;
        for f in &facts {
            if let Fact::Equal(a, b) = f {
                before[1].set(*b, before[0].get(*a)?.clone())?;
            }
        }
        let mut domain = enter;
        for f in &facts {
            if let Fact::Order(_) = f {
                let test = f.test(cx, &before, domain)?;
                domain = cx.bdd.and(domain, test)?;
            }
        }
        let start = Path {
            frames: copy_pair(cx, &before)?,
            live: domain,
            costs: self.initial.costs,
            flow: Flow::Next,
        };
        let phase = Phase::TrialHead(Box::new(Trial {
            enter,
            cutoff,
            arbitrary,
            facts,
            saved,
            before,
        }));
        self.fragment(vec![start], &phase);
        Some(phase)
    }

    fn backedges(
        &mut self,
        cx: &mut Checker,
        relation: &Option<Relation<'_>>,
        trial: Trial<'a>,
    ) -> Option<Phase<'a>> {
        let Trial {
            enter,
            cutoff,
            arbitrary,
            facts,
            saved,
            before,
        } = trial;
        let (mut steps, positive) = self.round();
        let n = facts.len();
        let mut kept = Vec::new();
        'fact: for fact in facts {
            for path in &steps {
                cx.charge(1)?;
                let test = fact.test(cx, &path.frames, path.live)?;
                if !holds(cx, path.live, test)? {
                    continue 'fact;
                }
            }
            kept.push(fact);
        }
        if n != kept.len() {
            // Discard speculative observations. Never roll back the
            // work budget or recycle a fresh symbolic coordinate.
            cx.stats = saved;
            return self.trial(cx, enter, cutoff, arbitrary, kept);
        }
        self.progresses(cx, &before, &steps)?;
        // Only the final round contributes to the exit cost. Every
        // omitted guard-plus-body round must save or tie pointwise.
        for path in &mut steps {
            if let Some(r) = relation {
                for &metric in &r.plan.metrics {
                    let delta = |i: usize| {
                        path.costs[i]
                            .get(metric)
                            .checked_sub(self.initial.costs[i].get(metric))
                    };
                    if delta(1)? > delta(0)? {
                        return None;
                    }
                }
            }
            self.restore(cx, &self.initial.frames, path)?;
        }
        // A normal positive execution ends at a false (or returning)
        // head just after some successful round.
        let phase = Phase::FinalHead {
            enter,
            cutoff,
            positive,
        };
        self.fragment(steps, &phase);
        Some(phase)
    }

    // A completed fragment either starts the next one or finishes the
    // proof. Exhausting a budget or failing any check aborts the entire
    // comparison, including when the fragment belongs to a child loop.
    fn resume(
        &mut self,
        cx: &mut Checker,
        relation: &mut Option<Relation<'_>>,
        phase: Phase<'a>,
    ) -> Option<Option<Phase<'a>>> {
        let next = match phase {
            Phase::InitialHead => {
                let Heads { take, exit } = self.heads(cx, relation)?;
                self.exits = exit;
                let enter = union(cx, &take)?;
                if enter == ZERO {
                    return Some(None);
                }
                let cutoff = cx.inputs;
                let (arbitrary, facts) =
                    generalize(cx, self.p, &self.loops, &self.initial.frames, enter)?;
                self.trial(cx, enter, cutoff, arbitrary, facts)?
            }
            Phase::TrialHead(trial) => {
                let take = self.heads(cx, relation)?.take;
                if take.is_empty() {
                    return None;
                }
                let next = Phase::TrialBody(trial);
                self.fragment(take, &next);
                next
            }
            Phase::TrialBody(trial) => self.backedges(cx, relation, *trial)?,
            Phase::FinalHead {
                enter,
                cutoff,
                mut positive,
            } => {
                positive.extend(self.heads(cx, relation)?.exit);
                let end = union(cx, &positive)?;
                // No incoming choice, even a particular previous helper reply,
                // may vanish as a result of summarizing possible last iterations.
                if cx.bdd.project(end, cutoff, false)? != enter {
                    return None;
                }
                self.exits.extend(positive);
                return Some(None);
            }
            Phase::CountedHead(round) => {
                let Heads { take, exit } = self.heads(cx, relation)?;
                self.exits.extend(exit);
                let next = Phase::CountedBody(round);
                self.fragment(take, &next);
                next
            }
            Phase::CountedBody(round) => {
                let (mut steps, exit) = self.round();
                self.exits.extend(exit);
                if steps.is_empty() {
                    if union(cx, &self.exits)? != self.initial.live {
                        return None;
                    }
                    return Some(None);
                }
                // Absolute costs and deadlines need complete coverage. The
                // guard-round limit is per invocation, independent of depth.
                if round >= 4096 {
                    return None;
                }
                for path in &mut steps {
                    self.restore(cx, &self.initial.frames, path)?;
                }
                cx.charge(1)?;
                let next = Phase::CountedHead(round + 1);
                self.fragment(steps, &next);
                next
            }
        };
        Some(Some(next))
    }

    fn finish(
        mut self,
        cx: &mut Checker,
        relation: &mut Option<Relation<'_>>,
        outer_inductive: bool,
    ) -> Option<Vec<Path<'a>>> {
        let mut exit = std::mem::take(&mut self.exits);
        if exit.is_empty() {
            return None;
        }
        for result in &mut exit {
            self.restore(cx, &self.initial.frames, result)?;
            result.flow = match result.flow {
                Flow::Break(0) => Flow::Next,
                Flow::Break(d) => Flow::Break(d - 1),
                Flow::Continue(d) => Flow::Continue(d.checked_sub(1)?),
                _ => continue,
            };
        }
        // Nested exits are local overapproximations, including those from a
        // discarded trial. Never give them independent strict-witness credit.
        if outer_inductive {
            if let Some(order) = relation {
                let end = union(cx, &exit)?;
                let impossible = cx.bdd.xor(self.initial.live, end)?;
                order.exclude_summary(cx, impossible)?;
            }
        }
        Some(exit)
    }
}

fn union(cx: &mut Checker, paths: &[Path<'_>]) -> Option<Bit> {
    paths
        .iter()
        .try_fold(ZERO, |live, path| cx.bdd.or(live, path.live))
}

pub(super) fn summarize<'a>(
    cx: &mut Checker,
    p: &Program,
    path: Path<'a>,
    pair: [&'a StmtKind; 2],
    relation: &mut Option<Relation<'_>>,
) -> Option<Vec<Path<'a>>> {
    let exact = relation
        .as_ref()
        .is_some_and(|r| r.plan.deadline.is_some() || r.plan.resources.is_some());
    let mut stack = vec![Induction::start(cx, p, path, pair, exact, 1)?];
    loop {
        let depth = stack.len();
        let (work, _) = stack.last_mut()?;
        if let Some(mut current) = work.todo.pop() {
            if let Some(nested) = current.drive(cx, p, relation, &mut work.todo)? {
                stack.push(Induction::start(cx, p, current, nested, exact, depth + 1)?);
            } else {
                work.done.push(current);
            }
            continue;
        }
        let (mut work, phase) = stack.pop()?;
        if let Some(next) = work.resume(cx, relation, phase)? {
            stack.push((work, next));
            continue;
        }
        let exits = work.finish(cx, relation, depth == 1 && !exact)?;
        let Some((parent, _)) = stack.last_mut() else {
            return Some(exits);
        };
        parent.todo.extend(exits);
    }
}
