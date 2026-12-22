//! Paired symbolic execution for checked entries. Split on either program's
//! tests, synchronizing at calls, loops and exits. Every split partitions
//! the current guard. Neither side may discard a live fault or fall through.
//! Helpers are opaque: compare their complete inputs before introducing
//! fresh, shared answers. No fact about a helper implementation is needed.
mod contracts;
mod frame;
mod laws;
mod loops;
mod witness;
pub(crate) use laws::check_laws;
mod observation;
mod predicate;
mod relation;
mod value;

use super::{
    bdd::{Bdd, Bit, ONE, ZERO},
    scalar,
    word::Word,
};
use crate::{
    pure_call_closure, Arg, Block, Callee, FnId, LocalId, ParamMode, Pattern, Program, StmtKind,
    SwitchArm,
};
use frame::Frame;
pub(crate) use relation::prove_relation;
use relation::{Costs, Relation};
use std::collections::BTreeSet;
use value::Value;

pub(super) const METHOD: &str = "core-state-semantic-v1";

// Every scope compares the complete return and all helper arguments.
// Only the set of final mutable values observed at entry return varies.
#[derive(Clone, Copy)]
pub(super) enum Scope<'a> {
    Full,
    ReturnValue,
    Observational(&'a [String]),
}

#[derive(Default, Clone)]
pub(super) struct Stats {
    pub input_coordinates: u32,
    pub paths: usize,
    pub calls: usize,
    pub loops: usize,
    pub counted_loops: usize,
    pub loop_depth: usize,
    pub contracts: std::collections::BTreeMap<String, String>,
    pub helpers: BTreeSet<String>,
    pub decision_nodes: usize,
}

impl Stats {
    pub(super) fn report_loops(&self, proof: &mut serde_json::Value) {
        if self.loops != 0 {
            proof["inductive_loops"] = self.loops.into();
        }
        if self.counted_loops != 0 {
            proof["fully_executed_loops"] = self.counted_loops.into();
        }
        if self.loop_depth > 1 {
            proof["max_loop_depth"] = self.loop_depth.into();
        }
    }
}

struct Checker {
    bdd: Bdd,
    inputs: u32,
    remaining: usize,
    stats: Stats,
}

impl Checker {
    fn new() -> Self {
        Self {
            bdd: Bdd::default(),
            inputs: 0,
            remaining: 262_144,
            stats: Stats::default(),
        }
    }

    // Bound work and storage independently of the BDD's own limits.
    fn charge(&mut self, count: usize) -> Option<()> {
        self.remaining = self.remaining.checked_sub(count)?;
        Some(())
    }
}

// Loop bodies run on isolated stacks. Propagate a nonlocal exit up to
// its destination without running intervening statements or guards.
#[derive(Clone)]
enum Flow {
    Next,
    Break(u32),
    Continue(u32),
    Return([Value; 2]),
}

#[derive(Clone)]
struct Path<'a> {
    frames: [Frame<'a>; 2],
    costs: [Costs; 2],
    live: Bit,
    flow: Flow,
}

// The Copy option switch has exactly two cases. Either order is legal,
// including a final wildcard. A binding is local to the Some arm.
fn option_arms(arms: &[SwitchArm]) -> Option<(&Block, &Block, Option<LocalId>)> {
    let [a, b] = arms else { return None };
    let (some, none) = match (&a.pattern, &b.pattern) {
        (Pattern::Some(_), Pattern::None | Pattern::Wildcard) => (a, b),
        (Pattern::None, Pattern::Some(_) | Pattern::Wildcard) => (b, a),
        _ => return None,
    };
    let bind = match some.pattern {
        Pattern::Some(id) => id,
        _ => None,
    };
    Some((&some.body, &none.body, bind))
}

impl<'a> Path<'a> {
    // Leave the boundary statement pending. When the other side forks,
    // both continuations must still see that same call or return.
    fn advance(
        &mut self,
        cx: &mut Checker,
        pending: &mut Vec<Self>,
        side: usize,
        p: &Program,
        relation: &mut Option<Relation<'_>>,
    ) -> Option<Option<&'a StmtKind>> {
        loop {
            cx.charge(1)?;
            let frame = &mut self.frames[side];
            // A fragment may finish normally. Failure inside a fragment
            // still aborts the whole proof.
            let Some(stmt) = frame.next() else {
                return Some(None);
            };
            if relation.as_ref().is_some_and(|r| r.plan.use_contracts)
                && contracts::apply(cx, p, frame, self.live, stmt)?
            {
                self.costs[side].charge(p, stmt, relation)?;
                continue;
            }
            if matches!(
                stmt,
                StmtKind::While { .. }
                    | StmtKind::Call { .. }
                    | StmtKind::Return { .. }
                    | StmtKind::Break { .. }
                    | StmtKind::Continue { .. }
            ) {
                return Some(Some(stmt));
            }
            self.costs[side].charge(p, stmt, relation)?;
            frame.consume()?;
            let (test, yes, no, binding) = match stmt {
                StmtKind::BoundsCheck { dst, place, index } => {
                    let Value::Parts(fields) = frame.load(place)? else {
                        return None;
                    };
                    let len = fields.len();
                    let value = frame.read(index)?;
                    if let Some(i) = value.index() {
                        if i >= len {
                            return None;
                        }
                        frame.set(*dst, value)?;
                    } else {
                        self.checked_index(cx, pending, side, *dst, len, &value)?;
                    }
                    continue;
                }
                StmtKind::If {
                    cond,
                    then_block,
                    else_block,
                } => (frame.read(cond)?.boolean(cx)?, then_block, else_block, None),
                StmtKind::Switch { scrutinee, arms } => {
                    let value = frame.read(scrutinee)?;
                    let Value::Maybe(tag, payload) = value else {
                        self.switch(cx, pending, side, &value, arms)?;
                        continue;
                    };
                    let (yes, no, bind) = option_arms(arms)?;
                    (tag, yes, no, bind.map(|id| (id, payload)))
                }
                _ => {
                    frame.step(cx, self.live, stmt)?;
                    continue;
                }
            };
            let take = cx.bdd.and(self.live, test)?;
            let skip = cx.bdd.xor(self.live, take)?;
            if take == ZERO {
                self.frames[side].stack.push(no);
                continue;
            }
            if skip != ZERO {
                cx.charge(self.frames.iter().map(Frame::size).sum())?;
                let mut other = self.clone();
                other.live = skip;
                other.frames[side].stack.push(no);
                pending.push(other);
            }
            self.live = take;
            if let Some((id, payload)) = binding {
                self.frames[side].set(id, (*payload?).clone())?;
            }
            self.frames[side].stack.push(yes);
        }
    }

    // A checked index is consumed by both reads and mutable loans.
    // Partition the guard once here so that a call can write back to
    // exactly the element that supplied its argument. Any live index
    // left over after all fields is a bounds fault.
    fn checked_index(
        &mut self,
        cx: &mut Checker,
        pending: &mut Vec<Self>,
        side: usize,
        dst: LocalId,
        len: usize,
        value: &Value,
    ) -> Option<()> {
        let index = value.word(&mut cx.bdd)?;
        for i in 0..len {
            cx.charge(1)?;
            let constant = Word::constant(&crate::ConstVal::Int {
                value: i.to_string(),
                ty: crate::IntTy::Usize,
            })?;
            let (equal, _) =
                index
                    .clone()
                    .binary(&mut cx.bdd, crate::BinOp::Eq, constant.clone())?;
            let hit = cx.bdd.and(self.live, *equal.bits.first()?)?;
            if hit == ZERO {
                continue;
            }
            if hit == self.live {
                return self.frames[side].set(dst, Value::Bits(constant));
            }
            cx.charge(self.frames.iter().map(Frame::size).sum())?;
            let mut other = self.clone();
            other.live = hit;
            other.frames[side].set(dst, Value::Bits(constant))?;
            pending.push(other);
            self.live = cx.bdd.xor(self.live, hit)?;
        }
        None
    }

    fn switch(
        &mut self,
        cx: &mut Checker,
        pending: &mut Vec<Self>,
        side: usize,
        value: &Value,
        arms: &'a [SwitchArm],
    ) -> Option<()> {
        for arm in arms {
            cx.charge(1)?;
            let test = predicate::matches(cx, &arm.pattern, value)?;
            let hit = cx.bdd.and(self.live, test)?;
            if hit == ZERO {
                continue;
            }
            if hit == self.live {
                return predicate::take(&mut self.frames[side], cx, arm, value);
            }
            cx.charge(self.frames.iter().map(Frame::size).sum())?;
            let mut branch = self.clone();
            branch.live = hit;
            predicate::take(&mut branch.frames[side], cx, arm, value)?;
            pending.push(branch);
            self.live = cx.bdd.xor(self.live, hit)?;
        }
        None
    }

    fn call(
        &mut self,
        cx: &mut Checker,
        p: &Program,
        callee: FnId,
        args: [&[Arg]; 2],
        dst: [Option<LocalId>; 2],
    ) -> Option<()> {
        let f = p.func(callee);
        if args.iter().any(|xs| xs.len() != f.params.len()) {
            return None;
        }
        for (i, param) in f.params.iter().enumerate() {
            let pair = [&args[0][i], &args[1][i]];
            // A loan of the very same immutable package constant is equal
            // without expanding its contents.
            if let (ParamMode::Ref, [Arg::Const(x), Arg::Const(y)]) = (param.mode, pair) {
                if x != y {
                    return None;
                }
                continue;
            }
            for arg in pair {
                if !matches!(
                    (param.mode, arg),
                    (ParamMode::RefMut, Arg::Mut(_))
                        | (ParamMode::Ref, Arg::Shared(_))
                        | (ParamMode::Value, Arg::Value(_))
                ) {
                    return None;
                }
            }
            cx.equal(
                self.live,
                &self.frames[0].argument(pair[0])?,
                &self.frames[1].argument(pair[1])?,
            )?;
        }

        // All pre-state observations precede every writeback. Validated
        // exclusive loans are disjoint, including disjoint sibling fields.
        for (i, param) in f.params.iter().enumerate() {
            if param.mode == ParamMode::RefMut {
                let post = cx.fresh(p, &f.locals[param.local.index()].ty, 0)?;
                for (frame, xs) in self.frames.iter_mut().zip(args) {
                    let Arg::Mut(place) = &xs[i] else { return None };
                    frame.store(cx, place, post.clone())?;
                }
            }
        }
        let result = cx.fresh(p, &f.ret, 0)?;
        for (frame, id) in self.frames.iter_mut().zip(dst) {
            if let Some(id) = id {
                frame.set(id, result.clone())?;
            }
            frame.consume()?;
        }
        cx.stats.calls += 1;
        cx.stats.helpers.insert(f.name.to_string());
        Some(())
    }

    // Yield at a matched loop boundary. The explicit proof stack owns the
    // suspended path until every exit of this loop has been checked.
    fn drive(
        &mut self,
        cx: &mut Checker,
        p: &Program,
        relation: &mut Option<Relation<'_>>,
        pending: &mut Vec<Self>,
    ) -> Option<Option<[&'a StmtKind; 2]>> {
        while matches!(self.flow, Flow::Next) {
            let a = self.advance(cx, pending, 0, p, relation)?;
            let b = self.advance(cx, pending, 1, p, relation)?;
            let (a, b) = match (a, b) {
                (None, None) => break,
                (Some(a), Some(b)) => (a, b),
                _ => return None,
            };
            if matches!((a, b), (StmtKind::While { .. }, StmtKind::While { .. })) {
                return Some(Some([a, b]));
            }
            // A pending call or return may be seen again when the other
            // side forks. Count it only once both sides reach the boundary.
            self.costs[0].charge(p, a, relation)?;
            self.costs[1].charge(p, b, relation)?;
            match (a, b) {
                (
                    StmtKind::Call {
                        callee: Callee::Fn(i),
                        dst: x,
                        args: us,
                        ..
                    },
                    StmtKind::Call {
                        callee: Callee::Fn(j),
                        dst: y,
                        args: vs,
                        ..
                    },
                ) if i == j => {
                    self.call(cx, p, *i, [us, vs], [*x, *y])?;
                }
                (StmtKind::Return { value: x }, StmtKind::Return { value: y }) => {
                    let [left, right] = &self.frames;
                    let values = match (x, y) {
                        (Some(u), Some(v)) => [left.read(u)?, right.read(v)?],
                        (None, None) => [Value::Unit, Value::Unit],
                        _ => return None,
                    };
                    self.flow = Flow::Return(values);
                }
                (StmtKind::Break { depth: x }, StmtKind::Break { depth: y }) if x == y => {
                    self.flow = Flow::Break(*x)
                }
                (StmtKind::Continue { depth: x }, StmtKind::Continue { depth: y }) if x == y => {
                    self.flow = Flow::Continue(*x)
                }
                _ => return None,
            }
        }
        Some(None)
    }
}

// Caller checks signature and source obligations. Eligibility checks cover
// the closure, but symbolic execution reads only the two entry bodies.
pub(super) fn prove(p: &Program, a: FnId, b: FnId, scope: Scope<'_>) -> Option<Stats> {
    Some(execute(p, a, b, scope, &mut None)?.stats)
}

fn execute(
    p: &Program,
    a: FnId,
    b: FnId,
    scope: Scope<'_>,
    relation: &mut Option<Relation<'_>>,
) -> Option<Checker> {
    if !pure_call_closure(p, a) || !pure_call_closure(p, b) {
        return None;
    }
    let mut cx = Checker::new();
    let entries = [p.func(a), p.func(b)];
    let mut left = Frame::new(&mut cx, entries[0])?;
    let mut right = Frame::new(&mut cx, entries[1])?;
    let observations = observation::resolve(&mut cx, p, entries, scope)?;
    for (x, y) in entries[0].params.iter().zip(&entries[1].params) {
        let value = cx.fresh(p, &entries[0].locals[x.local.index()].ty, 0)?;
        if let Some(order) = relation {
            order.inputs.push(value.clone());
        }
        left.set(x.local, value.clone())?;
        right.set(y.local, value)?;
    }
    cx.stats.input_coordinates = cx.inputs;
    let mut pending = vec![Path {
        frames: [left, right],
        costs: [Costs::default(); 2],
        live: ONE,
        flow: Flow::Next,
    }];
    while let Some(mut path) = pending.pop() {
        if let Some(pair) = path.drive(&mut cx, p, relation, &mut pending)? {
            pending.extend(loops::summarize(&mut cx, p, path, pair, relation)?);
            continue;
        }
        let Flow::Return(values) = path.flow else {
            return None;
        };
        let [left, right] = &path.frames;
        if let Some(order) = relation {
            order.compare(&mut cx, p, path.live, values, path.costs, [left, right])?;
        } else {
            if !matches!(&values, [Value::Unit, Value::Unit]) {
                cx.equal(path.live, &values[0], &values[1])?;
            }
            for observation in &observations {
                observation.check(&mut cx, path.live, left, right)?;
            }
        }
        cx.stats.paths += 1;
    }
    cx.stats.decision_nodes = cx.bdd.nodes();
    Some(cx)
}
