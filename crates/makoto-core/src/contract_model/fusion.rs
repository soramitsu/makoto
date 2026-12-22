//! Fuse adjacent reductions and private, same-index array pipelines.
//!
//! Each dimension runs its index from zero to the same length by ones.
//! Independent reductions write only private temporaries and a distinct
//! scalar accumulator. For a producer followed by a reduction, writing
//! buffer[i] precedes all its reads at i. Moving that reduction before
//! later writes is safe because the later iterations write other elements.
//! Grouping by index preserves order within each traversal, including
//! empty dimensions. No argument assumes a particular trip count.
//!
//! Arithmetic must be total. Reads use the current index into the length
//! source or fixed arrays. All lanes have the same first possible bounds
//! fault, so if it occurs the first lane still reaches it first. No
//! intervening lane can have an observable effect. No contract assumption
//! about the source length or success of a narrowing cast is needed.

use super::{control, model, reservations, ControlModel, Function, Ids, Slots};
use crate::{
    BinOp, Block, ConstVal, FnId, IntTy, LocalId, Operand, Place, Program, Proj, Rvalue, Stmt,
    StmtKind, Ty,
};
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet};

pub struct FusionModel {
    pub control: ControlModel,
    pub rewrites: Vec<FusionRewrite>,
    pub reservations: usize,
}

#[derive(Serialize)]
pub struct FusionRewrite {
    pub function: usize,
    /// Zero-based while ordinal within the containing block before fusion.
    pub first_loop: usize,
    /// Innermost loop depth, counting an outermost loop as one.
    #[serde(skip_serializing_if = "one")]
    pub depth: usize,
    /// Dimensions fused at once. Older single-loop certificates omit both defaults.
    #[serde(skip_serializing_if = "one")]
    pub levels: usize,
    pub loops: usize,
    pub accumulators: usize,
    /// Producer-to-consumer pairs linked by reads of the current element.
    #[serde(skip_serializing_if = "zero")]
    pub dependencies: usize,
    pub bounds_checks: usize,
    /// First possible fixed-array fault, absent for direct slice reads.
    pub array_limit: Option<u32>,
}

fn one(n: &usize) -> bool {
    *n == 1
}

fn zero(n: &usize) -> bool {
    *n == 0
}

/// Compare both complete residual control models. Use obligation-verified
/// programs. In particular, all vector pushes and extensions must have
/// proven space on their original paths. IR validation alone does not
/// discharge those preconditions. The success-only mode
/// also requires the caller to restrict observations to returned rows on
/// executions in which *both* original reservation schedules succeed.
pub fn fusion_model(p: &Program, root: FnId, successful_allocations: bool) -> Option<FusionModel> {
    let format = if successful_allocations {
        "makoto.successful-fusion-skeleton.v1"
    } else {
        "makoto.fusion-skeleton.v1"
    };
    let mut m = model(p, root, format)?;
    let reservations = if successful_allocations {
        reservations::normalize(&mut m)?
    } else {
        0
    };
    finish(m, reservations)
}

/// Strict counterpart that removes only reservations independently
/// established to succeed without allocating on every path reaching them.
pub fn fusion_model_with_failures(p: &Program, root: FnId) -> Option<FusionModel> {
    let mut m = model(p, root, "makoto.fusion-skeleton.v1")?;
    let reservations = reservations::elide_redundant(&mut m)?;
    finish(m, reservations)
}

fn finish(mut m: super::Model, reservations: usize) -> Option<FusionModel> {
    let mut ids = Ids::preserving(&m)?;
    let mut rewrites = vec![];
    let mut budget = 4_000_000usize;
    for (function, f) in m.fns.iter_mut().enumerate() {
        fuse(&mut ids, f, function, &mut rewrites, &mut budget)?;
    }
    Some(FusionModel {
        control: control::factor(m)?,
        rewrites,
        reservations,
    })
}

struct Axis {
    index: LocalId,
    source: LocalId,
    private: [LocalId; 3],
}

#[derive(Clone, Copy)]
enum Write {
    Scalar(LocalId),
    Element(LocalId),
}

struct Lane {
    axes: Vec<Axis>,
    write: Write,
    touches: BTreeMap<LocalId, usize>,
    loads: BTreeSet<LocalId>,
    checks: usize,
    limit: Option<u32>,
}

impl Lane {
    fn same_shape(&self, other: &Self) -> bool {
        self.limit == other.limit
            && self
                .axes
                .iter()
                .map(|a| a.source)
                .eq(other.axes.iter().map(|a| a.source))
    }
}

struct Group {
    start: usize,
    first_loop: usize,
    lanes: Vec<Lane>,
}

impl Group {
    fn accepts(&self, pos: usize, next: &Lane) -> bool {
        let Write::Scalar(b) = next.write else {
            return false;
        };
        self.start + 2 * self.lanes.len() == pos
            && self.lanes.iter().all(|lane| {
                let Write::Scalar(a) = lane.write else {
                    return false;
                };
                lane.same_shape(next)
                    && !lane.touches.contains_key(&b)
                    && !next.touches.contains_key(&a)
            })
    }

    fn feeds(&self, next: &Group, total: &[usize]) -> bool {
        let ([producer], [consumer]) = (self.lanes.as_slice(), next.lanes.as_slice()) else {
            return false;
        };
        let (Write::Element(buffer), Write::Scalar(sum)) = (producer.write, consumer.write) else {
            return false;
        };
        let (Some(&writes), Some(&reads)) =
            (producer.touches.get(&buffer), consumer.touches.get(&buffer))
        else {
            return false;
        };
        // Validated Core must initialize this non-parameter local. The
        // initializer is its only occurrence outside the pair. Inside it
        // we require exactly a bounds check and a write in the producer,
        // and current-index checks and loads in the consumer. Reading the
        // running accumulator in the producer would introduce a back edge.
        self.start + 2 == next.start
            && producer.same_shape(consumer)
            && !producer.touches.contains_key(&sum)
            && writes == 2
            && consumer.loads.contains(&buffer)
            && total[buffer.index()] == 1 + writes + reads
    }
}

fn fuse(
    ids: &mut Ids,
    f: &mut Function,
    function: usize,
    rewrites: &mut Vec<FusionRewrite>,
    budget: &mut usize,
) -> Option<()> {
    let n = f.locals.len();
    let mut trace = Slots(
        (0..u32::try_from(n).ok()?)
            .map(|i| Some(LocalId(i)))
            .collect(),
        Some(Default::default()),
    );
    ids.block(&mut trace, &mut f.body)?;
    let mut total = vec![0usize; n];
    for id in trace.1.as_mut()?.drain(..) {
        total[id.index()] += 1;
    }
    for param in &f.params {
        total[param.local.index()] += 1;
    }
    let mut body = std::mem::take(&mut f.body);
    Pass {
        ids,
        trace,
        total,
        f,
        function,
        rewrites,
        budget,
    }
    .block(&mut body, 0)?;
    f.body = body;
    Some(())
}

struct Pass<'a> {
    ids: &'a mut Ids,
    trace: Slots,
    total: Vec<usize>,
    f: &'a Function,
    function: usize,
    rewrites: &'a mut Vec<FusionRewrite>,
    budget: &'a mut usize,
}

impl Pass<'_> {
    fn block(&mut self, block: &mut Block, outer: usize) -> Option<()> {
        // Match on the original block. A matched lane has exactly one child
        // at each non-leaf level, so rewrites at different sites are disjoint.
        let mut groups = Vec::<Group>::new();
        let mut ordinal = 0;
        for (i, stmt) in block.iter().enumerate() {
            if !matches!(stmt.kind, StmtKind::While { .. }) {
                continue;
            }
            let index = ordinal;
            ordinal += 1;
            // A singleton cannot participate in this block. In particular
            // avoid cloning each suffix of a long perfect nest for tracing.
            let followed = block
                .get(i + 2)
                .is_some_and(|s| matches!(s.kind, StmtKind::While { .. }));
            let preceded = i >= 3 && matches!(block[i - 2].kind, StmtKind::While { .. });
            if i == 0
                || !(preceded || followed)
                || !matches!(block[i - 1].kind, StmtKind::Let { .. })
            {
                continue;
            }
            *self.budget = self.budget.checked_sub(self.total.len() + 1)?;
            let Some(lane) = analyze(
                self.ids,
                &mut self.trace,
                &self.total,
                self.f,
                &block[i - 1..=i],
            ) else {
                continue;
            };
            if let Some(group) = groups.last_mut().filter(|g| g.accepts(i - 1, &lane)) {
                group.lanes.push(lane);
            } else {
                groups.push(Group {
                    start: i - 1,
                    first_loop: index,
                    lanes: vec![lane],
                });
            }
        }
        for stmt in block.iter_mut() {
            match &mut stmt.kind {
                StmtKind::While { body, .. } => self.block(body, outer + 1)?,
                StmtKind::If {
                    then_block,
                    else_block,
                    ..
                } => {
                    self.block(then_block, outer)?;
                    self.block(else_block, outer)?;
                }
                StmtKind::Switch { arms, .. } => {
                    for arm in arms {
                        self.block(&mut arm.body, outer)?;
                    }
                }
                _ => {}
            }
        }
        // Keep the first guard and last increment at every level.
        // Only private indices are substituted.
        let mut used = 0;
        // Preserve the existing grouping of independent reductions. Only
        // remaining adjacent singletons may form a dependent pair.
        let mut groups = groups.into_iter().peekable();
        while let Some(mut group) = groups.next() {
            let dependencies =
                usize::from(groups.peek().is_some_and(|g| group.feeds(g, &self.total)));
            if dependencies != 0 {
                group.lanes.append(&mut groups.next()?.lanes);
            }
            if group.lanes.len() < 2 {
                continue;
            }
            let first = &group.lanes[0];
            let at = group.start - used;
            let size = 2 * (group.lanes.len() - 1);
            let rest: Block = block.drain(at + 2..at + 2 + size).collect();
            let levels = first.axes.len();
            let body = loop_body(&mut block[at + 1])?;
            for (lane, mut stmt) in group
                .lanes
                .iter()
                .skip(1)
                .zip(rest.into_iter().skip(1).step_by(2))
            {
                let step = loop_body(&mut stmt)?;
                let mut slots = Slots(self.trace.0.clone(), None);
                for (from, to) in lane.axes.iter().zip(&first.axes) {
                    slots.0[from.index.index()] = Some(to.index);
                }
                self.ids.block(&mut slots, step)?;
                merge(body, step, levels)?;
            }
            used += size;
            self.rewrites.push(FusionRewrite {
                function: self.function,
                first_loop: group.first_loop,
                depth: outer + levels,
                levels,
                loops: group.lanes.len(),
                accumulators: group.lanes.len() - dependencies,
                dependencies,
                bounds_checks: group.lanes.iter().map(|l| l.checks).sum(),
                array_limit: first.limit,
            });
        }
        Some(())
    }
}

fn loop_body(stmt: &mut Stmt) -> Option<&mut Block> {
    let StmtKind::While { body, .. } = &mut stmt.kind else {
        return None;
    };
    Some(body)
}

// Preserve the original declaration order of all retained slots. At each
// outer dimension the last increment was declared after all leaf updates.
fn merge(mut left: &mut Block, mut right: &mut Block, levels: usize) -> Option<()> {
    for i in 0..levels {
        left.truncate(left.len().checked_sub(2)?);
        if i + 1 == levels {
            left.append(right);
            return Some(());
        }
        left.extend(right.drain(right.len().checked_sub(2)?..));
        left = loop_body(left.get_mut(1)?)?;
        right = loop_body(right.get_mut(1)?)?;
    }
    None
}

fn integer(x: &Operand) -> Option<u128> {
    let Operand::Const(ConstVal::Int { value, ty }) = x else {
        return None;
    };
    if ty.signed() {
        return None;
    }
    value.parse().ok()
}

// Recognize exactly "let i: usize = 0; while i < source.len() { ...;
// i = i + 1; }". The increment cannot overflow at a successful test.
fn axis<'a>(f: &Function, pair: &'a [Stmt]) -> Option<(Axis, &'a [Stmt])> {
    use StmtKind::*;
    let Let {
        dst: index,
        rv: Rvalue::Use(zero),
    } = &pair[0].kind
    else {
        return None;
    };
    let While {
        head,
        cond: Operand::Copy(test),
        body,
        ..
    } = &pair[1].kind
    else {
        return None;
    };
    if head.len() != 2
        || body.len() < 4
        || integer(zero) != Some(0)
        || f.locals[index.index()] != Ty::Int(IntTy::Usize)
    {
        return None;
    }
    let Let {
        dst: len,
        rv: Rvalue::Len(base),
    } = &head[0].kind
    else {
        return None;
    };
    let Let {
        dst: flag,
        rv:
            Rvalue::Binary {
                op: BinOp::Lt,
                lhs: Operand::Copy(i),
                rhs: Operand::Copy(n),
            },
    } = &head[1].kind
    else {
        return None;
    };
    if !base.proj.is_empty()
        || !matches!(f.locals[base.local.index()], Ty::Array(..) | Ty::Slice(_))
        || test != flag
        || i != index
        || n != len
    {
        return None;
    }
    let [steps @ .., add, advance] = body.as_slice() else {
        return None;
    };
    let Let {
        dst: tmp,
        rv:
            Rvalue::Binary {
                op: BinOp::Add,
                lhs: Operand::Copy(old),
                rhs: one,
            },
    } = &add.kind
    else {
        return None;
    };
    let Assign {
        place: counter,
        src: Operand::Copy(next),
    } = &advance.kind
    else {
        return None;
    };
    if !counter.proj.is_empty()
        || counter.local != *index
        || old != index
        || next != tmp
        || integer(one) != Some(1)
    {
        return None;
    }
    Some((
        Axis {
            index: *index,
            source: base.local,
            private: [*len, *flag, *tmp],
        },
        steps,
    ))
}

fn analyze(
    ids: &mut Ids,
    trace: &mut Slots,
    total: &[usize],
    f: &Function,
    pair: &[Stmt],
) -> Option<Lane> {
    let mut axes = Vec::new();
    let mut inner = pair;
    let mut defined = BTreeSet::new();
    let steps = loop {
        let (axis, code) = axis(f, inner)?;
        if !defined.insert(axis.index) || !axis.private.iter().all(|id| defined.insert(*id)) {
            return None;
        }
        axes.push(axis);
        // No surrounding stores, computed bounds, partial tails or breaks.
        if code.len() != 2 || !matches!(code[1].kind, StmtKind::While { .. }) {
            break code;
        }
        inner = code;
    };
    let (store, steps) = steps.split_last()?;
    let StmtKind::Assign { place: sum, src } = &store.kind else {
        return None;
    };
    if f.params.iter().any(|p| p.local == sum.local) {
        return None;
    }
    let mut state = Check {
        locals: &f.locals,
        axes: &axes,
        defined,
        upper: BTreeMap::new(),
        checked: BTreeMap::new(),
        loads: BTreeSet::new(),
        limit: None,
    };
    state.compute(steps)?;
    if state.defined.contains(&sum.local) || state.checked.is_empty() {
        return None;
    }
    state.bound(src)?;
    let write = match sum.proj.as_slice() {
        [] => Write::Scalar(sum.local),
        // In a shared outer loop we apply this argument separately for
        // each invocation of the pair. Never fuse two entire nests whose
        // outer iterations would overwrite the same buffer elements.
        [Proj::Index(id)]
            if axes.len() == 1
                && axes[0].source != sum.local
                && state.checked.get(id) == Some(&sum.local)
                && matches!(&f.locals[sum.local.index()], Ty::Array(t, _) if **t == Ty::Int(IntTy::U8)) =>
        {
            Write::Element(sum.local)
        }
        _ => return None,
    };
    // Every declaration inside the loop must be private to it. This
    // includes counters, checked indices and all guard and step temporaries.
    trace.1.as_mut()?.clear();
    ids.block(trace, &mut pair.to_vec())?;
    let mut touches = BTreeMap::new();
    for id in trace.1.as_mut()?.drain(..) {
        *touches.entry(id).or_insert(0usize) += 1;
    }
    // The second lane's head and the preceding lane's increment will
    // disappear. No retained operation may read their result slots.
    if axes
        .iter()
        .flat_map(|a| a.private)
        .any(|id| touches.get(&id) != Some(&2))
        || state
            .defined
            .iter()
            .any(|id| touches.get(id) != Some(&total[id.index()]))
    {
        return None;
    }
    let Check {
        checked,
        limit,
        loads,
        ..
    } = state;
    Some(Lane {
        axes,
        write,
        touches,
        loads,
        checks: checked.len(),
        limit,
    })
}

// Unsigned interval analysis of one iteration, starting with arbitrary
// accumulator contents. Bounds are retained only for fresh scalar lets.
// No mutation is allowed before the final accumulator store.
struct Check<'a> {
    locals: &'a [Ty],
    axes: &'a [Axis],
    defined: BTreeSet<LocalId>,
    upper: BTreeMap<LocalId, u128>,
    checked: BTreeMap<LocalId, LocalId>,
    loads: BTreeSet<LocalId>,
    limit: Option<u32>,
}

impl Check<'_> {
    fn max(&self, id: LocalId) -> Option<u128> {
        let Ty::Int(ty) = self.locals[id.index()] else {
            return None;
        };
        (!ty.signed()).then(|| u128::MAX >> (128 - ty.bits()))
    }

    fn bound(&self, op: &Operand) -> Option<u128> {
        match op {
            Operand::Copy(id) => self.upper.get(id).copied().or_else(|| self.max(*id)),
            _ => integer(op),
        }
    }

    fn compute(&mut self, code: &[Stmt]) -> Option<()> {
        for (i, s) in code.iter().enumerate() {
            match &s.kind {
                StmtKind::Let { dst, rv } => self.bind(*dst, rv)?,
                StmtKind::BoundsCheck {
                    dst,
                    index: Operand::Copy(j),
                    place,
                } if place.proj.is_empty() => {
                    let axis = self.axes.iter().find(|a| a.index == *j)?;
                    if place.local != axis.source {
                        // A different fixed array is allowed only along the
                        // innermost dimension. Thus all possible first faults
                        // have one common lexicographic position (0,...,limit).
                        if *j != self.axes.last()?.index {
                            return None;
                        }
                        let Ty::Array(_, size) = self.locals[place.local.index()] else {
                            return None;
                        };
                        self.limit = Some(self.limit.map_or(size, |n| n.min(size)));
                    }
                    self.defined.insert(*dst);
                    self.checked.insert(*dst, place.local);
                }
                StmtKind::If {
                    cond: Operand::Copy(test),
                    then_block,
                    else_block,
                } => {
                    let previous = code.get(i.checked_sub(1)?)?;
                    self.branch(previous, *test, then_block, true)?;
                    self.branch(previous, *test, else_block, false)?;
                }
                _ => return None,
            }
        }
        Some(())
    }

    // Refine the compared local in each arm of a clipping test. A
    // conditional can introduce values but cannot change existing ones.
    fn branch(&mut self, prev: &Stmt, test: LocalId, arm: &Block, yes: bool) -> Option<()> {
        let StmtKind::Let {
            dst,
            rv:
                Rvalue::Binary {
                    op,
                    lhs: Operand::Copy(id),
                    rhs,
                },
        } = &prev.kind
        else {
            return None;
        };
        if *dst != test {
            return None;
        }
        let old = self.upper.get(id).copied();
        if let Some(c) = integer(rhs) {
            let hi = match (op, yes) {
                (BinOp::Le, true) | (BinOp::Gt, false) | (BinOp::Eq, true) | (BinOp::Ne, false) => {
                    Some(c)
                }
                (BinOp::Lt, true) | (BinOp::Ge, false) => Some(c.saturating_sub(1)),
                _ => None,
            };
            if let Some(hi) = hi {
                self.upper
                    .insert(*id, hi.min(self.bound(&Operand::Copy(*id))?));
            }
        }
        for s in arm {
            let StmtKind::Let { dst, rv } = &s.kind else {
                return None;
            };
            self.bind(*dst, rv)?;
        }
        // After the join all arm results fall back to their declared
        // ranges. Undo only this arm's bindings and the guard refinement.
        for s in arm {
            if let StmtKind::Let { dst, .. } = &s.kind {
                self.upper.remove(dst);
            }
        }
        if let Some(old) = old {
            self.upper.insert(*id, old);
        } else {
            self.upper.remove(id);
        }
        Some(())
    }

    fn bind(&mut self, dst: LocalId, rv: &Rvalue) -> Option<()> {
        self.defined.insert(dst);
        let hi = match rv {
            Rvalue::Use(x) => self.bound(x)?,
            Rvalue::Load(Place { local, proj }) => {
                let [Proj::Index(i)] = proj.as_slice() else {
                    return None;
                };
                if self.checked.get(i) != Some(local) {
                    return None;
                }
                self.loads.insert(*local);
                self.max(dst)?
            }
            Rvalue::Cast { arg, wrapping, .. } => {
                let prior = self.bound(arg)?;
                if *wrapping {
                    self.max(dst)?
                } else {
                    prior
                }
            }
            Rvalue::Binary { op, lhs, rhs } => {
                let x = self.bound(lhs)?;
                let y = self.bound(rhs)?;
                match op {
                    BinOp::Add => x.checked_add(y)?,
                    BinOp::Mul => x.checked_mul(y)?,
                    BinOp::AddWrap
                    | BinOp::SubWrap
                    | BinOp::MulWrap
                    | BinOp::BitAnd
                    | BinOp::BitOr
                    | BinOp::BitXor => self.max(dst)?,
                    op if op.is_comparison() => return Some(()),
                    _ => return None,
                }
            }
            _ => return None,
        };
        if hi > self.max(dst)? {
            return None;
        }
        self.upper.insert(dst, hi);
        Some(())
    }
}
