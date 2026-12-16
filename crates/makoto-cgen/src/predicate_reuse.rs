//! Plan lazy reuse of deterministic byte predicates for an activation's stable input.
//! Calls keep their original control flow. A memo can be inherited only by forwarding the
//! same immutable bytes, with a key accounting for every other executable argument.
use std::collections::{BTreeMap, BTreeSet};

use makoto_core::{
    Arg, Block, Callee, ConstVal, FnId, Func, IntTy, LocalId, Operand, ParamMode, Place, Program,
    Rvalue, Site, StmtKind, Ty,
};

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
enum Scalar {
    Length,
    Int(IntTy, i128),
    Bool(bool),
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(crate) struct Key {
    predicate: FnId,
    scalars: Vec<Scalar>,
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(crate) struct Slot {
    pub root: LocalId,
    pub key: Key,
}

#[derive(Default)]
pub(crate) struct CallPlan {
    pub cached: Option<usize>,
    pub forward: Vec<Option<usize>>,
}

pub(crate) struct Reuse {
    slots: Vec<Vec<Slot>>,
    calls: Vec<BTreeMap<Site, CallPlan>>,
}

// Fixed array extent lets a caller identify literal N and Len(array) across
// the array-to-slice conversion, without giving either expression a pointer identity.
#[derive(Clone, Copy, Debug)]
struct Root {
    local: LocalId,
    extent: Option<u32>,
}

impl Root {
    fn key(self, mut key: Key) -> Slot {
        if let Some(n) = self.extent {
            for scalar in &mut key.scalars {
                if *scalar == Scalar::Length {
                    *scalar = Scalar::Int(IntTy::Usize, n.into());
                }
            }
        }
        Slot {
            root: self.local,
            key,
        }
    }
}

struct Inputs<'a> {
    defs: BTreeMap<LocalId, &'a Rvalue>,
    roots: BTreeMap<LocalId, Root>,
}

impl Inputs<'_> {
    fn root(&self, place: &Place) -> Option<Root> {
        if place.proj.is_empty() {
            self.roots.get(&place.local).copied()
        } else {
            None
        }
    }
}

fn predicate(f: &Func) -> bool {
    if f.ret != Ty::Bool || !f.effects.is_empty() || f.body.is_none() {
        return false;
    }
    let mut slices = 0;
    for p in &f.params {
        match p.mode {
            ParamMode::Ghost => {}
            ParamMode::Ref if matches!(&f.locals[p.local.index()].ty, Ty::Slice(t) if **t == Ty::Int(IntTy::U8)) => {
                slices += 1
            }
            ParamMode::Value if matches!(f.locals[p.local.index()].ty, Ty::Int(_) | Ty::Bool) => {}
            _ => return false,
        }
    }
    slices == 1
}

/// A missing key is a local that is never written. A present, empty entry
/// represents a mutable or ambiguous definition and cannot be followed.
pub(super) type Producers<'a> = BTreeMap<LocalId, Option<&'a Rvalue>>;

pub(super) fn immutable_producers<'a>(f: &Func, body: &'a Block) -> Producers<'a> {
    fn visit<'a>(body: &'a Block, defs: &mut Producers<'a>) {
        for stmt in body {
            match &stmt.kind {
                StmtKind::Let { dst, rv } => {
                    defs.entry(*dst)
                        .and_modify(|v| *v = None)
                        .or_insert(Some(rv));
                }
                StmtKind::Assign { place, .. } => {
                    defs.insert(place.local, None);
                }
                StmtKind::BoundsCheck { dst, .. } => {
                    defs.insert(*dst, None);
                }
                StmtKind::Call { args, dst, .. } => {
                    if let Some(id) = dst {
                        defs.insert(*id, None);
                    }
                    for arg in args {
                        if let Arg::Mut(place) = arg {
                            defs.insert(place.local, None);
                        }
                    }
                }
                StmtKind::If {
                    then_block,
                    else_block,
                    ..
                } => {
                    visit(then_block, defs);
                    visit(else_block, defs);
                }
                StmtKind::Switch { arms, .. } => {
                    for arm in arms {
                        if let makoto_core::Pattern::Some(Some(id)) = arm.pattern {
                            defs.insert(id, None);
                        }
                        visit(&arm.body, defs);
                    }
                }
                StmtKind::While { head, body, .. } => {
                    visit(head, defs);
                    visit(body, defs);
                }
                _ => {}
            }
        }
    }

    let mut defs = Producers::new();
    visit(body, &mut defs);
    for (id, value) in &mut defs {
        if f.locals[id.index()].mutable {
            *value = None;
        }
    }
    defs
}

// Length temporaries can be initialized in a loop. A single immutable Core definition
// always denotes the same length here because a slice formal cannot be rebound.
fn inputs<'a>(f: &Func, body: &'a Block) -> Inputs<'a> {
    let defs = immutable_producers(f, body);
    let mut roots = BTreeMap::new();
    for p in &f.params {
        if defs.contains_key(&p.local) {
            continue;
        }
        let extent = match (&f.locals[p.local.index()].ty, p.mode) {
            (Ty::Slice(t), ParamMode::Ref) if **t == Ty::Int(IntTy::U8) => None,
            (Ty::Array(t, n), ParamMode::Ref | ParamMode::Value) if **t == Ty::Int(IntTy::U8) => {
                Some(*n)
            }
            _ => continue,
        };
        roots.insert(
            p.local,
            Root {
                local: p.local,
                extent,
            },
        );
    }
    let defs: BTreeMap<_, _> = defs
        .into_iter()
        .filter_map(|(id, rv)| Some((id, rv?)))
        .collect();
    // Top-level unique initialization ensures the allocated bytes have one
    // value for the entire live interval. A second producer, a mutable loan,
    // or any assignment to the array already disqualifies it.
    for stmt in body {
        if let StmtKind::Let { dst, .. } = &stmt.kind {
            if let Ty::Array(t, n) = &f.locals[dst.index()].ty {
                if **t == Ty::Int(IntTy::U8) && defs.contains_key(dst) {
                    roots.insert(
                        *dst,
                        Root {
                            local: *dst,
                            extent: Some(*n),
                        },
                    );
                }
            }
        }
    }
    Inputs { defs, roots }
}

fn scalar(arg: &Operand, root: LocalId, defs: &BTreeMap<LocalId, &Rvalue>) -> Option<Scalar> {
    let mut value = arg;
    // A syntactically valid loop can still have definitions along a back edge.
    for _ in 0..=defs.len() {
        match value {
            Operand::Const(ConstVal::Bool(b)) => return Some(Scalar::Bool(*b)),
            Operand::Const(c) => {
                let (v, t) = c.as_int()?;
                return Some(Scalar::Int(t, v));
            }
            Operand::Copy(id) => match defs.get(id)? {
                Rvalue::Use(v) => value = v,
                Rvalue::Len(p) if *p == Place::local(root) => return Some(Scalar::Length),
                _ => return None,
            },
            _ => return None,
        }
    }
    None
}

fn direct(inputs: &Inputs, callee: FnId, args: &[Arg]) -> Option<Slot> {
    let root = args.iter().find_map(|a| match a {
        Arg::Shared(p) => inputs.root(p),
        _ => None,
    })?;
    let mut scalars = Vec::new();
    for arg in args {
        match arg {
            Arg::Shared(p) if *p == Place::local(root.local) => {}
            Arg::Value(v) => scalars.push(scalar(v, root.local, &inputs.defs)?),
            _ => return None,
        }
    }
    Some(root.key(Key {
        predicate: callee,
        scalars,
    }))
}

#[derive(Default)]
struct Edge {
    callee: usize,
    direct: Option<Slot>,
    // Callee formals whose contents equal an immutable root's contents in this activation.
    roots: BTreeMap<LocalId, Root>,
}

impl Edge {
    fn map(&self, slot: &Slot) -> Option<Slot> {
        Some(self.roots.get(&slot.root)?.key(slot.key.clone()))
    }
}

// Number of possible evaluations on one execution path, saturated at two.
type Counts = BTreeMap<Slot, u8>;

fn combine(dst: &mut Counts, src: Counts, sequential: bool) {
    for (slot, n) in src {
        let v = dst.entry(slot).or_default();
        *v = if sequential {
            (*v + n).min(2)
        } else {
            (*v).max(n)
        };
    }
}

// Keep early returns apart from continuing paths. Otherwise a call on a branch
// that returns could spuriously justify a cache for a later, unreachable call.
#[derive(Default)]
struct Paths {
    live: Option<Counts>,
    finished: Option<Counts>,
}

fn either(dst: &mut Option<Counts>, src: Option<Counts>) {
    if let Some(other) = src {
        if let Some(counts) = dst {
            combine(counts, other, false);
        } else {
            *dst = Some(other);
        }
    }
}

impl Paths {
    fn through(demands: Counts) -> Self {
        Self {
            live: Some(demands),
            finished: None,
        }
    }

    fn append(&mut self, next: Self) {
        let Some(prior) = self.live.take() else {
            return;
        };
        if let Some(stopped) = next.finished {
            let mut path = prior.clone();
            combine(&mut path, stopped, true);
            either(&mut self.finished, Some(path));
        }
        if let Some(more) = next.live {
            let mut path = prior;
            combine(&mut path, more, true);
            self.live = Some(path);
        }
    }

    fn alternative(&mut self, other: Self) {
        either(&mut self.live, other.live);
        either(&mut self.finished, other.finished);
    }

    fn demands(mut self) -> Counts {
        either(&mut self.finished, self.live);
        self.finished.unwrap_or_default()
    }
}

#[derive(Default)]
struct Summary {
    candidate: bool,
    demands: Counts,
    edges: BTreeMap<Site, Edge>,
}

struct Analyzer<'a> {
    program: &'a Program,
    summaries: Vec<Option<Summary>>,
}

// The validator permits direct recursion but rejects mutually recursive functions.
// Self-calls keep independent activations and never contribute a wrapper demand.
impl Analyzer<'_> {
    fn analyze_fn(&mut self, index: usize) {
        if self.summaries[index].is_some() {
            return;
        }
        let f = &self.program.fns[index];
        let mut summary = Summary::default();
        if let Some(body) = &f.body {
            let inputs = inputs(f, body);
            let mut has_loop = false;
            summary.demands = self
                .block(index, body, &inputs, &mut summary.edges, &mut has_loop)
                .demands();
            summary.candidate = has_loop && predicate(f);
        }
        self.summaries[index] = Some(summary);
    }

    fn block(
        &mut self,
        index: usize,
        body: &Block,
        inputs: &Inputs,
        edges: &mut BTreeMap<Site, Edge>,
        has_loop: &mut bool,
    ) -> Paths {
        let mut paths = Paths::through(Counts::new());
        for stmt in body {
            if paths.live.is_none() {
                break;
            }
            let next = match &stmt.kind {
                StmtKind::Call {
                    callee: Callee::Fn(id),
                    args,
                    ..
                } if id.index() != index => {
                    self.analyze_fn(id.index());

                    let callee = &self.program.fns[id.index()];
                    let child = self.summaries[id.index()].as_ref().unwrap();
                    let mut edge = Edge {
                        callee: id.index(),
                        ..Edge::default()
                    };
                    for (p, a) in callee
                        .params
                        .iter()
                        .filter(|p| p.mode != ParamMode::Ghost)
                        .zip(args)
                    {
                        let root = match (p.mode, a) {
                            (ParamMode::Ref, Arg::Shared(place)) => inputs.root(place),
                            // Copying an entire array gives the callee the same bytes.
                            // The callee only exports demands on its stable roots.
                            (ParamMode::Value, Arg::Value(Operand::Copy(id))) => {
                                inputs.roots.get(id).copied().filter(|r| r.extent.is_some())
                            }
                            _ => None,
                        };
                        if let Some(root) = root {
                            edge.roots.insert(p.local, root);
                        }
                    }
                    if child.candidate {
                        edge.direct = direct(inputs, *id, args);
                    }
                    let mut demands = Counts::new();
                    for (slot, n) in &child.demands {
                        if let Some(mapped) = edge.map(slot) {
                            let count = demands.entry(mapped).or_default();
                            *count = (*count + n).min(2);
                        }
                    }
                    if let Some(slot) = &edge.direct {
                        demands.insert(slot.clone(), 1);
                    }
                    edges.insert(stmt.site, edge);
                    Paths::through(demands)
                }
                StmtKind::If {
                    then_block,
                    else_block,
                    ..
                } => {
                    if let StmtKind::If {
                        cond: Operand::Const(ConstVal::Bool(b)),
                        ..
                    } = &stmt.kind
                    {
                        self.block(
                            index,
                            if *b { then_block } else { else_block },
                            inputs,
                            edges,
                            has_loop,
                        )
                    } else {
                        let mut branches = self.block(index, then_block, inputs, edges, has_loop);
                        branches
                            .alternative(self.block(index, else_block, inputs, edges, has_loop));
                        branches
                    }
                }
                StmtKind::Switch { arms, .. } => {
                    let mut branches = Paths::default();
                    for arm in arms {
                        branches.alternative(self.block(index, &arm.body, inputs, edges, has_loop));
                    }
                    branches
                }
                StmtKind::While {
                    head, cond, body, ..
                } => {
                    let test = self.block(index, head, inputs, edges, has_loop);
                    match (&test.live, cond) {
                        (None, _) | (_, Operand::Const(ConstVal::Bool(false))) => test,
                        (Some(head_live), _) => {
                            let iteration = self.block(index, body, inputs, edges, has_loop);
                            // Follow a back edge only when both head and body can fall through.
                            // A returning arm can occur after any number of complete iterations.
                            let mut history = Counts::new();
                            if let Some(again) = iteration.live {
                                *has_loop = true;
                                history = head_live.clone();
                                combine(&mut history, again, true);
                                for n in history.values_mut() {
                                    *n = 2;
                                }
                            }
                            let mut last = Paths {
                                live: None,
                                finished: iteration.finished,
                            };
                            if *cond != Operand::Const(ConstVal::Bool(true)) {
                                last.live = Some(Counts::new());
                            }
                            let mut final_test = test;
                            final_test.append(last);
                            let mut exits = Paths::through(history);
                            exits.append(final_test);
                            exits
                        }
                    }
                }
                StmtKind::Return { .. } | StmtKind::Unreachable => {
                    either(&mut paths.finished, paths.live.take());
                    break;
                }
                _ => continue,
            };
            paths.append(next);
        }
        paths
    }
}

impl Reuse {
    /// [0.2] No cached predicate: the emitter of a 0.2 program does not apply this analysis.
    pub(crate) fn none(program: &Program) -> Self {
        Self {
            slots: (0..program.fns.len()).map(|_| Vec::new()).collect(),
            calls: (0..program.fns.len()).map(|_| BTreeMap::new()).collect(),
        }
    }

    pub(crate) fn analyze(program: &Program) -> Self {
        let mut a = Analyzer {
            program,
            summaries: (0..program.fns.len()).map(|_| None).collect(),
        };
        for i in 0..program.fns.len() {
            a.analyze_fn(i);
        }
        let summaries: Vec<_> = a.summaries.into_iter().map(Option::unwrap).collect();
        let mut active: Vec<BTreeSet<Slot>> = summaries
            .iter()
            .map(|s| {
                s.demands
                    .iter()
                    .filter(|(_, n)| **n >= 2)
                    .map(|(slot, _)| slot.clone())
                    .collect()
            })
            .collect();
        // Keep a single identity at every level of the call chain. An intermediate
        // only needs a slot if an ancestor can actually reuse that predicate result.
        let mut pending: Vec<_> = active
            .iter()
            .enumerate()
            .flat_map(|(i, slots)| slots.iter().cloned().map(move |s| (i, s)))
            .collect();
        while let Some((i, parent)) = pending.pop() {
            for edge in summaries[i].edges.values() {
                for child in summaries[edge.callee].demands.keys() {
                    if edge.map(child).as_ref() == Some(&parent)
                        && active[edge.callee].insert(child.clone())
                    {
                        pending.push((edge.callee, child.clone()));
                    }
                }
            }
        }
        let slots: Vec<Vec<Slot>> = active
            .into_iter()
            .map(|s| s.into_iter().collect())
            .collect();
        let calls = summaries
            .into_iter()
            .enumerate()
            .map(|(i, summary)| {
                let mut plans = BTreeMap::new();
                for (site, edge) in summary.edges {
                    let lookup = |s: &Slot| slots[i].binary_search(s).ok();
                    let cached = edge.direct.as_ref().and_then(lookup);
                    let forward: Vec<_> = slots[edge.callee]
                        .iter()
                        .map(|slot| edge.map(slot).and_then(|s| lookup(&s)))
                        .collect();
                    if cached.is_some() || !forward.is_empty() {
                        plans.insert(site, CallPlan { cached, forward });
                    }
                }
                plans
            })
            .collect();
        Self { slots, calls }
    }

    pub(crate) fn slots(&self, fn_idx: usize) -> &[Slot] {
        &self.slots[fn_idx]
    }
    pub(crate) fn call(&self, fn_idx: usize, site: Site) -> Option<&CallPlan> {
        self.calls[fn_idx].get(&site)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use makoto_validate::build::{self as b, FnBuilder, ProgramBuilder};

    fn slice() -> Ty {
        Ty::Slice(Box::new(Ty::Int(IntTy::U8)))
    }

    #[test]
    fn mutually_exclusive_returns_do_not_allocate_a_memo() {
        let mut p = ProgramBuilder::new("paths");
        let mut scan = FnBuilder::new("main", "scan", Ty::Bool);
        scan.param("data", slice(), ParamMode::Ref);
        let condition = scan.param("condition", Ty::Bool, ParamMode::Value);
        let scan = p.add_fn(scan.finish(vec![
            b::while_(vec![], b::copy(condition), vec![], vec![], vec![]),
            b::ret(b::cbool(true)),
        ]));
        let mut caller = FnBuilder::new("main", "choose", Ty::Unit);
        let root = caller.param("bytes", slice(), ParamMode::Ref);
        let choose = caller.param("choose", Ty::Bool, ParamMode::Value);
        let a = caller.temp(Ty::Bool);
        let b = caller.temp(Ty::Bool);
        let args = vec![Arg::Shared(Place::local(root)), Arg::Value(b::cbool(false))];
        let branch = vec![b::call(Some(a), scan, args.clone()), b::ret_unit()];
        let id = p.add_fn(caller.finish(vec![
            b::if_(b::copy(choose), branch, vec![]),
            b::call(Some(b), scan, args),
            b::ret_unit(),
        ]));
        assert!(Reuse::analyze(&p.finish()).slots(id.index()).is_empty());
    }

    #[test]
    fn scalar_with_alternative_producers_is_never_a_length_key() {
        let mut f = FnBuilder::new("main", "mixed", Ty::Unit);
        let root = f.param("bytes", slice(), ParamMode::Ref);
        let n = f.temp(Ty::Int(IntTy::Usize));
        let first = b::let_(n, Rvalue::Len(Place::local(root)));
        let mut func = f.finish(vec![]);
        for other in [
            b::bounds_check(n, b::cint(0, IntTy::Usize), Place::local(root)),
            b::call(Some(n), FnId(0), vec![]),
            b::switch(
                b::copy(root),
                vec![(makoto_core::Pattern::Some(Some(n)), vec![])],
            ),
        ] {
            func.body = Some(vec![b::if_(
                b::cbool(true),
                vec![first.clone()],
                vec![other],
            )]);
            let data = inputs(&func, func.body.as_ref().unwrap());
            assert!(scalar(&Operand::Copy(n), root, &data.defs).is_none());
        }
    }

    #[test]
    fn full_array_copy_and_shared_array_forward_the_same_canonical_key() {
        let mut p = ProgramBuilder::new("array_forward");
        let extent = 4;
        let array = Ty::Array(Box::new(Ty::Int(IntTy::U8)), extent);
        let mut scan = FnBuilder::new("main", "scan", Ty::Bool);
        scan.param("bytes", slice(), ParamMode::Ref);
        scan.param("end", Ty::Int(IntTy::Usize), ParamMode::Value);
        let cond = scan.param("condition", Ty::Bool, ParamMode::Value);
        let scan = p.add_fn(scan.finish(vec![
            b::while_(vec![], b::copy(cond), vec![], vec![], vec![]),
            b::ret(b::cbool(true)),
        ]));
        let mut wrapper = FnBuilder::new("main", "by_value", Ty::Bool);
        let copy = wrapper.param("bytes", array.clone(), ParamMode::Value);
        let result = wrapper.temp(Ty::Bool);
        let wrapper = p.add_fn(wrapper.finish(vec![
            b::call(
                Some(result),
                scan,
                vec![
                    Arg::Shared(Place::local(copy)),
                    Arg::Value(b::cint(extent.into(), IntTy::Usize)),
                    Arg::Value(b::cbool(false)),
                ],
            ),
            b::ret(b::copy(result)),
        ]));
        let mut caller = FnBuilder::new("main", "caller", Ty::Unit);
        let root = caller.param("source", array, ParamMode::Value);
        let n = caller.temp(Ty::Int(IntTy::Usize));
        let via_copy = caller.temp(Ty::Bool);
        let via_borrow = caller.temp(Ty::Bool);
        let caller = caller.finish(vec![
            b::call(Some(via_copy), wrapper, vec![Arg::Value(b::copy(root))]),
            b::let_(n, Rvalue::Len(Place::local(root))),
            b::call(
                Some(via_borrow),
                scan,
                vec![
                    Arg::Shared(Place::local(root)),
                    Arg::Value(b::copy(n)),
                    Arg::Value(b::cbool(false)),
                ],
            ),
            b::ret_unit(),
        ]);
        let body = caller.body.as_ref().unwrap();
        let (copy_site, borrow_site) = (body[0].site, body[2].site);
        let caller = p.add_fn(caller);
        let plan = Reuse::analyze(&p.finish());
        assert_eq!(plan.slots(caller.index()).len(), 1);
        assert_eq!(plan.slots(wrapper.index()).len(), 1);
        assert_eq!(
            plan.call(caller.index(), copy_site).unwrap().forward,
            vec![Some(0)]
        );
        assert_eq!(
            plan.call(caller.index(), borrow_site).unwrap().cached,
            Some(0)
        );
    }
}
