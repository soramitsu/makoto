//! Check the slice accesses of a loop once, before its first iteration.
//!
//! This covers the subscripts whose checks depend on the data of earlier iterations. The
//! middle of a halved search interval stays below the end of that interval. A cursor that
//! never advances further than the cursors of the head stays within their distance to the
//! limits. A filter that appends to `out[k]` at most once per element is an example.
//!
//! A subscript that only counts iterations keeps its check. The processor predicts it, so
//! a second loop version would only add an entry test to short loops.
use super::Function;
use super::stream_prefix::{Iteration, Limit, Orders, Sum, Term, Value};
use crate::GenResult;
use makoto_base::Span;
use makoto_core::*;
use std::collections::BTreeSet;

const MAX_PATHS: usize = 32;
const MAX_STATEMENTS: usize = 400;

/// One path through an iteration, in terms of the values that start the iteration.
#[derive(Clone)]
struct Path<'a> {
    state: Iteration<'a>,
    /// Comparisons that hold on this path.
    facts: Vec<Limit>,
    /// The orders that its tests leave for two loaded values.
    orders: Vec<([LocalId; 2], Orders)>,
}

struct Subscript {
    site: Site,
    slice: LocalId,
    /// `None` for a value that the analysis cannot follow.
    index: Option<Sum>,
    facts: Vec<Limit>,
}

#[derive(Default)]
struct Paths<'a> {
    subscripts: Vec<Subscript>,
    /// The tests that every entry into the body passes.
    limits: Vec<Limit>,
    /// Every path that can start another iteration.
    ends: Vec<Iteration<'a>>,
    statements: usize,
}

fn length(slice: LocalId) -> Sum {
    Sum::term(Term::Length(Place::local(slice)))
}

fn by_reference(f: &Func, id: LocalId) -> bool {
    f.params
        .iter()
        .any(|p| p.local == id && p.mode != ParamMode::Value)
}

/// A borrowed slice keeps its data pointer and length for the whole call.
fn borrowed_slice(f: &Func, id: LocalId) -> bool {
    by_reference(f, id) && matches!(f.locals[id.index()].ty, Ty::Slice(_))
}

/// Whether the function alone can change this sum. A foreign caller could make a reference
/// overlap a stored element, so a sum that reads one never qualifies.
fn unaliased(f: &Func, sum: &Sum) -> bool {
    sum.terms.iter().all(|(term, _)| match term {
        Term::Local(id) => !by_reference(f, *id),
        Term::Field(place) => !by_reference(f, place.local),
        Term::Length(place) => borrowed_slice(f, place.local) || !by_reference(f, place.local),
        Term::Middle(of) => of.iter().all(|sum| unaliased(f, sum)),
    })
}

/// The path that follows this outcome of a condition, unless the outcome cannot occur.
fn follow<'a>(path: &Path<'a>, cond: &Operand, taken: bool) -> Option<Path<'a>> {
    let mut path = path.clone();
    match path.state.operand(cond) {
        Some(Value::Known(ConstVal::Bool(b))) if b != taken => return None,
        Some(Value::Test(limit, holds)) if holds == taken => path.facts.push(limit),
        Some(Value::Ordered([x, y], orders)) => {
            let orders = if taken { orders } else { orders.not() };
            match path
                .orders
                .iter_mut()
                .find(|(pair, _)| *pair == [x, y] || *pair == [y, x])
            {
                Some((pair, known)) => {
                    *known = known.and(if *pair == [x, y] {
                        orders
                    } else {
                        orders.reversed()
                    })?;
                }
                None => path.orders.push(([x, y], orders)),
            }
        }
        _ => {}
    }
    // The local that holds the condition has this value until it is written again.
    if let Operand::Copy(id) = cond {
        if path.state.values.contains_key(id) {
            path.state
                .values
                .insert(*id, Value::Known(ConstVal::Bool(taken)));
        }
    }
    Some(path)
}

impl<'a> Paths<'a> {
    fn new(
        program: &'a Program,
        func: &'a Func,
        head: &[Stmt],
        cond: &Operand,
        body: &[Stmt],
    ) -> Option<Self> {
        let mut state = Iteration::new(program, func);
        state.open = true;
        let mut paths = Self::default();
        let tested = paths.block(
            vec![Path {
                state,
                facts: Vec::new(),
                orders: Vec::new(),
            }],
            head,
        )?;
        let entries: Vec<_> = tested
            .iter()
            .filter_map(|path| follow(path, cond, true))
            .collect();
        let (first, others) = entries.split_first()?;
        let everywhere = |l: &&Limit| l.ordered && others.iter().all(|path| path.facts.contains(l));
        paths.limits = first.facts.iter().filter(everywhere).cloned().collect();
        let ends = paths.block(entries, body)?;
        paths.ends = ends.into_iter().map(|path| path.state).collect();
        Some(paths)
    }

    /// The paths that reach the end of the block, or `None` for an unsupported loop.
    fn block(&mut self, mut paths: Vec<Path<'a>>, block: &[Stmt]) -> Option<Vec<Path<'a>>> {
        for stmt in block {
            self.statements += paths.len();
            if paths.len() > MAX_PATHS || self.statements > MAX_STATEMENTS {
                return None;
            }
            match &stmt.kind {
                StmtKind::Ghost(_) => {}
                StmtKind::Let { .. } => {
                    for path in &mut paths {
                        path.state.step(stmt)?;
                    }
                }
                StmtKind::BoundsCheck { index, place, .. } => {
                    for path in &mut paths {
                        let value = path.state.operand(index);
                        if place.proj.is_empty() && borrowed_slice(path.state.func, place.local) {
                            self.subscripts.push(Subscript {
                                site: stmt.site,
                                slice: place.local,
                                index: match value {
                                    Some(Value::Sum(index)) => Some(index),
                                    _ => None,
                                },
                                facts: path.facts.clone(),
                            });
                        }
                        path.state.step(stmt)?;
                    }
                }
                StmtKind::Assign { place, .. } => {
                    for path in &mut paths {
                        if place.proj.is_empty() {
                            path.state.step(stmt)?;
                        } else if !borrowed_slice(path.state.func, place.local) {
                            path.state.assign(place.local, Value::Other);
                        }
                    }
                }
                StmtKind::Call { dst, args, .. } => {
                    for path in &mut paths {
                        for arg in args {
                            match arg {
                                Arg::Mut(place)
                                    if !borrowed_slice(path.state.func, place.local) =>
                                {
                                    path.state.assign(place.local, Value::Other);
                                }
                                _ => {}
                            }
                        }
                        if let Some(dst) = dst {
                            path.state.bind(*dst, Value::Other);
                        }
                    }
                }
                StmtKind::If {
                    cond,
                    then_block,
                    else_block,
                } => {
                    let mut after = Vec::new();
                    for (taken, arm) in [(true, then_block), (false, else_block)] {
                        let arrivals = paths
                            .iter()
                            .filter_map(|path| follow(path, cond, taken))
                            .collect();
                        after.extend(self.block(arrivals, arm)?);
                    }
                    paths = after;
                }
                StmtKind::Switch { arms, .. } => {
                    let mut after = Vec::new();
                    for arm in arms {
                        let mut arrivals = paths.clone();
                        match &arm.pattern {
                            Pattern::Some(Some(id)) => {
                                for path in &mut arrivals {
                                    path.state.bind(*id, Value::Other);
                                }
                            }
                            Pattern::Bind { .. } => return None,
                            _ => {}
                        }
                        after.extend(self.block(arrivals, &arm.body)?);
                    }
                    paths = after;
                }
                StmtKind::Return { .. } | StmtKind::Unreachable => return Some(Vec::new()),
                _ => return None,
            }
        }
        Some(paths)
    }

    /// Whether every iteration sees the value that the sum has at the entry.
    fn fixed(&self, func: &Func, sum: &Sum) -> bool {
        unaliased(func, sum)
            && sum.terms.iter().all(|(term, _)| {
                let root = match term {
                    Term::Local(id) => *id,
                    Term::Field(place) => place.local,
                    Term::Length(place) if borrowed_slice(func, place.local) => return true,
                    Term::Length(place) => place.local,
                    Term::Middle(_) => return false,
                };
                !self
                    .ends
                    .iter()
                    .any(|end| end.carried.contains(&root) || end.bound.contains(&root))
            })
    }

    /// Whether no iteration raises this limit above its value at the entry. The end of a
    /// halved interval either stays or becomes the middle, which is below it.
    fn never_rises(&self, func: &Func, high: &Sum) -> bool {
        if self.fixed(func, high) {
            return true;
        }
        let Some(id) = high.local().filter(|id| !by_reference(func, *id)) else {
            return false;
        };
        self.ends.iter().all(|end| {
            !end.bound.contains(&id)
                && match end.values.get(&id) {
                    None => true,
                    Some(Value::Sum(next)) => {
                        next == high
                            || self
                                .limits
                                .iter()
                                .any(|l| l.high == *high && next.is_middle_of(l))
                    }
                    Some(_) => false,
                }
        })
    }

    /// The advance of a cursor on every path, if it is at most one everywhere.
    fn steps(&self, func: &Func, id: LocalId) -> Option<Vec<u64>> {
        if by_reference(func, id) {
            return None;
        }
        let step = |end: &Iteration<'_>| match end.values.get(&id) {
            _ if end.bound.contains(&id) => None,
            None => Some(0),
            Some(Value::Sum(next)) => {
                let step = next.minus(&Sum::term(Term::Local(id)));
                (step.terms.is_empty() && step.constant <= 1).then_some(step.constant)
            }
            Some(_) => None,
        };
        self.ends.iter().map(step).collect()
    }
}

enum Bound {
    /// The head or an earlier test is already a check of this subscript.
    Tested,
    /// `offset + scale * middle`, with the middle below the limit in every iteration.
    Below {
        slice: LocalId,
        offset: Sum,
        scale: u64,
        limit: Sum,
    },
    /// `start` advances at most as far as the lower sides of the limits together.
    Behind {
        slice: LocalId,
        start: Sum,
        limits: Vec<Limit>,
    },
}

impl Bound {
    fn new(
        func: &Func,
        paths: &Paths<'_>,
        counters: &[(Limit, Vec<u64>)],
        at: &Subscript,
    ) -> Option<Self> {
        let index = at.index.as_ref().filter(|index| unaliased(func, index))?;
        let size = length(at.slice);
        if at
            .facts
            .iter()
            .any(|l| l.ordered && l.low == *index && l.high == size)
        {
            return Some(Self::Tested);
        }
        let mut moving = index
            .terms
            .iter()
            .filter(|(term, _)| !paths.fixed(func, &Sum::term(term.clone())));
        let (Some((term, scale)), None) = (moving.next(), moving.next()) else {
            return None;
        };
        let cursor = Sum::term(term.clone());
        let offset = index.minus(&cursor.scaled(*scale));
        // A negative scale or distance never passes the test at the entry. Neither does a
        // fixed distance beyond a limit that is the length itself.
        if *scale > u64::from(u32::MAX) || offset.constant > u64::MAX / 2 {
            return None;
        }
        if let Term::Middle(_) = term {
            // A test on this path holds before the subscript, even within the head.
            let limit = at
                .facts
                .iter()
                .find(|l| cursor.is_middle_of(l) && paths.never_rises(func, &l.high))?;
            if *scale == 1 && offset.terms.is_empty() && offset.constant != 0 {
                return None;
            }
            return Some(Self::Below {
                slice: at.slice,
                offset,
                scale: *scale,
                limit: limit.high.clone(),
            });
        }
        let (Term::Local(id), 1) = (term, *scale) else {
            return None;
        };
        // The head tests its own cursors in every iteration.
        if counters
            .iter()
            .any(|(limit, _)| limit.low.local() == Some(*id))
        {
            return None;
        }
        let steps = paths.steps(func, *id)?;
        let within = |used: &[&(Limit, Vec<u64>)]| {
            steps
                .iter()
                .enumerate()
                .all(|(i, step)| *step <= used.iter().map(|(_, s)| s[i]).sum())
        };
        let used = match counters.iter().find(|counter| within(&[*counter])) {
            Some(counter) => vec![counter],
            None => counters.iter().collect(),
        };
        // Before the head has tested one of them, all distances can already be zero.
        let entered = used.iter().any(|(limit, _)| at.facts.contains(limit));
        (entered && within(&used)).then(|| Self::Behind {
            slice: at.slice,
            start: index.clone(),
            limits: used.iter().map(|(limit, _)| limit.clone()).collect(),
        })
    }
}

fn bounds(
    program: &Program,
    func: &Func,
    head: &[Stmt],
    cond: &Operand,
    body: &[Stmt],
    covered: &BTreeSet<Site>,
) -> Option<(Vec<Bound>, BTreeSet<Site>)> {
    let paths = Paths::new(program, func, head, cond, body)?;
    // `c < end` with a unit step and a fixed end counts the iterations that advance c.
    let counters: Vec<_> = paths
        .limits
        .iter()
        .filter(|limit| paths.fixed(func, &limit.high))
        .filter_map(|limit| Some((limit.clone(), paths.steps(func, limit.low.local()?)?)))
        .collect();
    let mut result = Vec::new();
    let mut sites = BTreeSet::new();
    let mut unknown = BTreeSet::new();
    for at in paths
        .subscripts
        .iter()
        .filter(|at| !covered.contains(&at.site))
    {
        // Paths can reach one site with different subscripts. All of them must qualify.
        match Bound::new(func, &paths, &counters, at) {
            Some(bound) => {
                if !matches!(bound, Bound::Tested) {
                    sites.insert(at.site);
                }
                result.push((at.site, bound));
            }
            None => {
                unknown.insert(at.site);
            }
        }
    }
    sites.retain(|site| !unknown.contains(site));
    result.retain(|(site, _)| sites.contains(site));
    (!sites.is_empty()).then(|| (result.into_iter().map(|(_, bound)| bound).collect(), sites))
}

impl Function<'_, '_> {
    /// A condition at the loop entry, and the subscripts that it keeps in range.
    pub(super) fn cursor_bounds(
        &mut self,
        head: &[Stmt],
        cond: &Operand,
        body: &[Stmt],
        covered: &BTreeSet<Site>,
        span: Span,
    ) -> GenResult<Option<(String, BTreeSet<Site>)>> {
        let Some((bounds, sites)) = bounds(self.program, self.func, head, cond, body, covered)
        else {
            return Ok(None);
        };
        let mut guards: Vec<String> = Vec::new();
        for bound in bounds {
            let conditions = match bound {
                Bound::Tested => continue,
                Bound::Below {
                    slice,
                    offset,
                    scale,
                    limit,
                } => {
                    if limit == length(slice) && scale == 1 && offset == Sum::default() {
                        continue;
                    }
                    let (len, end) = (
                        self.length(&Place::local(slice), span)?.0,
                        self.sum(&limit, span)?,
                    );
                    let offset = (offset != Sum::default())
                        .then(|| self.sum(&offset, span))
                        .transpose()?;
                    match (offset, scale) {
                        (None, 1) => vec![format!("{end} <= {len}")],
                        (Some(offset), 1) => vec![
                            format!("{offset} <= {len}"),
                            format!("{end} <= {len} - {offset}"),
                        ],
                        // The largest cursor is one below the limit.
                        (offset, scale) => {
                            let offset = offset.unwrap_or_else(|| "0".into());
                            vec![
                                format!("{offset} < {len}"),
                                format!("{end} - 1 <= ({len} - 1 - {offset}) / {scale}"),
                            ]
                        }
                    }
                }
                Bound::Behind {
                    slice,
                    start,
                    limits,
                } => {
                    let (len, start) = (
                        self.length(&Place::local(slice), span)?.0,
                        self.sum(&start, span)?,
                    );
                    let mut conditions = vec![format!("{start} <= {len}")];
                    let mut room = format!("{len} - {start}");
                    // Subtract the distances in turn so that their sum cannot wrap.
                    for limit in &limits {
                        let (low, high) =
                            (self.sum(&limit.low, span)?, self.sum(&limit.high, span)?);
                        conditions.push(format!("{low} < {high}"));
                        conditions.push(format!("{high} - {low} <= {room}"));
                        room = format!("{room} - ({high} - {low})");
                    }
                    conditions
                }
            };
            for condition in conditions {
                if !guards.contains(&condition) {
                    guards.push(condition);
                }
            }
        }
        // Without a condition the C compiler already sees every test.
        Ok((!guards.is_empty()).then(|| (guards.join(" && "), sites)))
    }
}
