//! Path-sensitive proof over matched Core control regions. A BDD denotes
//! the exact set of entry valuations reaching each statement. Both arms
//! of a branch run under disjoint guards. Their join preserves only the
//! valuations that have neither returned nor overflowed.
//!
//! Equal control skeletons and equal transitions at each marker give a
//! lockstep argument across the remaining effects, loop back edges and
//! recursive calls. There is no bound on the number of region visits.

use super::{
    bdd::{Bdd, Bit, ONE, ZERO},
    scalar::expression,
    word::Word,
};
use crate::{
    control_model, Block, ControlModel, ControlRegion, FnId, LocalId, Operand, Program, Stmt,
    StmtKind, Ty,
};
use std::collections::BTreeMap;

#[derive(Default)]
pub(super) struct Stats {
    pub functions: usize,
    pub regions: usize,
    pub symbolic_regions: usize,
    pub decision_nodes: usize,
    pub skeleton_bytes: usize,
    pub return_guards: usize,
    pub teacher_branches: usize,
    pub candidate_branches: usize,
}

pub(super) fn prove(p: &Program, teacher: FnId, target: FnId) -> Option<Stats> {
    let a = control_model(p, teacher)?;
    let b = control_model(p, target)?;
    let stats = align(a, b)?;
    (stats.return_guards + stats.teacher_branches + stats.candidate_branches != 0).then_some(stats)
}

pub(super) fn align(a: ControlModel, b: ControlModel) -> Option<Stats> {
    if a.skeleton != b.skeleton || a.functions.len() != b.functions.len() {
        return None;
    }
    let mut stats = Stats {
        functions: a.functions.len(),
        skeleton_bytes: a.skeleton.len(),
        return_guards: a.return_guards + b.return_guards,
        ..Stats::default()
    };
    let mut arena = Bdd::default();
    let mut budget = 4096;
    for (left, right) in a.functions.iter().zip(&b.functions) {
        if left.locals != right.locals || left.regions.len() != right.regions.len() {
            return None;
        }
        for (x, y) in left.regions.iter().zip(&right.regions) {
            stats.regions += 1;
            if x == y {
                continue;
            }
            stats.symbolic_regions += 1;
            charge(&x.body, &mut budget, &mut stats.teacher_branches)?;
            charge(&y.body, &mut budget, &mut stats.candidate_branches)?;
            let mut inputs = left.locals.clone();
            // Abstract the results of identical leading operations as
            // fresh equal inputs. Stop before a Boolean guard so that
            // later checked casts can use its exact range restriction.
            let mut start = 0;
            for (u, v) in x.body.iter().zip(&y.body) {
                if u != v {
                    break;
                }
                let StmtKind::Let { dst, .. } = &u.kind else {
                    break;
                };
                let ty = if dst.index() < left.locals.len() {
                    &left.locals[dst.index()]
                } else {
                    let k = dst.index() - left.locals.len();
                    if x.private.get(k)? != y.private.get(k)? || inputs.len() != dst.index() {
                        break;
                    }
                    &x.private[k]
                };
                if *ty == Ty::Bool {
                    break;
                }
                if dst.index() == inputs.len() {
                    inputs.push(ty.clone());
                }
                start += 1;
            }
            let u = execute(&mut arena, &inputs, left.locals.len(), x, start)?;
            let v = execute(&mut arena, &inputs, right.locals.len(), y, start)?;
            if u != v {
                return None;
            }
        }
    }
    stats.decision_nodes = arena.nodes();
    Some(stats)
}

fn charge(block: &Block, remaining: &mut usize, branches: &mut usize) -> Option<()> {
    *remaining = remaining.checked_sub(block.len())?;
    for stmt in block {
        if let StmtKind::If {
            then_block,
            else_block,
            ..
        } = &stmt.kind
        {
            *branches += 1;
            charge(then_block, remaining, branches)?;
            charge(else_block, remaining, branches)?;
        }
    }
    Some(())
}

#[derive(Default, PartialEq)]
struct Transition {
    // A binding includes the set of inputs on which it was initialized.
    // Each bit is forced to zero off that set.
    writes: BTreeMap<LocalId, (Bit, Word)>,
    returned: Option<(Bit, Word)>,
    overflow: Bit,
    fallthrough: Bit,
}

fn execute(
    b: &mut Bdd,
    inputs: &[Ty],
    external: usize,
    region: &ControlRegion,
    start: usize,
) -> Option<Transition> {
    let mut state = Transition::default();
    state.fallthrough = state.run(b, inputs, &region.body[start..], ONE)?;
    state.writes.retain(|id, _| id.index() < external);
    Some(state)
}

// Each scalar Let can initialize a destination once per path. Return
// paths are disjoint too. Joining never overwrites another path's value.
fn bind(b: &mut Bdd, slot: &mut (Bit, Word), live: Bit, mut value: Word) -> Option<()> {
    if b.and(slot.0, live)? != ZERO || slot.1.bits.len() != value.bits.len() {
        return None;
    }
    for (out, bit) in slot.1.bits.iter_mut().zip(&mut value.bits) {
        let selected = b.and(live, *bit)?;
        *out = b.or(*out, selected)?;
    }
    slot.0 = b.or(slot.0, live)?;
    Some(())
}

fn blank(mut word: Word) -> (Bit, Word) {
    word.bits.fill(ZERO);
    (ZERO, word)
}

impl Transition {
    fn read(&self, b: &mut Bdd, inputs: &[Ty], arg: &Operand, live: Bit) -> Option<Word> {
        match arg {
            Operand::Copy(id) => match self.writes.get(id) {
                Some((mask, value)) if b.and(live, *mask)? == live => Some(value.clone()),
                Some(_) => None,
                None => Word::input(b, *id, inputs.get(id.index())?),
            },
            Operand::Const(c) => Word::constant(c),
            Operand::Move(_) => None,
        }
    }

    fn run(&mut self, b: &mut Bdd, inputs: &[Ty], block: &[Stmt], mut live: Bit) -> Option<Bit> {
        for stmt in block {
            if live == ZERO {
                break;
            }
            match &stmt.kind {
                StmtKind::Let { dst, rv } => {
                    let (word, fault) = expression(b, rv, |b, x| self.read(b, inputs, x, live))?;
                    let stop = b.and(live, fault)?;
                    self.overflow = b.or(self.overflow, stop)?;
                    live = b.xor(live, stop)?;
                    if live != ZERO {
                        let slot = self
                            .writes
                            .entry(*dst)
                            .or_insert_with(|| blank(word.clone()));
                        bind(b, slot, live, word)?;
                    }
                }
                StmtKind::If {
                    cond,
                    then_block,
                    else_block,
                } => {
                    let test = self.read(b, inputs, cond, live)?;
                    let &[bit] = test.bits.as_slice() else {
                        return None;
                    };
                    let yes = b.and(live, bit)?;
                    let no = b.xor(live, yes)?;
                    let a = self.run(b, inputs, then_block, yes)?;
                    let c = self.run(b, inputs, else_block, no)?;
                    live = b.or(a, c)?;
                }
                StmtKind::Return { value: Some(value) } => {
                    let result = self.read(b, inputs, value, live)?;
                    let slot = self.returned.get_or_insert_with(|| blank(result.clone()));
                    bind(b, slot, live, result)?;
                    return Some(ZERO);
                }
                _ => return None,
            }
        }
        Some(live)
    }
}
