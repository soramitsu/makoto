//! Lockstep proof for nonidentical executable Core. The scalar model
//! preserves the entire rooted control and effect structure. At each
//! differing region, quantify over every bit of every external operand,
//! without using training examples, invariants or even reachability.
//! Equal live results and overflow conditions preserve the relation at
//! the next statement. This local argument applies on every iteration
//! and at every call depth, including recursive back edges.

use super::bdd::{Bdd, Bit, ZERO};
use super::word::Word;
use crate::{scalar_model, FnId, LocalId, Operand, Program, Rvalue, Ty};
use std::collections::BTreeMap;

#[derive(Default)]
pub(super) struct Stats {
    pub functions: usize,
    pub regions: usize,
    pub symbolic_regions: usize,
    pub decision_nodes: usize,
    pub skeleton_bytes: usize,
}

pub(super) fn prove(p: &Program, left: FnId, right: FnId) -> Option<Stats> {
    let a = scalar_model(p, left)?;
    let b = scalar_model(p, right)?;
    if a.skeleton != b.skeleton || a.functions.len() != b.functions.len() {
        return None;
    }

    let mut stats = Stats {
        functions: a.functions.len(),
        skeleton_bytes: a.skeleton.len(),
        ..Stats::default()
    };
    let mut arena = Bdd::default();
    let mut budget = 4096usize;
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
            budget = budget.checked_sub(x.len() + y.len())?;
            // An identical prefix either faults on both sides or leaves
            // the same bindings. Quantify over those bindings afresh, even
            // private slots. This avoids expanding unrelated wide arithmetic
            // into diagrams just to prove a later changed comparison.
            let common = x.iter().zip(y).take_while(|(a, b)| a == b).count();
            let mut inputs = left.locals.clone();
            for (dst, ty, _) in &x[..common] {
                if dst.index() == inputs.len() {
                    inputs.push(ty.clone());
                } else if inputs.get(dst.index()) != Some(ty) {
                    return None;
                }
            }
            let u = execute(&mut arena, &inputs, &x[common..])?;
            let v = execute(&mut arena, &inputs, &y[common..])?;
            // Requiring equal bits even on paths that overflow is
            // conservative. A failed proof cannot publish a candidate.
            if u != v {
                return None;
            }
        }
    }
    stats.decision_nodes = arena.nodes();
    Some(stats)
}

fn execute(
    b: &mut Bdd,
    locals: &[Ty],
    region: &[(LocalId, Ty, Rvalue)],
) -> Option<(Bit, Vec<(LocalId, Word)>)> {
    let mut defined = BTreeMap::<LocalId, Word>::new();
    let mut results = vec![];
    let mut overflow = ZERO;
    for (dst, _, rv) in region {
        let get = |b: &mut Bdd, arg: &Operand| match arg {
            Operand::Copy(id) => match defined.get(id) {
                Some(word) => Some(word.clone()),
                None => Word::input(b, *id, locals.get(id.index())?),
            },
            Operand::Const(c) => Word::constant(c),
            Operand::Move(_) => None,
        };
        let (word, fault) = expression(b, rv, get)?;
        overflow = b.or(overflow, fault)?;
        if dst.index() < locals.len() {
            results.push((*dst, word.clone()));
        }
        if defined.insert(*dst, word).is_some() {
            return None;
        }
    }
    Some((overflow, results))
}

pub(super) fn expression(
    b: &mut Bdd,
    rv: &Rvalue,
    get: impl Fn(&mut Bdd, &Operand) -> Option<Word>,
) -> Option<(Word, Bit)> {
    Some(match rv {
        Rvalue::Use(x) => (get(b, x)?, ZERO),
        Rvalue::Unary { op, arg } => get(b, arg)?.unary(b, *op)?,
        Rvalue::Binary { op, lhs, rhs } => {
            let x = get(b, lhs)?;
            let y = get(b, rhs)?;
            x.binary(b, *op, y)?
        }
        Rvalue::Cast { arg, to, wrapping } => get(b, arg)?.cast(b, &Ty::Int(*to), *wrapping)?,
        _ => return None,
    })
}
