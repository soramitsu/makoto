//! Resolve unsigned integer constants and bounds through immutable local copies.
use crate::predicate_reuse::{immutable_producers, Producers};
use makoto_core::*;
use std::cell::OnceCell;

const MAX_ALIAS_DEPTH: usize = 32;

/// Direct literals need no extra pass. Index the function's single,
/// immutable definitions only when a copied local must be resolved.
pub(crate) struct LiteralInputs<'a> {
    func: &'a Func,
    body: &'a Block,
    defs: OnceCell<Producers<'a>>,
}

impl<'a> LiteralInputs<'a> {
    pub(crate) fn new(func: &'a Func, body: &'a Block) -> Self {
        Self {
            func,
            body,
            defs: OnceCell::new(),
        }
    }

    fn producer(&self, id: LocalId) -> Option<&'a Rvalue> {
        let local = self.func.locals.get(id.index())?;
        if id.index() < self.func.params.len() || local.mutable || local.ghost {
            return None;
        }
        let defs = self
            .defs
            .get_or_init(|| immutable_producers(self.func, self.body));
        *defs.get(&id)?
    }

    pub(crate) fn literal(&self, op: &Operand) -> Option<u64> {
        let mut value = op;
        for _ in 0..=MAX_ALIAS_DEPTH {
            match value {
                Operand::Const(c) => return c.as_int()?.0.try_into().ok(),
                Operand::Copy(id) => {
                    let Rvalue::Use(next) = self.producer(*id)? else {
                        return None;
                    };
                    value = next;
                }
                _ => return None,
            }
        }
        None
    }

    // Bound the work across both sides of every sum or mask. A depth
    // bound alone could revisit a shared subexpression exponentially.
    pub(crate) fn index_bound(&self, index: &Operand) -> Option<u64> {
        let mut remaining = 2 * (MAX_ALIAS_DEPTH + 1);
        self.upper_bound(index, &mut remaining)
    }

    // Inclusive upper bounds on unsigned indices. Keep every original
    // computation, including overflow and division faults, at its own site.
    fn upper_bound(&self, value: &Operand, remaining: &mut usize) -> Option<u64> {
        let Operand::Copy(id) = value else {
            return self.literal(value);
        };
        *remaining = remaining.checked_sub(1)?;
        if self.func.locals.get(id.index())?.ty != Ty::Int(IntTy::Usize) {
            return None;
        }
        match self.producer(*id)? {
            Rvalue::Use(next) => self.upper_bound(next, remaining),
            // AND cannot exceed either operand. One known bound suffices.
            Rvalue::Binary {
                op: BinOp::BitAnd,
                lhs,
                rhs,
            } => self
                .upper_bound(lhs, remaining)
                .into_iter()
                .chain(self.upper_bound(rhs, remaining))
                .min(),
            Rvalue::Binary {
                op: BinOp::Rem,
                lhs,
                rhs,
            } => {
                let max = self.literal(rhs)?.checked_sub(1)?;
                Some(self.upper_bound(lhs, remaining).map_or(max, |n| n.min(max)))
            }
            // Only propagate a sum proved to fit, even for wrapping add.
            Rvalue::Binary {
                op: BinOp::Add | BinOp::AddWrap,
                lhs,
                rhs,
            } => self
                .upper_bound(lhs, remaining)?
                .checked_add(self.upper_bound(rhs, remaining)?),
            _ => None,
        }
    }
}
