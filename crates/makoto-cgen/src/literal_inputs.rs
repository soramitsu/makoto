//! Resolve unsigned integer constants and short chains of immutable local copies.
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

    pub(crate) fn literal(&self, op: &Operand) -> Option<u64> {
        let mut value = op;
        for _ in 0..=MAX_ALIAS_DEPTH {
            match value {
                Operand::Const(c) => return c.as_int()?.0.try_into().ok(),
                Operand::Copy(id) => {
                    if id.index() < self.func.params.len() || self.func.locals[id.index()].mutable {
                        return None;
                    }
                    let defs = self
                        .defs
                        .get_or_init(|| immutable_producers(self.func, self.body));
                    let Some(Rvalue::Use(next)) = defs.get(id)? else {
                        return None;
                    };
                    value = next;
                }
                _ => return None,
            }
        }
        None
    }
}
