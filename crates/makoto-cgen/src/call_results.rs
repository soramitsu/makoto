//! Forward a scalar call result into its immediately following local binding.
use crate::walk::{inputs, walk};
use makoto_core::*;

#[derive(Default)]
pub(crate) struct CallResults(Vec<Option<LocalId>>);

impl CallResults {
    pub(crate) fn target(&self, id: LocalId) -> Option<LocalId> {
        self.0.get(id.index()).copied().flatten()
    }

    pub(crate) fn analyze(f: &Func, body: &Block) -> Self {
        let mut candidates = Vec::new();
        walk(body, &mut |stmt, rest| {
            if let StmtKind::Call {
                dst: Some(result), ..
            } = &stmt.kind
            {
                if let Some(StmtKind::Let {
                    dst,
                    rv: Rvalue::Use(Operand::Copy(src)),
                }) = rest.first().map(|s| &s.kind)
                {
                    if result == src && matches!(f.locals[dst.index()].ty, Ty::Int(_) | Ty::Bool) {
                        candidates.push((*result, *dst));
                    }
                }
            }
            Some(())
        });
        if candidates.is_empty() {
            return Self::default();
        }

        // Validation gives the immutable call temporary exactly one producer.
        // Count all executable uses, including place and loan roots in other blocks.
        let mut uses = vec![0u8; f.locals.len()];
        walk(body, &mut |stmt, _| {
            inputs(stmt, |id, _| {
                uses[id.index()] = uses[id.index()].saturating_add(1);
            });
            Some(())
        });
        let mut targets = vec![None; f.locals.len()];
        for (result, dst) in candidates {
            if uses[result.index()] == 1 {
                targets[result.index()] = Some(dst);
            }
        }
        Self(targets)
    }
}
