//! Executable identity modulo private Boolean temporaries and terminal arm
//! polarity. In particular, no return-value projection erases a mutable loan.
use super::{encode, model, Ids, Slots};
use crate::{pure_call_closure, Block, FnId, LocalId, Operand, Program, Rvalue, StmtKind, UnOp};

pub struct StateModel {
    pub bytes: Vec<u8>,
    pub functions: usize,
    pub inverted_guards: usize,
}

/// For validated Core with matching signatures, equal bytes imply equal
/// executable transitions, including writes to all mutable arguments. Keep
/// the whole rooted closure. Only the entry's local numbering and terminal
/// Boolean guards are normalized. Does not itself establish totality.
pub fn state_model(p: &Program, root: FnId) -> Option<StateModel> {
    if !pure_call_closure(p, root) {
        return None;
    }
    let mut m = model(p, root, "makoto.state-model.v1")?;
    let mut ids = Ids::preserving(&m)?;
    let f = m.fns.first_mut()?;
    let mut removed = vec![false; f.locals.len()];
    normalize(&mut f.body, &mut removed)?;

    // A deleted temporary must not be a parameter or occur anywhere else,
    // including in places, indices, bindings or call arguments. Disable its
    // slot so the same complete visitor used for encoding checks this fact.
    let mut trace = Slots(
        (0..u32::try_from(f.locals.len()).ok()?)
            .map(|i| (!removed[i as usize]).then_some(LocalId(i)))
            .collect(),
        Some(Default::default()),
    );
    for param in &mut f.params {
        trace.local(&mut param.local)?;
    }
    ids.block(&mut trace, &mut f.body)?;

    // Alpha-rename by first mention after the arm exchange. Visit parameters
    // first in signature order so distinct arguments can never trade places.
    let mut slots = Slots(vec![None; f.locals.len()], None);
    let mut locals = Vec::new();
    for old in trace.1? {
        let slot = slots.0.get_mut(old.index())?;
        if slot.is_none() {
            *slot = Some(LocalId(u32::try_from(locals.len()).ok()?));
            locals.push(f.locals.get(old.index())?.clone());
        }
    }
    for param in &mut f.params {
        slots.local(&mut param.local)?;
    }
    ids.block(&mut slots, &mut f.body)?;
    f.locals = locals;
    Some(StateModel {
        functions: m.fns.len(),
        inverted_guards: removed.iter().filter(|&&gone| gone).count(),
        bytes: encode(m)?,
    })
}

// At most one terminal pair per block. Neither side can fall through into
// the other. The only eliminated evaluation is a non-faulting Boolean NOT
// of a copy immediately before the condition. Nothing crosses a call.
fn normalize(block: &mut Block, removed: &mut [bool]) -> Option<()> {
    let mut last_if = None;
    for (i, stmt) in block.iter_mut().enumerate() {
        if let StmtKind::If {
            then_block,
            else_block,
            ..
        } = &mut stmt.kind
        {
            normalize(then_block, removed)?;
            normalize(else_block, removed)?;
            last_if = Some(i);
        }
    }
    let Some(i) = last_if.filter(|&i| i > 0) else {
        return Some(());
    };
    let StmtKind::Let {
        dst,
        rv:
            Rvalue::Unary {
                op: UnOp::Not,
                arg: Operand::Copy(input),
            },
    } = block[i - 1].kind
    else {
        return Some(());
    };
    let (prefix, tail) = block.split_at_mut(i + 1);
    let StmtKind::If {
        cond,
        then_block,
        else_block,
    } = &mut prefix[i].kind
    else {
        return None;
    };
    if *cond != Operand::Copy(dst)
        || !else_block.is_empty()
        || !terminal(then_block)
        || !terminal(tail)
    {
        return Some(());
    }
    if std::mem::replace(removed.get_mut(dst.index())?, true) {
        return None;
    }
    *cond = Operand::Copy(input);
    let tail = block.split_off(i + 1);
    let StmtKind::If { then_block, .. } = &mut block[i].kind else {
        return None;
    };
    let old_then = std::mem::replace(then_block, tail);
    block.remove(i - 1);
    block.extend(old_then);
    Some(())
}

fn terminal(block: &[crate::Stmt]) -> bool {
    let Some((last, before)) = block.split_last() else {
        return false;
    };
    matches!(last.kind, StmtKind::Return { .. })
        && before.iter().all(|s| {
            matches!(
                s.kind,
                StmtKind::Let { .. } | StmtKind::Assign { .. } | StmtKind::Call { .. }
            )
        })
}
