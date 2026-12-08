//! Recognize the word-state, byte-block SHA-256 compression transition.
use crate::executable_identity::executable_identity;
use makoto_core::{Arg, Callee, FnId, IntTy, LocalId, ParamMode, Program, Stmt, StmtKind, Ty};

// The complete compression and rotate-right helper from makoto-sha2 at
// 234a3df94e6e5c6847dd31d8932a5b32ef29827a, including all 64 constants.
const COMPRESS: &str = "sha256:860e7c710e43b22b754072a2bcac6ac1c622bec31ab7db6c38cb9a726c652586";

pub(crate) fn recognize(program: &Program, id: FnId) -> bool {
    let f = program.func(id);
    let [state, block] = f.params.as_slice() else { return false };
    f.ret == Ty::Unit
        && state.mode == ParamMode::RefMut
        && block.mode == ParamMode::Ref
        && matches!(&f.locals[state.local.index()].ty, Ty::Array(t, 8) if **t == Ty::Int(IntTy::U32))
        && matches!(&f.locals[block.local.index()].ty, Ty::Array(t, 64) if **t == Ty::Int(IntTy::U8))
        && executable_identity(program, id)
            .is_some_and(|(count, digest)| count == 2 && digest.to_string() == COMPRESS)
}

// The big-endian word encoder followed by the same complete compression.
const COMPRESS_WORDS: &str =
    "sha256:8be9d35bb3a7ff471e17b6accf19f4b5272300326acb9e5b416bc5d3f4464e37";

pub(crate) fn recognize_words(program: &Program, id: FnId) -> bool {
    let f = program.func(id);
    let [state, block] = f.params.as_slice() else { return false };
    f.ret == Ty::Unit && state.mode == ParamMode::RefMut && block.mode == ParamMode::Ref
        && matches!(&f.locals[state.local.index()].ty, Ty::Array(t, 8) if **t == Ty::Int(IntTy::U32))
        && matches!(&f.locals[block.local.index()].ty, Ty::Array(t, 16) if **t == Ty::Int(IntTy::U32))
        && executable_identity(program, id)
            .is_some_and(|(count, digest)| count == 3 && digest.to_string() == COMPRESS_WORDS)
}

fn word_call(stmt: &Stmt) -> Option<(FnId, LocalId, LocalId)> {
    let StmtKind::Call { dst: None, callee: Callee::Fn(id), args, .. } = &stmt.kind else { return None };
    let [Arg::Mut(state), Arg::Shared(block)] = args.as_slice() else { return None };
    (state.proj.is_empty() && block.proj.is_empty()).then_some((*id, state.local, block.local))
}

/// Pair only adjacent complete operations. Identical read-only blocks are fine.
/// Identical state roots are a real dependency; C handles dynamic aliasing for
/// borrowed arguments with different roots.
pub(crate) fn adjacent_pair(callees: &[bool], first: &Stmt, second: &Stmt) -> Option<[LocalId; 4]> {
    let (a, left, first_block) = word_call(first)?;
    let (b, right, second_block) = word_call(second)?;
    (callees[a.index()] && callees[b.index()] && left != right)
        .then_some([left, first_block, right, second_block])
}
