//! Recognize the word-state, byte-block SHA-256 compression transition.
mod normalize;

use normalize::identity;
use makoto_core::{Arg, Callee, FnId, IntTy, LocalId, ParamMode, Program, Stmt, StmtKind, Ty};

// Normalized identities of the complete executable graph. Compression and
// the rotate-right helper are from makoto-sha2 at
// 234a3df94e6e5c6847dd31d8932a5b32ef29827a, including all 64 constants.
const COMPRESS: &str = "sha256:ce593549dfd5ccfa2150b16fbb1c90fb860c72c79ffc7aef45cd559d093df5e4";

pub(crate) fn recognize(program: &Program, id: FnId) -> bool {
    let f = program.func(id);
    let [state, block] = f.params.as_slice() else { return false };
    f.ret == Ty::Unit
        && state.mode == ParamMode::RefMut
        && block.mode == ParamMode::Ref
        && matches!(&f.locals[state.local.index()].ty, Ty::Array(t, 8) if **t == Ty::Int(IntTy::U32))
        && matches!(&f.locals[block.local.index()].ty, Ty::Array(t, 64) if **t == Ty::Int(IntTy::U8))
        && identity(program, id)
            .is_some_and(|(count, digest)| count == 2 && digest.to_string() == COMPRESS)
}

// The big-endian word encoder followed by the same complete compression.
const COMPRESS_WORDS: &str =
    "sha256:bb512975436c21ce4a4fdfb64a3b4a1c46b117b1d48607727824f2ae4e07626f";

pub(crate) fn recognize_words(program: &Program, id: FnId) -> bool {
    let f = program.func(id);
    let [state, block] = f.params.as_slice() else { return false };
    f.ret == Ty::Unit && state.mode == ParamMode::RefMut && block.mode == ParamMode::Ref
        && matches!(&f.locals[state.local.index()].ty, Ty::Array(t, 8) if **t == Ty::Int(IntTy::U32))
        && matches!(&f.locals[block.local.index()].ty, Ty::Array(t, 16) if **t == Ty::Int(IntTy::U32))
        && identity(program, id)
            .is_some_and(|(count, digest)| count == 3 && digest.to_string() == COMPRESS_WORDS)
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Block {
    Bytes,
    Words,
}

pub(crate) fn block(program: &Program, id: FnId) -> Option<Block> {
    if recognize(program, id) {
        Some(Block::Bytes)
    } else if recognize_words(program, id) {
        Some(Block::Words)
    } else {
        None
    }
}

fn block_call(stmt: &Stmt) -> Option<(FnId, LocalId, LocalId)> {
    let StmtKind::Call { dst: None, callee: Callee::Fn(id), args, .. } = &stmt.kind else { return None };
    let [Arg::Mut(state), Arg::Shared(block)] = args.as_slice() else { return None };
    (state.proj.is_empty() && block.proj.is_empty()).then_some((*id, state.local, block.local))
}

/// Pair only adjacent complete operations. Identical read-only blocks are fine.
/// Identical state roots are a real dependency; C handles dynamic aliasing for
/// borrowed arguments with different roots.
pub(crate) fn adjacent_pair(
    callees: &[Option<Block>],
    first: &Stmt,
    second: &Stmt,
) -> Option<(Block, [LocalId; 4])> {
    let (a, left, first_block) = block_call(first)?;
    let (b, right, second_block) = block_call(second)?;
    let kind = callees[a.index()]?;
    (callees[b.index()] == Some(kind) && left != right)
        .then_some((kind, [left, first_block, right, second_block]))
}

// Prefix compression returns the working state without feed-forward and
// writes only W[16..count]. The identity includes the full schedule, round
// function, rotation helper and constants, independent of source names.
const PREFIX: &str = "sha256:b8d6a9ff33148501eca629e5c546ea7d8178d4b64eeb9014d5649857753bd2c3";

pub(crate) fn recognize_prefix(program: &Program, id: FnId) -> bool {
    let f = program.func(id);
    let [state, schedule, count] = f.params.as_slice() else { return false };
    state.mode == ParamMode::Ref && schedule.mode == ParamMode::RefMut
        && count.mode == ParamMode::Value
        && f.locals[count.local.index()].ty == Ty::Int(IntTy::Usize)
        && f.locals[state.local.index()].ty == f.ret
        && matches!(&f.ret, Ty::Array(t, 8) if **t == Ty::Int(IntTy::U32))
        && matches!(&f.locals[schedule.local.index()].ty, Ty::Array(t, 64) if **t == Ty::Int(IntTy::U32))
        && identity(program, id)
            .is_some_and(|(count, digest)| count == 2 && digest.to_string() == PREFIX)
}

#[cfg(test)]
#[test]
fn identities_bind_normalization_to_the_reviewed_implementations() {
    use crate::emission_tests::{function, program};
    use crate::executable_identity::executable_identity;
    let p = program(concat!(
        include_str!("../../kamotsu/tests/fixtures/sha256_block.mkt"),
        "\n",
        include_str!("../../kamotsu/tests/fixtures/sha256_word_pair.mkt"),
        "\n",
        include_str!("../../kamotsu/tests/fixtures/sha256_prefix.mkt"),
        "\nfn main() {}"
    ));
    for (name, count, original, normalized) in [
        ("compress", 2, "sha256:860e7c710e43b22b754072a2bcac6ac1c622bec31ab7db6c38cb9a726c652586", COMPRESS),
        ("compress_words", 3, "sha256:8be9d35bb3a7ff471e17b6accf19f4b5272300326acb9e5b416bc5d3f4464e37", COMPRESS_WORDS),
        ("compress_prefix", 2, "sha256:f735c84ccf7a6c9d12a5fc56219fee55bea95940555c3d8c25fcecd90073001b", PREFIX),
    ] {
        let id = function(&p, name);
        let (n, raw) = executable_identity(&p, id).unwrap();
        assert_eq!(n, count);
        assert_eq!(raw.to_string(), original);
        let (n, digest) = identity(&p, id).unwrap();
        assert_eq!(n, count);
        assert_eq!(digest.to_string(), normalized, "{name}");
    }
}
