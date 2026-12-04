//! Recognize scalar UTF-8 validation and its word-at-a-time implementation.
//!
//! Each identity is the canonical Core digest of a complete executable call graph. Function
//! names, declaration order, source locations and erased proof material do not
//! participate. Inputs cannot supply a digest. A changed constant, operation,
//! branch, bounds check or callee changes the compiler's computed identity.
use crate::executable_identity::executable_identity;
use makoto_core::*;

// These fixed identities come from the reviewed scalar sequence decoder, the
// eight-byte SWAR walker with its lane and equality functions, and the scalar
// decoder that delegates long suffixes to that walker. They are independent
// of the user's source and its claims. Review algorithm changes before
// repinning. The tests exercise all three and mutate every level of the graph.
const SCALAR: &str = "sha256:df0c7642196cdd2cab27d6290cddab7f6edc2c5d8271a72338675cbe6bbfb5e9";
const WORDS: &str = "sha256:84aba9793be142cedc61a024a2d82566eb23e7e159306f3d58a35d0b7401dab0";
const HYBRID: &str = "sha256:f073ad77a562404b0dcc31f185b4491906e77fe0910551611e58457f274a0c15";

pub(crate) fn recognize(program: &Program, id: FnId) -> bool {
    let f = program.func(id);
    let [data, at, end] = f.params.as_slice() else {
        return false;
    };
    let ty = |p: &Param| &f.locals[p.local.index()].ty;
    if f.ret != Ty::Bool
        || data.mode != ParamMode::Ref
        || !matches!(ty(data), Ty::Slice(t) if **t == Ty::Int(IntTy::U8))
        || [at, end]
            .iter()
            .any(|p| p.mode != ParamMode::Value || *ty(p) != Ty::Int(IntTy::Usize))
    {
        return false;
    }

    // Reject other slice predicates cheaply. The scalar and hybrid functions
    // start with a range check. The word walker starts at its second parameter.
    let first = f
        .body
        .iter()
        .flatten()
        .find(|s| !matches!(s.kind, StmtKind::Ghost(_)));
    let Some(StmtKind::Let { rv, .. }) = first.map(|s| &s.kind) else {
        return false;
    };
    if !matches!(rv, Rvalue::Len(place) if *place == Place::local(data.local))
        && !matches!(rv, Rvalue::Use(Operand::Copy(local)) if *local == at.local)
    {
        return false;
    }
    let Some((functions, identity)) = executable_identity(program, id) else {
        return false;
    };
    let expected = match functions {
        1 => SCALAR,
        3 => WORDS,
        4 => HYBRID,
        _ => return false,
    };
    identity.to_string() == expected
}
