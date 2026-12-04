//! Select CRC-16/IBM-3740 for the complete eight-step MSB-first byte recurrence.
use crate::executable_identity::executable_identity;
use makoto_core::{FnId, IntTy, ParamMode, Program, Ty};

// Normalized executable body, including the full inner loop, initial state,
// bounds checks and return. Source names and erased proof terms can vary.
const CCITT_FALSE: &str = "sha256:3f54f26322b6ac2cb0a8e4206bf508dc77587de40431859e447e25ff9fb1f262";

pub(crate) fn recognize(program: &Program, id: FnId) -> bool {
    let f = program.func(id);
    let [data, end] = f.params.as_slice() else {
        return false;
    };
    f.ret == Ty::Int(IntTy::U16)
        && data.mode == ParamMode::Ref
        && matches!(&f.locals[data.local.index()].ty, Ty::Slice(t) if **t == Ty::Int(IntTy::U8))
        && end.mode == ParamMode::Value
        && f.locals[end.local.index()].ty == Ty::Int(IntTy::Usize)
        && executable_identity(program, id)
            .is_some_and(|(count, digest)| count == 1 && digest.to_string() == CCITT_FALSE)
}
