//! Hooks for generics and traits (plan lane L3). Lane L2 lands these as stubs: each is
//! called from one line of executable lowering, and L3 replaces the body.

use crate::env::Env;
use makoto_core::{FnId, Ty};

/// The `from` function of `impl From<from> for to`, if the linked program has one other than
/// the reflexive impl (which the caller handles: `?` with equal error types needs no call).
/// Stub: no trait table yet, so no impl.
pub(crate) fn from_impl(_env: &mut Env, _from: &Ty, _to: &Ty) -> Option<FnId> {
    None
}
