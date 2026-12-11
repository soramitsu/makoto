//! Hooks for drop elaboration and linearity (plan lane L4). Lane L2 lands these as stubs:
//! each is called from one line of executable lowering, and L4 replaces the body.

use crate::body::ItemCx;
use makoto_base::Span;

/// Called just before a `Return` that lowering inserts on an early exit (`?`): the place to
/// emit `Drop` for the affine locals still owned on this path. Stub: emits nothing.
pub(crate) fn before_return(_cx: &mut ItemCx, _span: Span) {}

/// Called when a `break` or `continue` leaves the scopes of the loop body it exits. Stub:
/// emits nothing.
pub(crate) fn before_loop_exit(_cx: &mut ItemCx, _span: Span) {}
