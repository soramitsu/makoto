//! [0.2] The goal preparation of `makoto-linear/4` (A3 §5). This commit adds the profile
//! identity only: the preparation is the identity until its rules land.
use ukehi::{DefinitionBodies, Goal};

pub(super) type R<T> = Result<T, String>;

/// The prepared goal. Replay regenerates it from the original goal; evidence never
/// supplies a prepared term.
pub(super) fn prepare(goal: &Goal, _definitions: &DefinitionBodies) -> R<Goal> {
    Ok(goal.clone())
}
