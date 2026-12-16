//! Discharge exactly the checked range theorem, never the separate
//! precondition, domain, termination, or application obligations.
use super::R;
use ukehi::{term::Term, DefinitionBodies, Goal};

pub(super) fn prepare(goal: &Goal, definitions: &DefinitionBodies) -> R<Goal> {
    if !definitions.structural_result(goal) {
        return Err("no structural well-formedness derivation".into());
    }
    Ok(Goal {
        binders: vec![],
        hyps: vec![],
        claim: Term::True,
    })
}
