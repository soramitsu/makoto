//! Evaluate a source clause on a proposed tuple, using independent entry and final
//! states. This is a bounded search filter. Its answers carry no proof evidence.

use crate::spec_eval::{Env, Evaluator};
use crate::value::Slot;
use crate::{Limits, SpecValue};
use makoto_core::{LocalId, Program, Spec};

/// The program and clause come from validated Core. The entry holds its dense
/// parameter slots. Domain failures and resource stops return `None`.
pub fn evaluate(
    program: &Program, clause: &Spec, entry: &[(LocalId, SpecValue)],
    final_values: &[(LocalId, SpecValue)], result: Option<&SpecValue>,
) -> Option<SpecValue> {
    let mut old = vec![Slot::Uninit; entry.len()];
    for (id, value) in entry { *old.get_mut(id.index())? = Slot::Ghost(value.clone()); }
    let mut current = old.clone();
    for (id, value) in final_values { *current.get_mut(id.index())? = Slot::Ghost(value.clone()); }
    let mut env = Env::new(&current, Some(&old));
    env.result = result;
    let limits = Limits { max_spec_steps: 2048, max_spec_depth: 24, ..Limits::default() };
    Evaluator::new(program, limits).eval(&env, clause).ok()
}
