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
    env.result = result.map(crate::spec_eval::ResultValue::Specification);
    let limits = Limits { max_spec_steps: 2048, max_spec_depth: 24, ..Limits::default() };
    Evaluator::new(program, limits).eval(&env, clause).ok()
}

#[cfg(test)]
mod tests {
    use super::*;
    use makoto_validate::{build::find_fn, samples};

    #[test]
    fn transfer_postcondition_distinguishes_current_old_and_missing_slots() {
        let p = samples::transfer();
        let f = p.func(find_fn(&p, "main", "transfer").unwrap());
        let from = f.params[0].local;
        let to = f.params[1].local;
        let amount = f.params[2].local;
        // Supply the dense entry out of order. The final tuple omits the
        // unchanged amount and updates both mutable parameters.
        let entry = [(to, SpecValue::int(20)), (amount, SpecValue::int(6)), (from, SpecValue::int(10))];
        let result = SpecValue::Bool(true);
        let post = &f.ensures[0].prop;
        let final_values = [(to, SpecValue::int(26)), (from, SpecValue::int(4))];
        assert_eq!(evaluate(&p, post, &entry, &final_values, Some(&result)), Some(SpecValue::Bool(true)));
        assert_eq!(evaluate(&p, post, &entry, &final_values[..1], Some(&result)), Some(SpecValue::Bool(false)));
        // Without result, the implication still holds when its consequent is
        // true. If the transfer did not take place, its truth depends on result.
        assert_eq!(evaluate(&p, post, &entry, &final_values, None), Some(SpecValue::Bool(true)));
        assert_eq!(evaluate(&p, post, &entry, &final_values[..1], None), None);
        let outside = [(LocalId(3), SpecValue::int(0))];
        assert_eq!(evaluate(&p, post, &entry, &outside, Some(&result)), None);
        assert_eq!(evaluate(&p, post, &entry[..2], &[], Some(&result)), None);
    }

    #[test]
    fn a_candidate_search_can_find_an_early_counterexample_without_deciding_the_whole_range() {
        let p = samples::binary_search();
        let f = p.func(find_fn(&p, "main", "binary_search").unwrap());
        let search = |data, target| {
            let entry = [(f.params[0].local, data), (f.params[1].local, SpecValue::int(target))];
            evaluate(&p, &f.ensures[0].prop, &entry, &[], Some(&SpecValue::Option(None)))
        };
        // The None postcondition says the target is absent. A complete empty
        // range, an early occurrence, and exhausted evaluation are distinct.
        assert_eq!(search(SpecValue::seq(vec![]), 1), Some(SpecValue::Bool(true)));
        let many_zeros = SpecValue::seq(vec![SpecValue::int(0); 4096]);
        assert_eq!(search(many_zeros.clone(), 0), Some(SpecValue::Bool(false)));
        assert_eq!(search(many_zeros, 1), None);
    }
}
