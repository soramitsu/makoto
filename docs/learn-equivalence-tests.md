# Learn equivalence test coverage

The Rust paths and test names in this map are historical identifiers.

The first test checks the generated Lean source directly. The other 23
entries cover the Core equivalence engine. OPEN means a Makoto replacement
still needs to exercise the specified behavior. The [command](learn-command-tests.md),
[package](learn-package-tests.md) and [library](learn-library-tests.md)
maps cover the other Learn suites.

## `crates/kamotsu/tests/lean_full_state.rs`

- `kernel_rejects_a_changed_writeback_after_generation` → [Makoto generator and pinned Lean check](../toolchain/learn/equivalence/check.sh) — accept the guard and nested comparisons, then reject a change to the right final mutable byte alone.

Run from the repository root with the self-hosted seed, the Makoto front
end and Lean 4.30.0 installed under `ELAN_HOME` or `~/.elan`.

```sh
sh toolchain/learn/equivalence/check.sh target/toolchain/makoto-seed target/toolchain/makotoc
SANITIZE=1 sh toolchain/learn/equivalence/check.sh target/toolchain/makoto-checked target/toolchain/makotoc
```

The [Core reader](../toolchain/learn/equivalence/shape.mkt) takes the
canonical output of `makotoc emit-core`. It recognizes two bounded
unsigned-byte loop forms. The [guard](../toolchain/learn/equivalence/guard/src/main.mkt)
can update a mutable argument even when it stops the loop. The
[nested case](../toolchain/learn/equivalence/nested/src/main.mkt) writes
two record fields, preserves the third and may return early after a
second helper updates the count. Both sides must have the same operations
and inner trip counts. The outer comparisons are read independently.

The [generator](../toolchain/learn/equivalence/theorem.mkt) quantifies over
total helper functions of the call number and arguments. The proof
establishes successful termination and equality of the call count,
return and all mutable outputs for those models. The script changes
only the right writeback after generation and requires Lean to leave
`s + 1 = s` unproved. Generation produces no package certificate.
The general symbolic safety checks, alignment search, helper call
closure and release replay remain separate work.

## Decision diagrams and checked arithmetic

Run the [diagram tests](../toolchain/learn/equivalence/diagram.mkt) with
the same seed as the generation check.

```sh
sh toolchain/learn/equivalence/diagram-check.sh target/toolchain/makoto-seed
SANITIZE=1 sh toolchain/learn/equivalence/diagram-check.sh target/toolchain/makoto-checked
```

The [diagram arena](../toolchain/learn/equivalence/bdd.mkt) bounds nodes
and applications independently. The [projection tests](../toolchain/learn/equivalence/bdd_tests.mkt)
compare universal and existential elimination against all 256 Boolean
functions of three bits. The [word implementation](../toolchain/learn/equivalence/word.mkt)
represents faults separately from result bits. The general Core scalar,
control-flow and semantic checkers still use their Rust implementations.

## `crates/makoto-core/src/equivalence/bdd.rs`

- `apply_traverses_both_branches_without_a_host_stack_limit` → `bdd_tests.mkt` — exercise deep conjunction and disjunction on both branches without recursive host traversal.
- `exhausted_node_budget_never_creates_an_answer` → `bdd_tests.mkt` — exhaust the diagram arena and require allocation failure to propagate.
- `entry_witness_rejects_improvements_depending_on_an_opaque_answer` → `bdd_tests.mkt` — rule out witnesses that work for only one helper reply.
- `entry_witness_intersects_interleaved_helper_branches` → `bdd_tests.mkt` — intersect the interleaved helper alternatives and recover the same entry bits.
- `entry_witness_distinguishes_all_zero_inputs_from_no_witness` → `bdd_tests.mkt` — distinguish an empty assignment from an impossible formula.
- `entry_witness_walks_deep_diagrams_and_honors_node_limits` → `bdd_tests.mkt` — extract witnesses iteratively and stop when the diagram budget runs out.

## Lean values and projections

Run the [value checks](../toolchain/learn/equivalence/lean-values-check.sh) with
the same pinned Lean and front end as the writeback check.

```sh
sh toolchain/learn/equivalence/lean-values-check.sh target/toolchain/makoto-seed target/toolchain/makotoc
SANITIZE=1 sh toolchain/learn/equivalence/lean-values-check.sh target/toolchain/makoto-checked target/toolchain/makotoc
```

The [type and literal printer](../toolchain/learn/equivalence/lean_terms.mkt)
parses numeric text, limits recursive type expansion and counts repeated
cells against the same budget. The [expression printer](../toolchain/learn/equivalence/lean_expr.mkt)
uses products through 16 cells and length-indexed vectors above that.
The [place reader and writer](../toolchain/learn/equivalence/lean_places.mkt)
rebuild the enclosing records, arrays and active variant payloads.

[Term tests](../toolchain/learn/equivalence/lean_term_tests.mkt) and
[array tests](../toolchain/learn/equivalence/lean_arrays.mkt) check exact
spelling and refusals. A [separate test](../toolchain/learn/equivalence/lean_values.mkt)
reads checked Core for a field copy, an overflow guard and a 129-cell
vector. Lean checks three equalities against independent expressions.
The first two use no axioms. The third uses only `propext`, required by
Lean 4.30.0’s `Vector.setIfInBounds`. Reversing the arguments to the
fixture’s swap must break the field equality. These checks assume the
caller has validated Core and the access bounds. They do not discharge
package obligations or produce release evidence.

The [byte loop fixtures](../toolchain/learn/equivalence/countdown/src/main.mkt)
exercise [state layout](../toolchain/learn/equivalence/lean_layout.mkt) and
[ranking](../toolchain/learn/equivalence/lean_rank.mkt). The
[comparison generator](../toolchain/learn/equivalence/lean_countdown.mkt)
compares each checked loop with itself. The pinned kernel checks progress
on every byte and proves existence of a common final state by induction.
The check allows exactly `propext`, `Classical.choice` and `Quot.sound`.
A constant rank must break progress. A two-unit step is outside the
fixture format and must be refused before generation.

## `crates/makoto-core/src/equivalence/lean/tests.rs`

- `paired_induction_keeps_guard_direction_and_mutable_answer` → OPEN — check the paired induction report and refusals for changed guards and final state.
- `distinct_iteration_widths_require_a_history_and_residual_loops` → OPEN — check alignment evidence, call history and residual loops across unequal step counts.
- `deadlines_count_the_last_guard_and_costs_compare_every_backedge` → OPEN — compare each backedge and charge the final guard in deadline proofs.
- `nested_nonlocal_jumps_skip_the_remaining_body_and_rebind_state` → OPEN — exercise nonlocal loop transfers, rebound state and the induction depth report.
- `projected_calls_share_prestate_and_rebuild_only_the_selected_cell` → OPEN — compare projected arguments against one prestate, rebuild the chosen cell and check path counts.
- `exact_resource_bounds_charge_the_reached_helper_and_fail_closed` → OPEN — charge helpers by reachability and refuse missing or insufficient cost evidence.
- `rebuilding_a_nested_option_preserves_only_active_variant_payloads` → OPEN — preserve the active payload when writing a nested option.
- `signed_decreases_uses_lifted_math_and_unsigned_ne_uses_the_direction` → `lean_rank.mkt` and `lean-values-check.sh` check the lifted signed measure, both unsigned directions, the pending report, proposition and axiom query.
- `long_array_literals_and_dynamic_indices_keep_the_exact_length` → `lean_arrays.mkt` — preserve array length for long literals and dynamic access.

## `crates/makoto-core/src/equivalence/lean/values.rs`

- `literal_bits_are_canonical_and_source_text_is_never_spliced` → `lean_term_tests.mkt` — emit checked bit widths and canonical signed values, rejecting malformed literal text.
- `empty_singleton_and_right_nested_products_have_matching_projections` → `lean_term_tests.mkt` — check tuple types, terms and projections for all three layouts.
- `tags_keep_even_identical_empty_payloads_distinct` → `lean_term_tests.mkt` — distinguish variant tags when their payloads are empty and identical.

## Helper contracts

Run the [contract checks](../toolchain/learn/equivalence/contract-check.sh)
with a self-hosted compiler and the Makoto front end.

```sh
sh toolchain/learn/equivalence/contract-check.sh target/toolchain/makoto-seed target/toolchain/makotoc
SANITIZE=1 sh toolchain/learn/equivalence/contract-check.sh target/toolchain/makoto-checked target/toolchain/makotoc
```

The [independent tests](../toolchain/learn/equivalence/contract_tests.mkt)
build an interface with no implementation. The [call tests](../toolchain/learn/equivalence/contract_check.mkt)
also read canonical Core emitted for [two helpers](../toolchain/learn/equivalence/helpers/src/main.mkt).
They check a swap of two fields on one record, an untouched sibling and
both outputs of a guarded increment for all 256 byte inputs.

The [summary reader](../toolchain/learn/equivalence/contracts.mkt) uses
unconditional equations and the caller’s original guard. The
[call adapter](../toolchain/learn/equivalence/contract_calls.mkt) stages
all stores and records the [interface digest](../toolchain/learn/equivalence/contract_id.mkt)
only on success. Missing equations leave the call pending for the
caller’s opaque comparison. These tests assume checked, canonical Core.
A package comparison still needs to discharge helper obligations, check
purity and termination, account for costs and replay the evidence.

## `crates/makoto-core/src/equivalence/semantic/contracts.rs`

- `summaries_use_old_state_and_resolve_dependencies_in_either_order` → `contract_tests.mkt` — derive dependent postconditions in both orders using the original arguments.
- `neither_conditional_nor_circular_equations_complete_a_contract` → `contract_tests.mkt` — leave conditional, circular and incomplete summaries unresolved.
- `preconditions_must_hold_over_the_whole_guard` → `contract_tests.mkt` — check guard-wide implication and contract identity under edits.
- `math_overflow_cannot_become_machine_wrapping` → `contract_tests.mkt` — refuse a mathematical result that exceeds the output type.

## `crates/makoto-core/src/equivalence/tests.rs`

- `checked_byte_operators_match_the_entire_signed_and_unsigned_domains` → [word tests](../toolchain/learn/equivalence/word_tests.mkt) — compare values and arithmetic faults for every signed and unsigned byte pair.
