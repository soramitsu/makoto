# Learn equivalence test coverage

The Rust paths and test names in this map are historical identifiers.

The first test checks the generated Lean source directly. The other 23
entries cover the Core equivalence engine. All 24 now have Makoto checks.
The [command](learn-command-tests.md),
[package](learn-package-tests.md) and [library](learn-library-tests.md)
maps cover the other Learn suites.
The [earlier test index](learn-earlier-tests.md) also accounts for the other 12 full-state Lean cases from `ba7a73b93`.

## Replaying the independent comparison archives

The readers link the comparison functions used by Makoto Kamotsu. The Core
programs and expected results come from the archives recorded at `776a4a1c0`.
Build the comparison engine and its unit tests once from the repository
root. Keep `work` and `seed` set in the same shell for the checks below.

```sh
seed="$PWD/target/toolchain/makoto-seed"
work=$(mktemp -d)
sh toolchain/learn/compare_command/build.sh "$seed" "$work/tools"
sh toolchain/learn/equivalence/recordings/check.sh "$seed"
sh toolchain/learn/equivalence/model_recordings/check.sh "$seed"
sh toolchain/learn/equivalence/lean_recordings/check.sh "$seed" "$work/tools/engine"
```

- [Certificate and refusal replay](../toolchain/learn/equivalence/recordings/check.sh)
  matched 2,926 certificates and 9,873 refusals byte for byte across 566
  Core programs. The 12,799 requests include 2,632 refinements. Three
  strict witnesses also have explicit checks for `2^63` and `2^64 − 1`.
  Previously these inputs became `null` when the report reader tried
  to fit them into a signed 64-bit integer.
- [Contract replay](../toolchain/learn/equivalence/model_recordings/check.sh)
  matched 90 digests and 271 model comparisons. Two changed Core programs
  exercise the negative checks.
- [Lean source replay](../toolchain/learn/equivalence/lean_recordings/check.sh)
  matched 212 text digests, 63 expectations, eight plans and eight refusal
  messages. The reader rejected all six negative controls.

For [independent kernel replay](../toolchain/learn/equivalence/lean_recordings/kernel.sh),
use the arm64 macOS distribution of Lean 4.30.0. The [checker](../toolchain/lean/ln_toolchain.mkt)
verifies the installation digest and build identity. The generator
leaves the comparisons pending. Of the eleven archived questions, Lean
accepted eight and rejected three as expected. The checker replayed the
eight accepted proofs. The controls covered a changed increment, an
unauthorized axiom, a different theorem and a missing installation.

```sh
lean_directory="${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---v4.30.0"
sh toolchain/learn/equivalence/lean_recordings/kernel.sh "$seed" "$work/tools/engine" "$lean_directory"
```

## `crates/kamotsu/tests/lean_full_state.rs`

- `kernel_rejects_a_changed_writeback_after_generation` → [Pinned Lean check](../toolchain/learn/equivalence/check.sh) — accept the guard and nested comparisons from both the focused generator and the production comparison engine. Reject each guard theorem after changing only the right final mutable byte.

From the repository root, build the focused Makoto front end for the
writeback, frame, value and contract checks. Keep `front` set in the same
shell for the commands below. The third argument reuses the comparison
engine built above. Omit it to build the engine from source.

```sh
seed="$PWD/target/toolchain/makoto-seed"
front_dir=$(mktemp -d)
KEEP="$front_dir" sh toolchain/front/check.sh "$seed" makotoc
front="$front_dir/makotoc"
sh toolchain/learn/equivalence/check.sh "$seed" "$front" "$work/tools/engine"
SANITIZE=1 sh toolchain/learn/equivalence/check.sh target/toolchain/makoto-checked "$front"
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
return and all mutable outputs for those models. The
[production generator](../toolchain/learn/compare_command/lcmp_lean.mkt)
takes the same two Core programs. The [mutation](../toolchain/learn/equivalence/writeback.mkt)
inserts ` + 1` in the last component of the right guard result and leaves
the return, call count and proof text intact. Lean leaves `s + 1 = s`
unproved for the focused generator. For the production text, `omega`
cannot prove the changed goal. These checks issue no package certificate.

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
represents faults separately from result bits. The [comparison engine](../toolchain/learn/compare_command/lcmp_prove.mkt)
uses these modules for scalar, control-flow and semantic comparisons.

The [diagram checks](../toolchain/learn/equivalence/bdd_tests.mkt) fill
the application cache after 262,144 operations while node space remains.
A fresh operation must fail, and a cached answer must still be available.
A separate check interns 2,396 nodes that differ by slot, bit position or
one child, then reads their identities in reverse order after table growth.

The [frame tests](../toolchain/learn/compare_command/lcmp_frame_tests.mkt)
check that a nested write changes one leaf of one local in one branch.
An out-of-range write must leave the other local intact. The
[option and work-budget tests](../toolchain/learn/compare_command/lcmp_option_tests.mkt)
cover all 16 combinations of two presence flags and their Boolean payloads,
a missing value and charges at or above the remaining budget.
Run these controls with the comparison tools built above.

```sh
sh toolchain/learn/compare_command/check.sh "$work/tools" "$front" units
```

## `crates/makoto-core/src/equivalence/bdd.rs`

- `apply_traverses_both_branches_without_a_host_stack_limit` → [`bdd_tests.mkt`](../toolchain/learn/equivalence/bdd_tests.mkt#L31) — exercise deep conjunction and disjunction on both branches without recursive host traversal.
- `exhausted_node_budget_never_creates_an_answer` → [`bdd_tests.mkt`](../toolchain/learn/equivalence/bdd_tests.mkt#L52) — exhaust the diagram arena and require allocation failure to propagate.
- `entry_witness_rejects_improvements_depending_on_an_opaque_answer` → [`bdd_tests.mkt`](../toolchain/learn/equivalence/bdd_tests.mkt#L123) — rule out witnesses that work for only one helper reply.
- `entry_witness_intersects_interleaved_helper_branches` → [`bdd_tests.mkt`](../toolchain/learn/equivalence/bdd_tests.mkt#L134) — intersect the interleaved helper alternatives and recover the same entry bits.
- `entry_witness_distinguishes_all_zero_inputs_from_no_witness` → [`bdd_tests.mkt`](../toolchain/learn/equivalence/bdd_tests.mkt#L152) — distinguish an empty assignment from an impossible formula.
- `entry_witness_walks_deep_diagrams_and_honors_node_limits` → [`bdd_tests.mkt`](../toolchain/learn/equivalence/bdd_tests.mkt#L165) — extract witnesses iteratively and stop when the diagram budget runs out.

## Lean values and projections

Run the [value checks](../toolchain/learn/equivalence/lean-values-check.sh) with
the same pinned Lean and front end as the writeback check.

```sh
sh toolchain/learn/equivalence/lean-values-check.sh "$seed" "$front"
SANITIZE=1 sh toolchain/learn/equivalence/lean-values-check.sh target/toolchain/makoto-checked "$front"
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

Use the same comparison engine for the [Core pairs](../toolchain/learn/compare_command/pairs.txt).
These cases exercise both directions of refinement and changed programs.
Each generated Lean question must remain pending with the full-state method,
an existential conclusion and the final axiom query. The kernel check above
runs separately.

```sh
sh toolchain/learn/equivalence/pair_checks/check.sh "$seed" "$work/tools"
```

- `paired_induction_keeps_guard_direction_and_mutable_answer` → [Pair checks](../toolchain/learn/equivalence/pair_checks/check.sh) — The paired loop preserves the mutable answer and guard direction. Repeated generation is byte-identical. A changed bound and a stalled loop fail.
- `distinct_iteration_widths_require_a_history_and_residual_loops` → [Pair checks](../toolchain/learn/equivalence/pair_checks/check.sh) — The exact stride, prefix and residual peel counts agree for variable and fixed limits.
- `deadlines_count_the_last_guard_and_costs_compare_every_backedge` → [Pair checks](../toolchain/learn/equivalence/pair_checks/check.sh) — Both backedges and the final guard count. The candidate takes 16 steps against 19, and a deadline of 15 fails.
- `nested_nonlocal_jumps_skip_the_remaining_body_and_rebind_state` → [Pair checks](../toolchain/learn/equivalence/pair_checks/check.sh) — Two loop levels preserve break, continue and return state in order. A changed write fails alignment.
- `projected_calls_share_prestate_and_rebuild_only_the_selected_cell` → [Pair checks](../toolchain/learn/equivalence/pair_checks/check.sh) — Both projected calls use the original arguments, record the call in the first cut and rebuild only the selected cell. Invalid observations and bounds fail.
- `exact_resource_bounds_charge_the_reached_helper_and_fail_closed` → [Pair checks](../toolchain/learn/equivalence/pair_checks/check.sh) — All seven counters agree. Missing helper costs, a 17 ns limit on an 18 ns path and overflow are refused.
- `rebuilding_a_nested_option_preserves_only_active_variant_payloads` → [Pair checks](../toolchain/learn/equivalence/pair_checks/check.sh) — The [place test](../toolchain/learn/compare_command/lcmp_lean.mkt) checks both tags and the projected load and store. Replacing the result with a constant absent value fails.
- `signed_decreases_uses_lifted_math_and_unsigned_ne_uses_the_direction` → [`lean_rank.mkt`](../toolchain/learn/equivalence/lean_rank.mkt#L288) and [`lean-values-check.sh`](../toolchain/learn/equivalence/lean-values-check.sh) check the lifted signed measure, both unsigned directions, the pending report, proposition and axiom query.
- `long_array_literals_and_dynamic_indices_keep_the_exact_length` → [`lean_arrays.mkt`](../toolchain/learn/equivalence/lean_arrays.mkt#L85) — preserve array length for long literals and dynamic access.

## `crates/makoto-core/src/equivalence/lean/values.rs`

- `literal_bits_are_canonical_and_source_text_is_never_spliced` → [`lean_term_tests.mkt`](../toolchain/learn/equivalence/lean_term_tests.mkt#L37) — emit checked bit widths and canonical signed values, rejecting malformed literal text.
- `empty_singleton_and_right_nested_products_have_matching_projections` → [`lean_term_tests.mkt`](../toolchain/learn/equivalence/lean_term_tests.mkt#L76) — check tuple types, terms and projections for all three layouts.
- `tags_keep_even_identical_empty_payloads_distinct` → [`lean_term_tests.mkt`](../toolchain/learn/equivalence/lean_term_tests.mkt#L95) — distinguish variant tags when their payloads are empty and identical.

## Helper contracts

Run the [contract checks](../toolchain/learn/equivalence/contract-check.sh)
with a self-hosted compiler and the Makoto front end.

```sh
sh toolchain/learn/equivalence/contract-check.sh "$seed" "$front"
SANITIZE=1 sh toolchain/learn/equivalence/contract-check.sh target/toolchain/makoto-checked "$front"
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

- `summaries_use_old_state_and_resolve_dependencies_in_either_order` → [`contract_tests.mkt`](../toolchain/learn/equivalence/contract_tests.mkt#L168) — derive dependent postconditions in both orders using the original arguments.
- `neither_conditional_nor_circular_equations_complete_a_contract` → [`contract_tests.mkt`](../toolchain/learn/equivalence/contract_tests.mkt#L177) — leave conditional, circular and incomplete summaries unresolved.
- `preconditions_must_hold_over_the_whole_guard` → [`contract_tests.mkt`](../toolchain/learn/equivalence/contract_tests.mkt#L210) — check guard-wide implication and contract identity under edits.
- `math_overflow_cannot_become_machine_wrapping` → [`contract_tests.mkt`](../toolchain/learn/equivalence/contract_tests.mkt#L215) — refuse a mathematical result that exceeds the output type.

## `crates/makoto-core/src/equivalence/tests.rs`

- `checked_byte_operators_match_the_entire_signed_and_unsigned_domains` → [word tests](../toolchain/learn/equivalence/word_tests.mkt) — compare values and arithmetic faults for every signed and unsigned byte pair.
