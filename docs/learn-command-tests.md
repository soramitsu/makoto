# Learn command test coverage

The Rust paths and test names in this map are historical identifiers.

All 159 unit tests from 51 files under `crates/kamotsu/src/commands/learn/` have Makoto checks. See the [retirement tracker](rust-retirement.md) for the runs and their scope.
The [earlier test index](learn-earlier-tests.md) covers another 33 command tests from `ba7a73b93`.

## Running the command suite

From the repository root, use the seed and the `bin` directory of a complete
Makoto installation. Keep `libexec/makoto` beside `bin` so Kamotsu can verify
and start the helper programs built with it. The [runner](../toolchain/learn/commands-check.sh)
lists 16 parts. Supply one or more names to select them, or omit the names
to run the entire suite.

```sh
seed="$PWD/target/toolchain/makoto-seed"
bin="$PWD/target/makoto/bin"
sh toolchain/learn/commands-check.sh --list
sh toolchain/learn/commands-check.sh "$seed" "$bin" exact
```

Run as an ordinary user so the checks can exercise read-only directories.
The `lean` part needs the [pinned Lean installation](learn-equivalence-tests.md#replaying-the-independent-comparison-archives)
on arm64 macOS. If Lean is missing, the runner lists the skipped checks and
returns status 3 when the other checks pass. A failed part keeps its failure
status even if later parts pass.

For the [schedule tests](../toolchain/learn/refine_command/check.sh), `schedules` and `families` check the ordered family names and the generated bodies of accepted proposals against the [recordings](../toolchain/learn/refine_command/schedules.txt). The `verdicts` group requires `MAKOTOC`. It compiles every proposal and checks the ordered full-state decisions independently. Each schedule replay row gives the fixture prefix and the number of accepted proposals out of those checked.

## `crates/kamotsu/src/commands/learn/benchmark/paired.rs`

- `bands_follow_timings_and_do_not_chain_near_ties` → [Benchmark units](../toolchain/learn/benchmark_command/check.sh) — Compare all three candidate bands against the fastest timing and keep the original order across near ties.

## `crates/kamotsu/src/commands/learn/benchmark/state.rs`

- `binds_fresh_inputs_and_checks_all_mutable_referents` → [Benchmark rows](../toolchain/learn/benchmark_command/check.sh) — Recreate each mutable fixture before every call and compare both post-states, the optional payload and the full-width return.
- `refuses_invalid_coordinates_signatures_and_oversized_shapes` → [Benchmark rows](../toolchain/learn/benchmark_command/check.sh) — Reject malformed state rows, mismatched or immutable signatures, deep types and excess fixture storage before timing.

## `crates/kamotsu/src/commands/learn/benchmark/tests.rs`

- `confirmation_pools_pairs_and_normalizes_each_calibration` → [Benchmark units](../toolchain/learn/benchmark_command/check.sh) — Normalize each confirmation run by its own calibration and check the median run, pooled speedup and fifth percentile.
- `paired_speedup_is_the_median_of_ratios` → [Benchmark units](../toolchain/learn/benchmark_command/check.sh) — Check the median of paired ratios, per-call times, batch sizes, raw pairs and compiler identity in one report.
- `time_to_target_gives_each_input_equal_weight` → [Benchmark units](../toolchain/learn/benchmark_command/check.sh) — Average per-input times with equal weight across different repeat counts and reject truncated or miscounted rows.
- `incomplete_or_invalid_timings_fail_closed` → [Benchmark units](../toolchain/learn/benchmark_command/check.sh) — Reject incomplete pairs, malformed timings and a zero row count before publishing statistics.
- `fixtures_use_typed_storage_and_check_capacity_before_compiling` → [Benchmark tables](../toolchain/learn/benchmark_command/check.sh) — Verify typed native fixtures for empty vectors, references and tagged values, then reject insufficient capacity before compilation.
- `native_recalibrates_after_preemption_and_sub_tick_samples` → [Benchmark series](../toolchain/learn/benchmark_command/check.sh) — Inject preemption and a zero clock tick, check recalibration to four repeats and a full series of 16 positive pairs, and reject a stopped timer at the batch limit.
- `native_checks_each_implementation_against_its_own_expected_results` → [Benchmark series](../toolchain/learn/benchmark_command/check.sh) — Accept distinct interpreter expectations for teacher and candidate with positive finite times, and identify the exact row of a mismatch on either side.
- `native_per_input_checks_wide_words_and_releases_big_integers` → [Benchmark wide](../toolchain/learn/benchmark_command/check.sh) — Test native wide words, signed and unsigned 350-bit results with one series for each row, cleanup on success and mismatch, and refusal of a negative unsigned argument.
- `native_vector_results_check_live_bytes_and_release_every_pass` → [Benchmark native](../toolchain/learn/benchmark_command/check.sh) — Compare only live vector elements through nested results and track deallocation on success and mismatches.
- `native_transitions_reset_and_check_payloads_and_both_mutable_arguments` → [Benchmark changes](../toolchain/learn/benchmark_command/check.sh) — Reset both mutable arguments across repeated calls and detect changed payloads and writes in the timed and external ABI runs, with three external runs of more than two calls.

## `crates/kamotsu/src/commands/learn/bit_tree/cases.rs`

- `wide_models_recover_the_last_channel_and_replay_identical_holdouts` → [Wide fit checks](../toolchain/learn/wide_command/check.sh) — All six modes recover column 19 of 20. Compare the three distinct row digests across all six fits and require 128, 4,096 and 512 exact results in the recompiled packages.
- `optional_payloads_are_zero_padded_and_never_projected_from_none` → [Wide fit checks](../toolchain/learn/wide_command/check.sh) — Check both padding coordinates for every absent optional value in the 128 observations. Reject the original preview, compile the new body and require 4,736 exact results.
- `wide_layout_rejects_stale_names_and_out_of_budget_requests` → [Wide fit checks](../toolchain/learn/wide_command/check.sh) — Reject stale parameter names, the changed array length and budgets of 1 and 65,537. The [complete driver](../toolchain/learn/training/families-check.sh) also refuses explicit native selection before publication.

## `crates/kamotsu/src/commands/learn/cases/numeric.rs`

- `exhaustive_fit_retries_when_the_cheapest_model_breaks_the_contract` → [Full-domain retry](../toolchain/learn/training/cases-check.sh) — Request 256 samples, reject the cheaper constant, refit the tree on all 256 rows and refuse forced constant and scale fits.
- `provided_rows_check_the_input_domain_and_replay_the_full_contract` → [Provided rows](../toolchain/learn/training/cases-check.sh) — Reject all five malformed contrast tables and the one-sided affine fit. Prove the ten-row ReLU fit and reload its source after removing the report.
- `generated_samples_reconstruct_signed_coordinates_and_a_boolean` → [Record swap](../toolchain/learn/training/cases-check.sh) — Check the unsampled refusal, three rank-zero heads, all 128 generated results and the saved implementation with the target’s own parameter name.
- `unique_empty_and_nonempty_results_allow_endpoint_only_code` → [Sequence endpoints](../toolchain/learn/training/cases-check.sh) — Check the accepted endpoint optimization, first and last features, input digest and 256 exact window results.

## `crates/kamotsu/src/commands/learn/cases/probes.rs`

- `probing_a_byte_domain_still_requires_all_four_band_contracts` → [Probe cases](../toolchain/learn/training/cases-check.sh) — The 32 distinct probes cover all four bands in the byte domain. Two probes fail proof and publish nothing.
- `probe_indices_replay_provided_records_in_measurement_order` → [Probe checker](../toolchain/learn/training/ltrain_cases_test.mkt) — Reconstruct the shuffled grid and digest the 12 measured rows in order. Refuse both 17 probes and an invalid value on an unmeasured row.
- `generated_sequence_probes_keep_vectors_aligned_with_their_features` → [Probe cases](../toolchain/learn/training/cases-check.sh) — From 128 generated sequences, verify 32 distinct indices, exact predictions and the ordered `first` and `last` features. Replay the published source without its report.

## `crates/kamotsu/src/commands/learn/cases/published.rs`

- `constant_warm_start_must_improve_the_complete_search` → [Warm-start replay](../toolchain/learn/warm_command/command-check.sh) — `easy` rejects no gain without an output. `hard` checks all four selected results and a reduction from 13,304 to 209 steps.
- `wide_warm_start_keeps_adjacent_signed_targets_distinct_through_selection` → [Warm-start replay](../toolchain/learn/warm_command/command-check.sh) — `wide-adjacent` rejects a constant, checks the inherited contract and verifies the two selected pairs near `−2^320` against the original 15 inputs.
- `generated_warm_start_respects_both_unsigned_bounds` → [Warm-start replay](../toolchain/learn/warm_command/command-check.sh) — `wide-bounds` checks the 25 fitted rows, then independently computes the lesser unsigned input for each of the seven held-out results.
- `handoff_replays_the_recorded_finite_domain_without_training_data` → [Publication and replay](../toolchain/learn/training/finite_checks/check.sh) — Publish the 780-row handoff, check 2,340 exact coordinates and replay the finite domain without the input package. Reject a zero input count.
- `stream_replay_recounts_teacher_branches` → [Publication and replay](../toolchain/learn/training/finite_checks/check.sh) — Recompute the 1,859-row stream’s control proof after deleting its training package. Reject a zero teacher branch count.
- `stopping_rule_replay_recounts_peeled_iterations` → [Publication and replay](../toolchain/learn/training/finite_checks/check.sh) — Replay the tree loop proof with 179 rows and 358 exact coordinates. Reject zero teacher peels.
- `function_replay_binds_the_published_candidate` → [Publication and replay](../toolchain/learn/training/finite_checks/check.sh) — Replay the identity proof for 5,124 rows and 10,248 exact coordinates. Reject an empty candidate digest.
- `predicate_replay_rejects_expanding_the_allocation_scope` → [Publication and replay](../toolchain/learn/training/finite_checks/check.sh) — Replay the reservation proof for the 862-row graph and reject expanding the domain from `all-success` to `all`.
- `refinement_repair_replays_the_same_policy_as_a_direct_comparison` → [Refinement publication](../toolchain/learn/training/state_checks/refine-check.sh) — Compare the repaired and direct claims, source digests and zero assumptions. Replay the pinned policy without measurements and reject a different mode, wrong pin or equivalence request.
- `minimization_checks_the_entire_pool_before_spending_one_probe` → [Prefix checks](../toolchain/learn/big/prefix-check.sh) and [pool recordings](../toolchain/learn/minimize_command/check.sh) — Reach the target in four probes, miss it in three and accept the optimum at index zero in one. A negative or repeated second candidate blocks the run. Leave the lock, report and output directory absent.

## `crates/kamotsu/src/commands/learn/cases/structured.rs`

- `two_hops_resolve_distinct_sources_behind_the_same_neighbor` → [Training command](../toolchain/learn/training/families-check.sh) — One hop fails. The two-hop graph fits 25 rows and reports the rejected one-hop trial without a rank.
- `auto_keeps_the_affine_reduction_when_only_the_root_matters` → [Training command](../toolchain/learn/training/families-check.sh) — The graph encoder retains an affine trial exact on 24 root-only inputs.
- `attributed_graphs_learn_both_projections_and_reject_misaligned_rows` → [Training command](../toolchain/learn/training/families-check.sh) — The signed node and edge projections match on 128 rows. Four malformed inputs fail on row 1. The [emitter replay](../toolchain/learn/structured_command/check.sh) checks 64 benchmark inputs and both distinct gather and scatter implementations.
- `recursive_teacher_trains_on_subtrees_and_validates_only_the_roots` → [Training command](../toolchain/learn/training/families-check.sh) — The postorder fold learns from 108 nodes with zero subtree error, validates on 32 roots and refuses implicit sampling.

## `crates/kamotsu/src/commands/learn/cases.rs`

- `lookup_probes_fallbacks_and_validates_the_published_search` → [Single-module lookup](../toolchain/learn/training/lookup-check.sh) — the pinned report for `[0,10,20,20,40,50]` has four direct hits, six probes and zero assumptions. Replay all 70 obligations and match the published source digest without the report. Reject `[0,2,1]` without writing output.

## `crates/kamotsu/src/commands/learn/data.rs`

- `benchmark_cases_cover_both_sides_of_the_diagonal` → [Numeric rows](../toolchain/learn/numeric_command/lnum_tests.mkt) — The 256 indices increase strictly, include 0 and 65,535 and put over 80 rows on either side of the diagonal. The 12-row case returns every index.

## `crates/kamotsu/src/commands/learn/exact/data.rs`

- `split_text_agrees_with_the_parser` → [Exact table checks](../toolchain/learn/evaluate_command/leval_table_tests.mkt) — Rebuild split JSON against an independent parser, including escaped delimiters, Unicode key collisions and malformed fragments.
- `the_shared_parser_has_no_reserved_keys` → [Exact table checks](../toolchain/learn/evaluate_command/leval_table_tests.mkt) — Round-trip both private serde key spellings as ordinary string-valued fields through the shared JSON parser.
- `numbers_keep_every_digit` → [Exact table checks](../toolchain/learn/evaluate_command/leval_table_tests.mkt) — Preserve the quoted flag for 2^4096 + 1, handle its negative and reject noninteger exact cells.
- `bounds_accept_open_sides_and_reject_empty_intervals` → [Exact table checks](../toolchain/learn/evaluate_command/leval_table_tests.mkt) — Exercise exact fitting with BigUint and i8 bounds, intrinsic clipping and empty interval refusals.
- `objects_reject_repeated_and_unknown_fields` → [Exact table checks](../toolchain/learn/evaluate_command/leval_table_tests.mkt) — Accept all four exact example layouts and reject repeated keys, colliding aliases, missing outputs and extra fields.

## `crates/kamotsu/src/commands/learn/exact/emit.rs`

Run [exact/command-check.sh](../toolchain/learn/exact/command-check.sh) for the emitter and request tests. It compiles the generated polynomial and checks the executable on 257 inputs.

- `sums_keep_signs_and_type_lone_literals` → [`lex_formula_tests.mkt`](../toolchain/learn/exact/lex_formula_tests.mkt) — check signed exact sums, omitted zero terms, unit coefficients and typed BigInt and BigUint literals.
- `declarations_keep_their_own_clauses_and_examples` → [`lex_decl_tests.mkt`](../toolchain/learn/exact/lex_decl_tests.mkt) — extract one precondition, two postconditions and the local example for the selected function. Refuse malformed input and missing or generic declarations.

## `crates/kamotsu/src/commands/learn/exact/evaluate.rs`

- `evaluation_needs_one_input_source_and_a_target_for_comparisons` → [Exact options checks](../toolchain/learn/evaluate_command/leval_options_tests.mkt) — Require a single input source and target for comparison. Reject repeated `--evaluate` flags.

## `crates/kamotsu/src/commands/learn/exact/request.rs`

- `budgets_have_any_size_and_default_to_exact` → [`lex_request_tests.mkt`](../toolchain/learn/exact/lex_request_tests.mkt) — preserve a 4,000-digit exact error budget, default to zero on examples and check both inferred target names.
- `incompatible_flags_are_rejected` → [`lex_request_tests.mkt`](../toolchain/learn/exact/lex_request_tests.mkt) — reject conflicting exact inputs, repeated or fractional budgets, unsupported families and selection modes, and incomplete options.

## `crates/kamotsu/src/commands/learn/exact/warm.rs`

- `uint_is_bounded_and_rejoins_both_words` → [Wide coordinate tests](../toolchain/learn/warm_command/lwarm_domain.mkt) — Reject negative and 2^256 seed coordinates and rejoin both words exactly across the 128-bit boundary and at the maximum.

## `crates/kamotsu/src/commands/learn/feature_emit.rs`

- `saturating_scatter_keeps_previous_round_and_clips_before_offsets` → [Network replay](../toolchain/learn/graph_command/network_check.sh) — Depths 3–8 use 17 parallel edges and 4 or 65 nodes. Changing the second layer disables the alternative.
- `small_graph_gather_matches_scatter_across_the_sixteen_edge_boundary` → [Network replay](../toolchain/learn/graph_command/network_check.sh) — Both bodies match on 0, 1, 4, 16, 17 and 63 edges and an invalid endpoint.
- `signed_features_and_clipping_match_the_fitter_at_every_depth` → [Network replay](../toolchain/learn/graph_command/network_check.sh) — Signed projections and clipping agree with the fitted model across eight depths and both storage sizes.
- `maximum_width_channels_include_signed_terms_and_reject_invalid_dimensions` → [Network replay](../toolchain/learn/graph_command/network_check.sh) — The eight-channel answer is 9. The mutated answer 8 fails. The [emitter units](../toolchain/learn/graph_command/text_check.sh) reject missing names, a weight of 3 and a ninth channel.
- `no_edge_channels_and_constant_isolated_result_preserve_fallback` → [Network replay](../toolchain/learn/graph_command/network_check.sh) — Four edge lists cover an isolated root, invalid endpoints and malformed lengths on a zero-weight input. The fallback returns 239.

## `crates/kamotsu/src/commands/learn/graph_emit.rs`

- `signed_message_passing_matches_the_model_across_depths_and_capacities` → [Network replay](../toolchain/learn/graph_command/network_check.sh) — Eight depths cover both edge orders at 4, 64, 65 and 4,096 vertices. Broken endpoints and 4,097 vertices return 219.
- `isolated_root_fast_path_requires_a_constant_on_all_readings` → [Emitter units](../toolchain/learn/graph_command/text_check.sh) — The isolated root is constant at 15 until changing the last byte. Emission remains possible after the shortcut is disabled.
- `unsafe_scatter_or_readout_coefficients_are_refused` → [Emitter units](../toolchain/learn/graph_command/text_check.sh) — The emitter refuses a self weight of 3 and an oversized readout coefficient.

## `crates/kamotsu/src/commands/learn/mod.rs`

- `candidates_share_only_unchanged_files_and_drop_the_old_lock` → [Snapshot tests](../toolchain/learn/package/lpkg_snapshot.mkt) — The candidate shares the untouched file's storage, replaces only the requested bytes and drops the lock. The companion path test rejects traversal, case collisions and repeated paths without growing storage.

## `crates/kamotsu/src/commands/learn/options.rs`

Run [package/check.sh](../toolchain/learn/package/check.sh) with the seed to exercise the snapshot and option tests and compare the command diagnostics with the saved cases.

- `warm_start_samples_automatically_and_keeps_a_separate_search_contract` → [Option tests](../toolchain/learn/package/lpkg_options_tests.mkt) — Check the inferred warm-start name, 256 generated observations and maximum error default, and reject incompatible training and proof options.
- `ranking_is_an_explicit_induction_option_only` → [Option tests](../toolchain/learn/package/lpkg_options_tests.mkt) — Require explicit induction, check the size and off defaults and reject repeated or invalid rankings and counterexample modes.
- `probe_values_require_explicit_opaque_induction` → [Option tests](../toolchain/learn/package/lpkg_options_tests.mkt) — Require explicit opaque induction for a probe file, regardless of option order, and reject missing and repeated paths.
- `probe_limits_are_bounded_and_require_opaque_or_feedback_induction` → [Option tests](../toolchain/learn/package/lpkg_options_tests.mkt) — Check the default and inclusive 65,536–131,072 range for opaque, bit and feedback modes and reject unsupported modes and duplicate limits.
- `discovery_requires_exact_generated_observations_and_no_family` → [Option tests](../toolchain/learn/package/lpkg_options_tests.mkt) — Require generated exact samples, static selection and exclusive architecture options for all four wide learning policies.
- `learned_function_arguments_are_unambiguous` → [Option tests](../toolchain/learn/package/lpkg_options_tests.mkt) — Exercise the combined option parser for names, lookup, structure, output lengths, stopping, probes, selection, limits and all default fields.

## Running the proof checks

Use the focused Makoto front end so each fixture is compiled to Core before
the comparison. The two interpreter runs check concrete outputs independently
of the proof engine. From the repository root, use a fresh output directory.

```sh
seed=$PWD/target/toolchain/makoto-seed
work=$(mktemp -d)
KEEP="$work" sh toolchain/front/check.sh "$seed" makotoc
sh toolchain/learn/proof_command/claims-check.sh "$seed" "$work/makotoc"
sh toolchain/learn/proof_command/loops-check.sh "$seed" "$work/makotoc"
sh toolchain/learn/proof_command/schedules-check.sh "$seed" "$work/makotoc"
```

The [comparison fixtures](../toolchain/learn/compare_command/cases.txt)
include both accepted programs and changed programs. To run every revision
of particular cases, append names such as `state_order` and `pipeline1` to
the first check. The [claim checks](../toolchain/learn/proof_command/lproof_claims.mkt)
compare typed fields, recompute the vector identity independently, and
check full records on replay. The Lean test checks the theorem report
parser. The [separate kernel check](learn-equivalence-tests.md) runs Lean
on generated text and a changed writeback.

## `crates/kamotsu/src/commands/learn/proof/lean.rs`

- `require_the_expected_theorem_and_only_standard_axioms` → [Theorem and axiom checks](../toolchain/learn/proof_command/claims-check.sh) — Check the exact Lean theorem name and sorted standard axioms and reject empty, repeated, renamed or untrusted declarations.

## `crates/kamotsu/src/commands/learn/proof/schedules.rs`

- `success_is_explicit_and_preserves_every_emitted_byte` → [Bound claim](../toolchain/learn/proof_command/claims-check.sh) and [allocation replay](../toolchain/learn/proof_command/schedules-check.sh) — Require successful-allocation scope for one versus two reservations and reject missing or changed bytes and inverted failure guards.
- `changed_reservation_arguments_must_not_hide_a_fault_or_a_capacity_read` → [Bound claim](../toolchain/learn/proof_command/claims-check.sh) and [allocation replay](../toolchain/learn/proof_command/schedules-check.sh) — Reject an overflowing reserve size, observable capacity changes, reuse of the success flag and inverted branches even under successful allocation.
- `strict_elision_preserves_zero_reserve_spare_capacity_and_first_failure` → [Bound claim](../toolchain/learn/proof_command/claims-check.sh) and [allocation replay](../toolchain/learn/proof_command/schedules-check.sh) — Replay removal of zero and spare-capacity reserves, matching vectors, capacities and allocation counts with injected failures.
- `strict_elision_cannot_reuse_spent_capacity_or_another_vectors_capacity` → [Bound claim](../toolchain/learn/proof_command/claims-check.sh) and [allocation replay](../toolchain/learn/proof_command/schedules-check.sh) — Show that filling the first vector or reserving on another still requires a second allocation and preserves its failure path.
- `strict_elision_needs_the_first_failure_to_exit_before_a_retry` → [Bound claim](../toolchain/learn/proof_command/claims-check.sh) and [allocation replay](../toolchain/learn/proof_command/schedules-check.sh) — Reject dropping a retry when the first reservation can fail and execution can continue.
- `eliminating_a_redundant_call_keeps_the_earlier_failure_result` → [Bound claim](../toolchain/learn/proof_command/claims-check.sh) and [allocation replay](../toolchain/learn/proof_command/schedules-check.sh) — Retain the partial vector after a failed second growth and distinguish strict replay from successful-allocation replay.

## `crates/kamotsu/src/commands/learn/proof/tests.rs`

- `refinement_uses_the_initial_input_and_preserves_all_final_writes` → [Bound claim](../toolchain/learn/proof_command/claims-check.sh) — Check a strict witness against initial inputs and all final mutable values, including reverse order and invalid policies.
- `strict_gain_can_cover_both_branches_of_an_arbitrary_helper_result` → [Bound claim](../toolchain/learn/proof_command/claims-check.sh) — Prove strict improvement across both exits of one opaque helper call and verify the empty set-bit witness.
- `vector_identity_replays_with_the_original_model_length` → [Bound claim](../toolchain/learn/proof_command/claims-check.sh) — Recompute the canonical vector byte count and teacher digest for the identity proof after a parameter rename.
- `projections_check_complete_helper_inputs_and_active_option_payloads` → [Bound claim](../toolchain/learn/proof_command/claims-check.sh) — Check complete helper arguments and active Option payloads, reject malformed projections and distinguish observation from return-only proof.
- `explicit_loop_proof_requires_a_loop_but_allows_matching_steps` → [Bound claim](../toolchain/learn/proof_command/claims-check.sh) — Reject explicit loop mode on straight-line code and prove matching loops with zero candidate unrolls.
- `state_checks_mutations_and_enum_payloads_through_terminal_guards` → [Bound claim](../toolchain/learn/proof_command/claims-check.sh) — Reproduce the state proof for an inverted terminal guard and reject changed writes and enum payloads.
- `state_preserves_parameter_order_and_refuses_conditional_scope` → [Bound claim](../toolchain/learn/proof_command/claims-check.sh) — Preserve mutable parameter indices 0 and 1 and reject swapped transitions, incompatible signatures and conditional allocation scope.
- `state_semantic_checks_cache_payload_and_untouched_nested_fields` → [Bound claim](../toolchain/learn/proof_command/claims-check.sh) — Check seven return paths and four helper calls, including cache values and nested fields that must stay untouched.
- `state_semantic_checks_sibling_loans_snapshots_and_ordered_outputs` → [Bound claim](../toolchain/learn/proof_command/claims-check.sh) — Compare ordered writes to parameters 0 and 2 through sibling borrows and snapshots and reject changed aliases or outputs.
- `state_semantic_splits_both_sides_and_rejects_live_faults` → [Bound claim](../toolchain/learn/proof_command/claims-check.sh) — Split both programs into two return paths and reject live overflow, an incorrect index and a changed byte.
- `compares_all_bits_including_sign_and_overflow` → [Bound claim](../toolchain/learn/proof_command/claims-check.sh) — Prove the scalar identities over full signed and unsigned widths through 128 bits, preserving checked faults and wrapping arithmetic.
- `refuses_changed_values_surviving_temporaries_and_hidden_faults` → [Bound claim](../toolchain/learn/proof_command/claims-check.sh) — Reject differing branch values, surviving temporaries and hidden arithmetic, cast, division or shift faults.
- `matches_recursive_edges_and_checks_effects_at_each_loop_iteration` → [Bound claim](../toolchain/learn/proof_command/claims-check.sh) — Match recursive calls and vector effects on every iteration and reject mutations within each symbolic region.
- `common_prefix_preserves_even_private_results_and_overflow` → [Bound claim](../toolchain/learn/proof_command/claims-check.sh) — Verify one symbolic region for a shared prefix and reject changed private values, thresholds and overflow behavior.
- `controls_cover_complementary_guards_nested_joins_and_scalar_returns` → [Bound claim](../toolchain/learn/proof_command/claims-check.sh) — Check complementary tests and nested joins, including a scalar result that removes the candidate branch.
- `changed_guard_boundary_path_result_or_checked_fault_cannot_hide_at_a_join` → [Bound claim](../toolchain/learn/proof_command/claims-check.sh) — Refuse a changed threshold, arm result or checked fault even where both paths rejoin.
- `scalar_guards_preserve_recursive_calls_and_vector_effects_inside_loops` → [Bound claim](../toolchain/learn/proof_command/claims-check.sh) — Preserve recursive call arguments and vector updates when two scalar guards in a loop collapse to one.
- `explicit_return_guard_can_share_an_effectful_continuation_only_on_the_false_edge` → [Bound claim](../toolchain/learn/proof_command/claims-check.sh) — Count the explicit return guard and permit the shared effectful continuation only on the fallthrough edge.
- `guarded_unrolling_and_peeling_preserve_odd_lengths_and_early_returns` → [Bound claim](../toolchain/learn/proof_command/claims-check.sh) and [interpreter](../toolchain/learn/proof_command/loops-check.sh) — Recompute peel and unroll counts for distinct program digests and check odd iteration counts and early returns.
- `repeated_steps_bind_guards_state_arithmetic_and_effects` → [Bound claim](../toolchain/learn/proof_command/claims-check.sh) — Reject changed guards, carried arithmetic, effects and break handling in copied iterations.
- `rechecking_a_false_guard_must_not_repeat_an_allocation` → [Bound claim](../toolchain/learn/proof_command/claims-check.sh) — Refuse an extra guard test when evaluating the false guard again would allocate.
- `loop_folding_composes_with_symbolic_branch_equivalence` → [Bound claim](../toolchain/learn/proof_command/claims-check.sh) — Verify loop folding together with branch normalization and reject a changed folded arm.
- `fusion_proves_independent_graph_channels_and_retains_each_input_buffer` → [Bound claim](../toolchain/learn/proof_command/claims-check.sh) — Replay graph channel fusion, preserving each original input buffer and rejecting altered dependencies.
- `fusion_refuses_cross_reads_shared_writes_escaped_indices_and_faults` → [Bound claim](../toolchain/learn/proof_command/claims-check.sh) — Reject fusion across cross-reads, shared writes, escaped indices and operations that can fault.
- `three_fused_slice_reductions_agree_on_empty_odd_and_long_inputs` → [Bound claim](../toolchain/learn/proof_command/claims-check.sh) and [interpreter](../toolchain/learn/proof_command/loops-check.sh) — Verify the three-loop fusion report without an array bound and independently run empty, odd and long slices.
- `fusion_and_changed_reservation_schedule_require_explicit_success` → [Bound claim](../toolchain/learn/proof_command/claims-check.sh) — Count two loops and unequal reservation schedules, accepting fusion only under explicit allocation success.
- `nested_fusion_preserves_rectangles_including_zero_width_and_height` → [Bound claim](../toolchain/learn/proof_command/claims-check.sh) and [interpreter](../toolchain/learn/proof_command/loops-check.sh) — Verify depth-two fusion and its bound checks for perfect and imperfect rectangles, including each empty dimension.
- `nested_fusion_checks_each_axis_state_flow_and_side_effects` → [Bound claim](../toolchain/learn/proof_command/claims-check.sh) — Reject changes to either nested iteration axis, carried state and the ordering of effects.
- `nested_fusion_keeps_bounds_faults_at_the_same_position` → [Bound claim](../toolchain/learn/proof_command/claims-check.sh) — Preserve the fault location for bounded inner reads and reject shortened storage, outer reads and hoisting.
- `dependent_fusion_preserves_producer_order_across_empty_and_reused_buffers` → [Bound claim](../toolchain/learn/proof_command/claims-check.sh) and [interpreter](../toolchain/learn/proof_command/loops-check.sh) — Check producer-before-consumer ordering, one dependency, one accumulator and three bounds checks across empty and reused buffers.
- `dependent_fusion_excludes_back_edges_index_changes_and_escaping_storage` → [Bound claim](../toolchain/learn/proof_command/claims-check.sh) — Reject reverse dependencies, changed producer indices, opaque calls and storage visible after dependent fusion.
- `dependent_fusion_composes_with_both_reservation_policies` → [Bound claim](../toolchain/learn/proof_command/claims-check.sh) — Replay dependent fusion with strict reserve elision and with successful-allocation scope, including the changed failure path.
- `dependent_fusion_does_not_zip_whole_nests_that_reuse_the_same_row` → [Bound claim](../toolchain/learn/proof_command/claims-check.sh) — Refuse to combine entire nests when successive outer iterations overwrite the same row.
- `order_laws_range_over_enum_payloads_and_tags_including_inactive_fields` → [Bound claim](../toolchain/learn/proof_command/claims-check.sh) — Verify order laws over tags and inactive payload bits, including a strict witness and a reflexivity counterexample at 42.

## `crates/kamotsu/src/commands/learn/refine_search/native.rs`

- `limit_applies_to_the_worst_observed_batch_average` → [Measurement units](../toolchain/learn/refine_command/lref_measure.mkt) — Refuse a limit of two for 2.25 ns, accept an exact two and reject a rounded-down limit near the largest 64-bit count.
- `resource_limits_are_per_call_and_apply_only_to_the_candidate` → [Transition checks](../toolchain/learn/training/state_checks/transitions-check.sh) — Accept simultaneous per-call limits of 2 allocations, 20 memory bytes and 10 I/O bytes despite larger teacher values and candidate totals. Reject each tighter limit and a missing row.
- `individual_call_limit_includes_both_alternating_orders` → [Measurement units](../toolchain/learn/refine_command/lref_measure.mkt) — Compare the four candidate calls in both orders, accept nine, refuse eight and detect a malformed header or row count.

## `crates/kamotsu/src/commands/learn/shape.rs`

- `search_offsets_are_exact_through_the_interpreter` → [Shape checks](../toolchain/learn/structured_command/shape_main.mkt) — Round-trip Boolean, i128, usize and five u128 values through the interpreter. Reject lossy numeric literals and out-of-range strings.
- `search_pool_checks_every_coordinate_and_rejects_floats` → [Shape checks](../toolchain/learn/structured_command/shape_main.mkt) — Check all cells of four Boolean, i8 and u64 rows and reject ten malformed rows, including a fraction and an exponent string.
- `search_accepts_large_boxes_but_rejects_ineligible_parameters` → [Layout replay](../toolchain/learn/structured_command/shape_check.sh) — All 256 `i64` coordinates span the full range. A 257th coordinate and ineligible signatures fail. Both endpoints of the three mixed arguments survive interpretation.
- `nested_records_round_trip_through_emitted_source_and_interpreter` → [Layout replay](../toolchain/learn/structured_command/shape_check.sh) — Recompile the expression with renamed parameters, check guards, paths and typed literals, then recover the four original cells for both Boolean values and reject the scalar argument.
- `rejects_non_cartesian_domains_and_mismatched_or_oversized_layouts` → [Shape checks](../toolchain/learn/structured_command/shape_main.mkt) — Exercise the 16-input and eight-output limits, distinguish value and reference channels and refuse mismatched or non-Cartesian signatures.

## `crates/kamotsu/src/commands/learn/structured/cases.rs`

- `tree_fits_distinguish_subtree_labels_from_root_and_postorder_outputs` → [Structured replay](../toolchain/learn/structured_command/cases_check.sh) — Check 146 training nodes and zero subtree error. Distinguish root totals from postorder scores and labels, then recompile the reserved and plain outputs.
- `fixed_and_owned_graph_outputs_count_only_live_vertices` → [Structured replay](../toolchain/learn/structured_command/cases_check.sh) — Fit two hidden channels explicitly. Require 96 root coordinates or 522 live vertex coordinates, including the field order and the distinct scatter and compact variants.
- `learned_output_counts_allow_skipped_and_repeated_rows` → [Structured replay](../toolchain/learn/structured_command/cases_check.sh) — Check the complete learned gate at threshold five. Require 32 graph and 48 tree rows, including empty outputs and exact lengths.
- `a_flat_match_cannot_hide_rows_assigned_to_the_wrong_input` → [Structured replay](../toolchain/learn/structured_command/cases_check.sh) — Exchange lengths zero and one while preserving every flat prediction. Require separate refusals for the exchange and a changed value, then restore and replay.
- `tree_sequences_respect_decoded_lengths_step_limits_and_early_stops` → [Structured replay](../toolchain/learn/structured_command/cases_check.sh) — Check the autoregressive decoder, exact lengths and all output and empty counts for sequence, stream and predicate. Replay both implementations.
- `graph_stopping_rules_test_before_emitting_and_keep_full_positions` → [Structured replay](../toolchain/learn/structured_command/cases_check.sh) — Check pre-emission stopping and offset 257. The learned and supplied rules agree on the panel digest, 2,404 rows, three empty outputs and exact lengths.

## `crates/kamotsu/src/commands/learn/structured.rs`

- `native_shortlist_includes_exact_wide_models_even_after_many_reducers` → [Structured fitting](../toolchain/learn/structured_command/lstr_fit.mkt) — After 20 reducers, the native shortlist keeps the first eight candidates and ranks 21, 24, 27 and 30 in order.
- `correct_roots_cannot_hide_errors_at_other_subtrees` → [Structured fitting](../toolchain/learn/structured_command/lstr_fit.mkt) — At the same exact root, subtree error 3 leaves an error-budget rejection in the history. The only accepted model has error 2.

## `crates/kamotsu/src/commands/learn/synthesis/fit.rs`

- `fits_complete_transition_without_reading_a_body` → [Transition checks](../toolchain/learn/training/state_checks/transitions-check.sh) — Fit the recorded four observations, compare the emitted source, prove the return and both mutable outputs on all inputs, then remove row zero’s second writeback and require the fitter to refuse.
- `refuses_divergent_post_states_for_the_same_input` → [Transition fit](../toolchain/learn/refine_command/lref_fit.mkt#L405) — Reject a `u64` expression mapping the same input 5 to both 6 and 7.

## `crates/kamotsu/src/commands/learn/synthesis/neighbors.rs`

- `rejoin_preserves_preamble_and_shared_exit` → [Neighbour checks](../toolchain/learn/refine_command/check.sh) — `units` checks the shared test, key write, both arm schedules, uniqueness, truncation, zero limit and malformed bodies. `neighbors` proves the first join against the original Core.
- `opposite_orders_are_neighbors_but_stale_opaque_inputs_are_rejected` → [Neighbour checks](../toolchain/learn/refine_command/check.sh) — `neighbors` proves both `advance-test` and `defer-test` in that order, then rejects both when a write invalidates the opaque test input.

## `crates/kamotsu/src/commands/learn/synthesis/schedules/exits.rs`

- `only_independent_snapshots_and_commits_can_cross_the_test` → [Schedule replay](../toolchain/learn/refine_command/check.sh) — Check every exit rewrite with an independent limit and with a counter that changes before the decision. For `exits`, the checker approved 595 of 992 proposals (`schedules`, `verdicts`).

## `crates/kamotsu/src/commands/learn/synthesis/schedules/forks.rs`

- `payload_reads_must_follow_the_last_possible_mutation` → [Schedule replay](../toolchain/learn/refine_command/check.sh) — Compare split, joined and lifted payload reads with shared and mutating helpers, preserving the last write in each arm. For `forks`, the checker approved 210 of 243 proposals (`schedules`, `verdicts`).

## `crates/kamotsu/src/commands/learn/synthesis/schedules/guards.rs`

- `guards_precede_arm_work_even_when_fused` → [Guard checks](../toolchain/learn/refine_command/check.sh) — Parse all 33 guard variants before composition. Require one short-circuit guard, two reads of `s.full` per body and reset before the key assignment in every empty arm.
- `arm_guards_preserve_early_effects_and_reject_a_stale_test` → [Schedule replay](../toolchain/learn/refine_command/check.sh) — Prove arm-local tests with an independent limit and reject stale counter guards while retaining valid alternatives. For `guards`, the checker approved 251 of 448 proposals (`schedules`, `guards`, `verdicts`).
- `composed_search_leaves_room_for_all_the_payload_arms` → [Guard checks](../toolchain/learn/refine_command/check.sh) — The three-field payload gives 18 `payload-arm` variants and fewer than 3,488 proposals in the combined search.
- `never_lift_effectful_match_input` → [Guard controls](../toolchain/learn/refine_command/check.sh#L87) — Change the match input to `fetch(&mut s)`, verify that the edit took effect and require zero guard joins and splits.

## `crates/kamotsu/src/commands/learn/synthesis/schedules/paths/bridge.rs`

- `either_arm_can_invalidate_a_moved_read` → [Schedule replay](../toolchain/learn/refine_command/check.sh) — Check both cache and fill writes against paired reads and keep independent first-input captures admissible. For `bridge`, the checker approved 863 of 1,284 proposals (`schedules`, `families`, `verdicts`).

## `crates/kamotsu/src/commands/learn/synthesis/schedules/paths/guarded.rs`

- `captures_must_preserve_live_fields_and_both_exits` → [Schedule replay](../toolchain/learn/refine_command/check.sh) — Count valid guarded captures across both exits and reject stale counter and fill-field reads. For `guarded`, the checker approved 3,416 of 3,592 proposals (`schedules`, `families`, `verdicts`).

## `crates/kamotsu/src/commands/learn/synthesis/schedules/paths/hinge.rs`

- `a_saved_predicate_and_a_saved_return_field_can_go_stale_independently` → [Schedule replay](../toolchain/learn/refine_command/check.sh) — Mutate the saved limit and returned tag independently to test which predicate and result captures become stale. For `hinge`, the checker approved 3,508 of 3,628 proposals (`schedules`, `families`, `verdicts`).

## `crates/kamotsu/src/commands/learn/synthesis/schedules/paths/inverted.rs`

- `inverted_exits_require_current_reads_on_both_paths` → [Schedule replay](../toolchain/learn/refine_command/check.sh) — Check inverted exits and recombined results on each path, including mixed valid and invalid window captures. For `inverted`, the checker approved 4,734 of 6,553 proposals (`schedules`, `families`, `verdicts`).

## `crates/kamotsu/src/commands/learn/synthesis/schedules/paths/offset.rs`

- `the_test_the_payload_and_the_write_have_separate_obligations` → [Schedule replay](../toolchain/learn/refine_command/check.sh) — Preserve operand order in subtraction and separately invalidate the saved operand, limit and return tag. For `offset`, the checker approved 3,606 of 4,308 proposals (`schedules`, `families`, `verdicts`).

## `crates/kamotsu/src/commands/learn/synthesis/schedules/paths/paired.rs`

- `moving_reads_across_an_arm_or_its_call_needs_full_state_proof` → [Schedule replay](../toolchain/learn/refine_command/check.sh) — Admit only arm operands that remain current across both the match and the helper’s mutations. For `paired`, the checker approved 344 of 592 proposals (`families`, `verdicts`).

## `crates/kamotsu/src/commands/learn/synthesis/schedules/paths/pivot.rs`

- `saved_fields_and_operands_cross_different_writes` → [Schedule replay](../toolchain/learn/refine_command/check.sh) — Exercise fill writes, cached-arm writes and later operand changes separately for saved tags and expressions. For `pivot`, the checker approved 2,533 of 2,989 proposals (`schedules`, `families`, `verdicts`).

## `crates/kamotsu/src/commands/learn/synthesis/schedules/paths/separate.rs`

- `separate_reads_still_observe_the_fill_and_the_final_write` → [Schedule replay](../toolchain/learn/refine_command/check.sh) — Compare separate snapshots across the fill and final write, including an intermediate mutation of the captured field. For `separate`, the checker approved 822 of 1,129 proposals (`schedules`, `families`, `verdicts`).

## `crates/kamotsu/src/commands/learn/synthesis/schedules/paths/shared.rs`

- `shared_producer_respects_arm_effects_and_commits` → [Schedule replay](../toolchain/learn/refine_command/check.sh) — Keep the shared producer’s tuple current after a fill and after committing a value used by the return. For `shared`, the checker approved 3,580 of 3,936 proposals (`schedules`, `families`, `verdicts`).

## `crates/kamotsu/src/commands/learn/synthesis/schedules/paths/splice.rs`

- `early_operand_and_counter_have_independent_proof_obligations` → [Schedule replay](../toolchain/learn/refine_command/check.sh) — Change the filled operand and the committed counter separately and reject the corresponding early captures. For `splice`, the checker approved 2,145 of 2,349 proposals (`schedules`, `families`, `verdicts`).

## `crates/kamotsu/src/commands/learn/synthesis/schedules/paths/staged.rs`

- `read_must_follow_the_last_effect_on_its_path` → [Schedule replay](../toolchain/learn/refine_command/check.sh) — Refuse a read lifted past a fill, admit independent reads and reject a predicate that uses a stale limit. For `staged`, the checker approved 2,133 of 4,542 proposals (`schedules`, `families`, `verdicts`).

## `crates/kamotsu/src/commands/learn/synthesis/schedules/paths/stride.rs`

- `arm_local_reads_must_observe_their_own_effects` → [Schedule replay](../toolchain/learn/refine_command/check.sh) — Require `learn_arg0` to follow `if test(out)` in the empty arm and reject reads that precede a write in their own branch. For `stride`, the checker approved 488 of 704 proposals (`families`, `guards`, `verdicts`).

## `crates/kamotsu/src/commands/learn/synthesis/schedules/paths/weave.rs`

- `independent_snapshots_preserve_order_and_reject_stale_values` → [Schedule replay](../toolchain/learn/refine_command/check.sh) — Verify snapshot order and distinguish overwrites in the fill from overwrites at the final assignment. For `weave`, the checker approved 2,497 of 3,125 proposals (`schedules`, `families`, `verdicts`).

## `crates/kamotsu/src/commands/learn/synthesis/schedules/paths/whole.rs`

- `whole_captures_respect_branch_effects_and_the_final_store` → [Schedule replay](../toolchain/learn/refine_command/check.sh) — Check whole-result capture counts and reject values made stale by either branch or the final store. For `whole`, the checker approved 558 of 808 proposals (`families`, `verdicts`).

## `crates/kamotsu/src/commands/learn/synthesis/schedules/paths.rs`

- `captures_observe_each_arm_and_the_final_assignment` → [Schedule replay](../toolchain/learn/refine_command/check.sh) — Verify operand and guard decisions, reject invalid paired captures and ensure early returns bypass the fill. For `paths`, the checker approved 835 of 1,745 proposals (`schedules`, `families`, `verdicts`).

## `crates/kamotsu/src/commands/learn/synthesis/schedules/payload.rs`

- `payload_motion_must_preserve_the_value_after_the_write` → [Schedule replay](../toolchain/learn/refine_command/check.sh) — Check each payload motion with a shared reader and reject all three stale variants with a mutating reader. For `payload`, the checker approved 12 of 24 proposals (`schedules`, `verdicts`).

## `crates/kamotsu/src/commands/learn/synthesis/schedules.rs`

- `read_and_write_motion_must_preserve_opaque_inputs_and_final_state` → [Schedule replay](../toolchain/learn/refine_command/check.sh) — Admit match distribution and exit inversion, reject read hoisting and write sinking, and check the four proposals in order. For `motion`, the checker approved 2 of 4 proposals (`schedules`, `verdicts`).
- `staging_a_write_cannot_reuse_a_pre_call_value` → [Schedule replay](../toolchain/learn/refine_command/check.sh) — Reject staging across a mutating call and suppress staging for unsupported replacement updates. For `stage`, the checker approved 18 of 21 proposals (`schedules`, `verdicts`).
- `composed_schedules_rejoin_and_preserve_borrowed_fields` → [Schedule replay](../toolchain/learn/refine_command/check.sh) — Check bounded composition, borrowed fields, rejoined paths and the accepted and rejected variants after changing a dependency. For `compose`, the checker approved 808 of 1,253 proposals (`schedules`, `verdicts`).

## `crates/kamotsu/src/commands/learn/synthesis/superopt.rs`

- `independent_process_thresholds` → [Significance tests](../toolchain/learn/refine_command/lref_search.mkt#L279) — Check 11 and 12 wins at 95% and 13 and 14 wins at 99%, on both sides of each threshold.
- `expand_only_admitted_parents_and_bound_unique_work` → [Admitted parents](../toolchain/learn/refine_command/lref_search.mkt#L287) — Require no work before admission, four children of 0, two further proposals from 2 and 0, then no work past the budget of six.

## `crates/kamotsu/src/commands/learn/synthesis.rs`

- `family_filter_preserves_proposal_order_and_requires_every_name` → [Filter tests](../toolchain/learn/refine_command/lref_search.mkt) and [selector replay](../toolchain/learn/training/state_checks/check.sh) — Reject missing, overlapping and invalid selectors without partial results. Check every chosen index and require reversed ordinal labels to retain request order while both attempts stay in proposal order.

## `crates/kamotsu/src/commands/learn/warm_start/rewrite.rs`

- `edits_only_the_selected_seed_and_reparses_all_strategies` → [Loop rewrite tests](../toolchain/learn/warm_command/lwarm_loop_tests.mkt) — Reparse all four seed strategies and verify the signature, unchanged loop suffix, projection and guard counts.
- `recognizes_arithmetic_guards_and_implicit_returns` → [Loop rewrite tests](../toolchain/learn/warm_command/lwarm_loop_tests.mkt) — Recover the target and candidate from an arithmetic condition and a parenthesized implicit return.
- `projects_only_onto_the_same_ordered_integer_type` → [Loop rewrite tests](../toolchain/learn/warm_command/lwarm_loop_tests.mkt) — Project only matching u64, u128, BigInt and BigUint inputs and suppress the projection for a mixed u32 input.
- `preserves_uint_comparisons_and_word_reads` → [Loop rewrite tests](../toolchain/learn/warm_command/lwarm_loop_tests.mkt) — Preserve qualified and imported U256 comparison and limb reads, reparse each strategy and reject invalid calls and types.
- `refuses_ambiguous_guards_bindings_and_early_exits` → [Loop rewrite tests](../toolchain/learn/warm_command/lwarm_loop_tests.mkt) — Reject shadowed bindings, borrowed targets, ambiguous candidate reads, noncandidate returns and early exits.
