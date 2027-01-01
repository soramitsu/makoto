# Learn command test coverage

The Rust paths and test names in this map are historical identifiers.

The 159 unit tests below come from 51 files under `crates/kamotsu/src/commands/learn/`. Each OPEN entry names behavior still needed for a complete Makoto replacement. Paths in OPEN entries are relative to `toolchain/learn/` and describe partial coverage. See the [retirement tracker](rust-retirement.md) for completed runs.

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
- `native_recalibrates_after_preemption_and_sub_tick_samples` → OPEN — Inject preemption and a zero clock tick, check recalibration to four repeats and reject a stopped timer at the batch limit.
- `native_checks_each_implementation_against_its_own_expected_results` → OPEN — Accept distinct interpreter expectations for teacher and candidate and identify the exact row of a candidate mismatch.
- `native_per_input_checks_wide_words_and_releases_big_integers` → OPEN — Test native wide words, signed and unsigned 350-bit results, cleanup on mismatch and refusal of a negative unsigned argument.
- `native_vector_results_check_live_bytes_and_release_every_pass` → [Benchmark native](../toolchain/learn/benchmark_command/check.sh) — Compare only live vector elements through nested results and track deallocation on success and mismatches.
- `native_transitions_reset_and_check_payloads_and_both_mutable_arguments` → OPEN — Reset both mutable arguments across repeated calls and detect changed payloads and writes in the timed and external ABI runs.

## `crates/kamotsu/src/commands/learn/bit_tree/cases.rs`

- `wide_models_recover_the_last_channel_and_replay_identical_holdouts` → OPEN — `bit_tree/check.sh` checks holdouts. Compare identical digests and channel 19 across all six modes, including induction and automatic selection.
- `optional_payloads_are_zero_padded_and_never_projected_from_none` → OPEN — `bit_tree/check.sh` exercises optional data. Count absent payloads, check both padding coordinates and reject the old body before validating 4,736 rows.
- `wide_layout_rejects_stale_names_and_out_of_budget_requests` → OPEN — Add stale parameter and changed array-length checks alongside native selection refusal and both invalid sample budgets.

## `crates/kamotsu/src/commands/learn/cases/numeric.rs`

- `exhaustive_fit_retries_when_the_cheapest_model_breaks_the_contract` → OPEN — `general/check.sh` exercises contract rejection. Verify a rejected cheapest trial followed by a tree refit over all 256 exposures.
- `provided_rows_check_the_input_domain_and_replay_the_full_contract` → OPEN — Reject invalid contrast rows and an affine fit that fails across the unseen diagonal, then replay the ten-row ReLU contract.
- `generated_samples_reconstruct_signed_coordinates_and_a_boolean` → OPEN — Refuse the unsampled swap, then check three output ranks and all 128 generated signed-array and Boolean records.
- `unique_empty_and_nonempty_results_allow_endpoint_only_code` → OPEN — Verify the accepted endpoint optimization, input digest and 256 exact window results including empty sequences.

## `crates/kamotsu/src/commands/learn/cases/probes.rs`

- `probing_a_byte_domain_still_requires_all_four_band_contracts` → OPEN — Require all four exposure bands in 32 distinct probes, a proof without assumptions and rejection with only two probes.
- `probe_indices_replay_provided_records_in_measurement_order` → OPEN — Recompute the digest of 12 selected rows in measurement order, reject 17 probes and reject an unmeasured invalid pixel.
- `generated_sequence_probes_keep_vectors_aligned_with_their_features` → OPEN — Check selected vector inputs against their sequence features, the first and last readouts and the published proof.

## `crates/kamotsu/src/commands/learn/cases/published.rs`

- `constant_warm_start_must_improve_the_complete_search` → OPEN — Check that a constant seed reduces complete search steps and all four selection results still meet the target.
- `wide_warm_start_keeps_adjacent_signed_targets_distinct_through_selection` → OPEN — Preserve adjacent signed targets in the ten-row warm-start report, including both held-out results and the teacher contract.
- `generated_warm_start_respects_both_unsigned_bounds` → OPEN — Check the 25 training and seven selection rows against the minimum of both generated unsigned bounds.
- `handoff_replays_the_recorded_finite_domain_without_training_data` → OPEN — Replay the 780-row handoff domain after deleting training data and reject a changed input count in the published report.
- `stream_replay_recounts_teacher_branches` → OPEN — Recount teacher branches for the 1,859-row stream without its training package and reject a forged zero count.
- `stopping_rule_replay_recounts_peeled_iterations` → OPEN — Recompute teacher peels for the 179-row tree stop rule after publication and reject a zeroed count.
- `function_replay_binds_the_published_candidate` → OPEN — Bind the 5,124-row tree function proof to its published implementation and reject an empty candidate digest.
- `predicate_replay_rejects_expanding_the_allocation_scope` → OPEN — Preserve the successful-allocation scope of the 862-row graph predicate and reject a report widened to every allocation outcome.
- `refinement_repair_replays_the_same_policy_as_a_direct_comparison` → OPEN — Match repaired and direct refinement reports, preserve the input and reject a changed policy, pin or equivalence replay.
- `minimization_checks_the_entire_pool_before_spending_one_probe` → OPEN — `big/checked_candidate_tests.mkt` rejects bad unqueried rows. Check the calibration optimum first with a negative or duplicate tail and no report, lock or output directory.

## `crates/kamotsu/src/commands/learn/cases/structured.rs`

- `two_hops_resolve_distinct_sources_behind_the_same_neighbor` → OPEN — `structured/scalar_checks.mkt` checks hop reachability. Require the failed one-hop trial to stay unranked and the two-hop fit to match all 25 rows.
- `auto_keeps_the_affine_reduction_when_only_the_root_matters` → OPEN — Require an exact affine trial and a graph encoder for all 24 root-only inputs during automatic selection.
- `attributed_graphs_learn_both_projections_and_reject_misaligned_rows` → OPEN — Recover both signed projections, check 64 benchmark inputs and alternate gather emission, and reject each misaligned feature row.
- `recursive_teacher_trains_on_subtrees_and_validates_only_the_roots` → OPEN — Distinguish the 108 training nodes from the 32 validation roots and check zero subtree error in the postorder fold report.

## `crates/kamotsu/src/commands/learn/cases.rs`

- `lookup_probes_fallbacks_and_validates_the_published_search` → [Single-module lookup](../toolchain/learn/training/lookup-check.sh) — the pinned report for `[0,10,20,20,40,50]` has four direct hits, six probes and zero assumptions. Replay all 70 obligations and match the published source digest without the report. Reject `[0,2,1]` without writing output.

## `crates/kamotsu/src/commands/learn/data.rs`

- `benchmark_cases_cover_both_sides_of_the_diagonal` → OPEN — Check the sorted 256-index benchmark panel, both endpoints, more than 80 points on each side of the diagonal and the unsampled short case.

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

- `uint_is_bounded_and_rejoins_both_words` → OPEN — Reject negative and 2^256 seed coordinates and rejoin both words exactly across the 128-bit boundary and at the maximum.

## `crates/kamotsu/src/commands/learn/feature_emit.rs`

- `saturating_scatter_keeps_previous_round_and_clips_before_offsets` → OPEN — Exercise the attributed scalar emitter with 17 parallel edges, previous-round reads, clipping before offsets and invalid alternative selection.
- `small_graph_gather_matches_scatter_across_the_sixteen_edge_boundary` → OPEN — `writers/graph_cases.mkt` covers hidden networks. Compare attributed gather and scatter at 0, 1, 4, 16, 17 and 63 edges including an invalid endpoint.
- `signed_features_and_clipping_match_the_fitter_at_every_depth` → OPEN — Replay signed node and edge projections at every supported depth with 4 and 65 vertices, comparing emitted code with the attributed fitter.
- `maximum_width_channels_include_signed_terms_and_reject_invalid_dimensions` → OPEN — Compare the eight-channel prediction of 9 and reject missing names, a weight of 3 and a ninth node channel.
- `no_edge_channels_and_constant_isolated_result_preserve_fallback` → OPEN — Verify the isolated constant and fallback paths when the attributed model has no edge features.

## `crates/kamotsu/src/commands/learn/graph_emit.rs`

- `signed_message_passing_matches_the_model_across_depths_and_capacities` → OPEN — Match the scalar graph emitter against fitted signed layers at every tested depth and storage boundary, including fallback value 219.
- `isolated_root_fast_path_requires_a_constant_on_all_readings` → OPEN — `writers/graph_plan.mkt` checks hidden isolation. For scalar graphs, require the constant 15 across all readings and disable the shortcut after mutation.
- `unsafe_scatter_or_readout_coefficients_are_refused` → OPEN — Refuse unsafe scalar scatter and readout coefficients before generating either implementation.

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

- `limit_applies_to_the_worst_observed_batch_average` → OPEN — Enforce the worst batch mean of 2.25 ns, accept an exact boundary and preserve integer precision near the u64 maximum.
- `resource_limits_are_per_call_and_apply_only_to_the_candidate` → OPEN — Enforce candidate-only per-call allocation, requested byte and I/O limits while retaining totals and peak usage.
- `individual_call_limit_includes_both_alternating_orders` → OPEN — Check both alternating orders, a worst call of 9 ns, malformed rows and a mismatched count.

## `crates/kamotsu/src/commands/learn/shape.rs`

- `search_offsets_are_exact_through_the_interpreter` → OPEN — `big/exact.mkt` tests scalar endpoints. Round-trip nested Boolean, i128, usize and full u128 offsets through an interpreter call and reject lossy encodings.
- `search_pool_checks_every_coordinate_and_rejects_floats` → OPEN — `big/checked_candidate_tests.mkt` rejects malformed pools. Verify the complete Boolean, i8 and u64 encoding matrix with signed offsets and float refusals.
- `search_accepts_large_boxes_but_rejects_ineligible_parameters` → OPEN — Test the 256 versus 257 field cutoff, mutable and constrained inputs, empty signatures and mixed-width borrowed arguments together.
- `nested_records_round_trip_through_emitted_source_and_interpreter` → OPEN — Round-trip the nested signed pair through renamed parameters, generated expressions, interpreter results and flattened output.
- `rejects_non_cartesian_domains_and_mismatched_or_oversized_layouts` → OPEN — Check 16-input and eight-output limits, exact reference modes, by-value channel recognition and rejection of non-Cartesian signatures.

## `crates/kamotsu/src/commands/learn/structured/cases.rs`

- `tree_fits_distinguish_subtree_labels_from_root_and_postorder_outputs` → OPEN — `writers/tree_input_tests.mkt` checks teacher rows. Distinguish 146 subtree labels from 40 roots and validate both postorder output layouts.
- `fixed_and_owned_graph_outputs_count_only_live_vertices` → OPEN — Verify root and live-vertex coordinate counts, field order and the selected optimization for fixed and owned outputs.
- `learned_output_counts_allow_skipped_and_repeated_rows` → OPEN — Recover feature zero and threshold five in both command reports, with empty outputs and totals of 32 graph and 48 tree rows.
- `a_flat_match_cannot_hide_rows_assigned_to_the_wrong_input` → OPEN — Exchange lengths zero and one without changing flat bytes, then corrupt one predicted byte and require separate validation failures.
- `tree_sequences_respect_decoded_lengths_step_limits_and_early_stops` → OPEN — Verify autoregressive tree reports for sequence, stream and predicate modes with 759, 1,859 and 58 rows and their exact empty counts.
- `graph_stopping_rules_test_before_emitting_and_keep_full_positions` → OPEN — Check stopping before emission and compare the learned offset 257 with the supplied predicate across all 2,404 rows and input digests.

## `crates/kamotsu/src/commands/learn/structured.rs`

- `native_shortlist_includes_exact_wide_models_even_after_many_reducers` → OPEN — Keep ranks 21, 24, 27 and 30 alongside the first eight native candidates after 20 reducers.
- `correct_roots_cannot_hide_errors_at_other_subtrees` → OPEN — Reject subtree error 3 and admit error 2 at the same exact root, retaining the rejection and accepted model in the trial history.

## `crates/kamotsu/src/commands/learn/synthesis/fit.rs`

- `fits_complete_transition_without_reading_a_body` → OPEN — Infer both mutable results and the return from four transitions, prove the emitted body and refuse a missing post-state.
- `refuses_divergent_post_states_for_the_same_input` → OPEN — Reject an inferred update when the same u64 input 5 has two different next values, 6 and 7.

## `crates/kamotsu/src/commands/learn/synthesis/neighbors.rs`

- `rejoin_preserves_preamble_and_shared_exit` → OPEN — Generate the joined exit once, retain the match preamble and verify exactly one test call and one key write.
- `opposite_orders_are_neighbors_but_stale_opaque_inputs_are_rejected` → OPEN — Generate advance and defer neighbors in order, then reject either schedule if a helper receives an outdated value.

## `crates/kamotsu/src/commands/learn/synthesis/schedules/exits.rs`

- `only_independent_snapshots_and_commits_can_cross_the_test` → OPEN — Check every exit rewrite with an independent limit and with a counter that changes before the decision.

## `crates/kamotsu/src/commands/learn/synthesis/schedules/forks.rs`

- `payload_reads_must_follow_the_last_possible_mutation` → OPEN — Compare split, joined and lifted payload reads with shared and mutating helpers, preserving the last write in each arm.

## `crates/kamotsu/src/commands/learn/synthesis/schedules/guards.rs`

- `guards_precede_arm_work_even_when_fused` → OPEN — Verify all 33 guard variants, short-circuit order, reset before key assignment and the positions of both state reads.
- `arm_guards_preserve_early_effects_and_reject_a_stale_test` → OPEN — Prove arm-local tests with an independent limit and reject stale counter guards while retaining valid alternatives.
- `composed_search_leaves_room_for_all_the_payload_arms` → OPEN — Check that the proposal cap leaves room for every arm of a multi-field return payload.
- `never_lift_effectful_match_input` → OPEN — Suppress guard lifting entirely when a mutable helper computes the match input.

## `crates/kamotsu/src/commands/learn/synthesis/schedules/paths/bridge.rs`

- `either_arm_can_invalidate_a_moved_read` → OPEN — Check both cache and fill writes against paired reads and keep independent first-input captures admissible.

## `crates/kamotsu/src/commands/learn/synthesis/schedules/paths/guarded.rs`

- `captures_must_preserve_live_fields_and_both_exits` → OPEN — Count valid guarded captures across both exits and reject stale counter and fill-field reads.

## `crates/kamotsu/src/commands/learn/synthesis/schedules/paths/hinge.rs`

- `a_saved_predicate_and_a_saved_return_field_can_go_stale_independently` → OPEN — Mutate the saved limit and returned tag independently to test which predicate and result captures become stale.

## `crates/kamotsu/src/commands/learn/synthesis/schedules/paths/inverted.rs`

- `inverted_exits_require_current_reads_on_both_paths` → OPEN — Check inverted exits and recombined results on each path, including mixed valid and invalid window captures.

## `crates/kamotsu/src/commands/learn/synthesis/schedules/paths/offset.rs`

- `the_test_the_payload_and_the_write_have_separate_obligations` → OPEN — Preserve operand order in subtraction and separately invalidate the saved operand, limit and return tag.

## `crates/kamotsu/src/commands/learn/synthesis/schedules/paths/paired.rs`

- `moving_reads_across_an_arm_or_its_call_needs_full_state_proof` → OPEN — Admit only arm operands that remain current across both the match and the helper’s mutations.

## `crates/kamotsu/src/commands/learn/synthesis/schedules/paths/pivot.rs`

- `saved_fields_and_operands_cross_different_writes` → OPEN — Exercise fill writes, cached-arm writes and later operand changes separately for saved tags and expressions.

## `crates/kamotsu/src/commands/learn/synthesis/schedules/paths/separate.rs`

- `separate_reads_still_observe_the_fill_and_the_final_write` → OPEN — Compare separate snapshots across the fill and final write, including an intermediate mutation of the captured field.

## `crates/kamotsu/src/commands/learn/synthesis/schedules/paths/shared.rs`

- `shared_producer_respects_arm_effects_and_commits` → OPEN — Keep the shared producer’s tuple current after a fill and after committing a value used by the return.

## `crates/kamotsu/src/commands/learn/synthesis/schedules/paths/splice.rs`

- `early_operand_and_counter_have_independent_proof_obligations` → OPEN — Change the filled operand and the committed counter separately and reject the corresponding early captures.

## `crates/kamotsu/src/commands/learn/synthesis/schedules/paths/staged.rs`

- `read_must_follow_the_last_effect_on_its_path` → OPEN — Refuse a read lifted past a fill, admit independent reads and reject a predicate that uses a stale limit.

## `crates/kamotsu/src/commands/learn/synthesis/schedules/paths/stride.rs`

- `arm_local_reads_must_observe_their_own_effects` → OPEN — Inspect generated code for delayed arm operands and reject reads that precede a write in their own branch.

## `crates/kamotsu/src/commands/learn/synthesis/schedules/paths/weave.rs`

- `independent_snapshots_preserve_order_and_reject_stale_values` → OPEN — Verify snapshot order and distinguish overwrites in the fill from overwrites at the final assignment.

## `crates/kamotsu/src/commands/learn/synthesis/schedules/paths/whole.rs`

- `whole_captures_respect_branch_effects_and_the_final_store` → OPEN — Check whole-result capture counts and reject values made stale by either branch or the final store.

## `crates/kamotsu/src/commands/learn/synthesis/schedules/paths.rs`

- `captures_observe_each_arm_and_the_final_assignment` → OPEN — Verify operand and guard decisions, reject invalid paired captures and ensure early returns bypass the fill.

## `crates/kamotsu/src/commands/learn/synthesis/schedules/payload.rs`

- `payload_motion_must_preserve_the_value_after_the_write` → OPEN — Check each payload motion with a shared reader and reject all three stale variants with a mutating reader.

## `crates/kamotsu/src/commands/learn/synthesis/schedules.rs`

- `read_and_write_motion_must_preserve_opaque_inputs_and_final_state` → OPEN — Admit match distribution and exit inversion, reject read hoisting and write sinking, and check the four proposals in order.
- `staging_a_write_cannot_reuse_a_pre_call_value` → OPEN — Reject staging across a mutating call and suppress staging for unsupported replacement updates.
- `composed_schedules_rejoin_and_preserve_borrowed_fields` → OPEN — Check bounded composition, borrowed fields, rejoined paths and the accepted and rejected variants after changing a dependency.

## `crates/kamotsu/src/commands/learn/synthesis/superopt.rs`

- `independent_process_thresholds` → OPEN — Check both significance boundaries, 11 versus 12 wins at 95% and 13 versus 14 at 99%.
- `expand_only_admitted_parents_and_bound_unique_work` → OPEN — Start with four proposals, expand only admitted parents 0 and 2 and stop after two further unique proposals.

## `crates/kamotsu/src/commands/learn/synthesis.rs`

- `family_filter_preserves_proposal_order_and_requires_every_name` → OPEN — Filter families without reordering candidates or partially applying an invalid request and verify every requested name is present.

## `crates/kamotsu/src/commands/learn/warm_start/rewrite.rs`

- `edits_only_the_selected_seed_and_reparses_all_strategies` → OPEN — Reparse all four seed strategies and verify the signature, unchanged loop suffix, projection and guard counts.
- `recognizes_arithmetic_guards_and_implicit_returns` → OPEN — Recover the target and candidate from an arithmetic condition and a parenthesized implicit return.
- `projects_only_onto_the_same_ordered_integer_type` → OPEN — Project only matching u64, u128, BigInt and BigUint inputs and suppress the projection for a mixed u32 input.
- `preserves_uint_comparisons_and_word_reads` → OPEN — Preserve qualified and imported U256 comparison and limb reads, reparse each strategy and reject invalid calls and types.
- `refuses_ambiguous_guards_bindings_and_early_exits` → OPEN — Reject shadowed bindings, borrowed targets, ambiguous candidate reads, noncandidate returns and early exits.
