# Learn package test coverage

183 of 194 distinct tests across 29 files remain open. Seven standalone table tests moved from `learn/exact.rs` to the [installed driver check](../toolchain/learn/exact/standalone-check.sh) and [independent fixtures](../toolchain/learn/exact/lex_inputs_test.mkt). One comparison test moved to the [evaluation command check](../toolchain/learn/evaluate_command/command_check.sh). The remaining seven tests in that file still use its shared helpers. Three lookup tests moved to the [training command check](../toolchain/learn/training/lookup-check.sh) after both static and native runs passed with the focused Makoto driver.

The shared `report` helper in `crates/kamotsu/tests/learn.rs` requires a `makoto.learn.v1` report with the selected names and a positive proof obligation count. The exact and minimization suites have their own report checks. The loop refinement tests also call the prover directly.

The [evaluation](../toolchain/learn/evaluate/check.sh), [package review](../toolchain/learn/review/check.sh) and [induction](../toolchain/learn/induction/check.sh) suites check separate parts of these workflows. This map records a source comparison. It does not certify a test run.

## `crates/kamotsu/tests/learn.rs`

- `both_models_compose_without_changing_the_inputs_or_contracts` → OPEN — [`general/package-check.sh`](../toolchain/learn/general/package-check.sh) chains both fits. Still need proof counts, matching source digests and package checks after removing the report.
- `the_fitted_stride_depends_on_the_keys` → [Stride and unseen inputs](../toolchain/learn/training/lookup-check.sh) — verify divisor 13, 96 obligations and the emitted division. The [independent event checker](../toolchain/learn/training/ltrain_lookup_test.mkt) requires observed indices 1, 1 and 2 and distinguishes an allowed alternative from the observed result.
- `malformed_options_and_invalid_keys_publish_nothing` → [Command refusals](../toolchain/learn/training/lookup-check.sh) — the three option errors return 2 with `K0001`. All six invalid key files return 1 with `K0603`. No refusal leaves a report, staging path or package.
- `duplicate_training_keys_keep_their_rank_but_always_defer_to_the_teacher` → [Duplicate keys](../toolchain/learn/training/lookup-check.sh) — match the saved report and command event for divisor 10, three observations, three direct hits and five inputs. Independently replay 96 obligations and check zero assumptions.
- `a_different_channel_and_default_destination_use_the_selected_names` → OPEN — Check default output naming, the pixel parameter, divisor 300 and 65,536 exact inputs in the published package.
- `invalid_fits_and_output_paths_leave_the_input_package_loadable` → OPEN — [`general/publication-check.sh`](../toolchain/learn/general/publication-check.sh) protects paths with `K0001`. Require `K0603`, failed exact fit and pin checks, then reload the input.
- `missing_teachers_and_incompatible_signatures_are_rejected` → OPEN — Refuse a missing tone teacher and a search teacher for the tone target with status 1 and no output.
- `an_unproved_teacher_is_refused_even_when_its_samples_fit` → OPEN — Refuse the unproved teacher with rounding offset 127 despite a fit within one.
- `the_requested_error_budget_cannot_override_a_stronger_postcondition` → OPEN — Enforce the strengthened exact postcondition at 129 and check cleanup of staging files.
- `an_existing_output_directory_is_never_overwritten` → OPEN — [`general/publication-check.sh`](../toolchain/learn/general/publication-check.sh) protects destinations with exit 2. Require exit 1 and preserve the sole `learn.json` sentinel.
- `automatic_search_selects_distinct_models_and_replays_each_contract` → OPEN — Prove and retest the four chained auto fits, including family selection, exhaustive counts and unchanged specs.
- `proof_failure_advances_to_a_different_architecture` → OPEN — Check proof-driven retry from constant to tree and refuse a forced constant. Example-driven retry alone is insufficient.
- `sampled_error_is_distinct_from_proof_and_unseen_inputs` → OPEN — Refuse malformed samples and a one-sided affine fit, then prove the ten-row ReLU fit without claiming exhaustive coverage.
- `sampled_structured_output_restores_signed_array_and_boolean_fields` → OPEN — Prove the signed pair swap with Boolean output and check identical source and reports across two 128-row size fits.
- `accuracy_search_recovers_exact_rounding_while_static_latency_prefers_a_shift` → OPEN — Check static accuracy and latency reports with divisors 257 and 256, accepted first trials and no native timings.

## `crates/kamotsu/tests/learn/automatic.rs`

- `a_teacher_can_generate_named_and_default_targets_in_a_separate_package` → OPEN — Check zero-assumption proofs and appended contracts for both explicit and inferred targets in separate packages.
- `a_lone_teacher_with_examples_in_its_implementation_needs_no_wrapper` → OPEN — Preserve inline examples in the generated target, inherit the teacher contract and run the native package tests.

## `crates/kamotsu/tests/learn/bit_tree.rs`

- `learns_a_nested_word_past_the_numeric_feature_limit` → OPEN — [`bit_tree/check.sh`](../toolchain/learn/bit_tree/check.sh) exercises the Reading layout. Require the missing-samples refusal and proof-bearing report for 512 training rows.
- `automatic_search_prefers_an_affine_projection_on_a_wide_record` → OPEN — Compare default and explicit auto selection on 31 coordinates, then prove and test the selected affine field read.
- `discovery_learns_direct_wires_without_family_trials` → OPEN — [`discover/check.sh`](../toolchain/learn/discover/check.sh) checks direct wires. Require a proved package with no graph nodes or family trials.
- `learned_representation_keeps_a_copied_field_whole` → OPEN — [`representation/check.sh`](../toolchain/learn/representation/check.sh) checks the copied field. Require the proved single-scale representation and excluded report families.
- `induction_learns_a_single_field_read_on_a_wide_record` → OPEN — Prove the single-field program and compare size and learned ranking digests, queries, work and search statistics.
- `memory_learns_a_copied_field_on_a_wide_record` → OPEN — [`memory/wide/check.sh`](../toolchain/learn/memory/wide/check.sh) exercises wide fields. Require the proved memory report with query totals and no other model families.
- `wide_record_search_respects_explicit_overrides` → OPEN — Reject native selection and a forced tree with distinct `K0603` diagnostics on the wide record.
- `counterexamples_catch_a_rare_pair_before_the_independent_panels` → OPEN — [`induction/grid_tests.mkt`](../toolchain/learn/induction/grid_tests.mkt) exercises exhaustive repair. Require the proved byte-pair report with 65,408 queries, 65,536 checks and independent holdout.
- `wide_counterexamples_report_only_the_checked_grid` → OPEN — [`induction/grid_tests.mkt`](../toolchain/learn/induction/grid_tests.mkt) checks partial coverage. Bind actual grid size, calls and one correction to a proved nonexhaustive fit.
- `guided_probes_find_a_full_width_exception_outside_the_validation_panels` → OPEN — [`induction/guided_tests.mkt`](../toolchain/learn/induction/guided_tests.mkt) exercises hints. Test the hidden pair after publication and report two guidance values, one correction and no grid.
- `comparison_feedback_recovers_a_full_width_pair_without_values` → OPEN — [`induction/ordered_tests.mkt`](../toolchain/learn/induction/ordered_tests.mkt) covers comparison feedback. Check the 131,072-query cap and exclude guidance fields in the proved package.
- `comparison_feedback_recovers_three_disjoint_full_width_pairs` → OPEN — Prove three disjoint repairs, omit bit counts and test the positive and cross-pair examples added after publication.
- `one_bit_feedback_recovers_three_disjoint_full_width_pairs` → OPEN — [`induction/bit_teacher_tests.mkt`](../toolchain/learn/induction/bit_teacher_tests.mkt) exercises bit feedback. Prove three repairs, bound bits by calls and run post-publication cross-pair negatives.
- `one_bit_feedback_rejects_input_values_before_publication` → OPEN — Reject `--probe-values` in bit mode with a diagnostic naming opaque mode and no published directory.
- `opaque_probe_values_recover_a_full_width_xor_exception` → OPEN — [`induction/opaque_tests.mkt`](../toolchain/learn/induction/opaque_tests.mkt) checks vocabulary. Refuse duplicate file entries, bind the list digest and verify the published XOR repair.
- `opaque_probes_learn_both_edges_of_a_hidden_u64_interval` → OPEN — Prove both hidden interval edges and report exactly one opaque range guard without guidance counters.
- `exhaustive_cannot_silently_downgrade_on_a_wide_record` → OPEN — Reject exhaustive mode above 16 input bits with `K0603` before writing the wide-record package.

## `crates/kamotsu/tests/learn/counts.rs`

- `sequence_promotes_to_a_raw_feature_sum_and_keeps_position_past_255` → OPEN — Check raw feature sums and positions past 255 in both native trials, then replay finite equivalence.
- `scaled_tree_count_is_independent_of_clipped_hidden_state` → OPEN — Check the tree count of twice the raw sum plus one, including deep execution and domain replay.
- `reject_bad_or_missing_horizons_before_fitting` → OPEN — Reject missing, negative, fractional, string and object steps before stream fitting or publication.
- `graph_edge_counts_apply_a_negative_bias_without_underflow` → OPEN — Verify the biased edge count at zero and above two, including native selection and domain replay.

## `crates/kamotsu/tests/learn/custom_stop.rs`

- `predicate_takes_the_full_position_and_fixes_the_context_width` → OPEN — Prove the inferred guard width and execute the published predicate at positions 0, 256, 257, 258 and 514.
- `tree_calls_guard_with_every_row_and_context_channel` → OPEN — Verify both row and both context arguments of the published tree guard, including native selection and proof replay.
- `refuse_bad_signature_effects_and_wrong_stopping_decisions_before_publication` → OPEN — Check all custom guard diagnostics for missing names, wrong module, type, effects, early termination and width before publication.

## `crates/kamotsu/tests/learn/equivalence_modes.rs`

- `executable_comparisons_require_the_selected_method` → OPEN — Select and replay identity, scalar, control-flow and loop methods separately. Reject a mismatched syntactic claim.
- `automatic_comparison_cannot_skip_replay_by_removing_selection` → OPEN — Reject replay after deleting automatic method selection from the saved comparison.
- `structural_normalization_and_full_state_are_distinct_proofs` → OPEN — Distinguish inverted-guard normalization from semantic full-state proof and replay the mutable parameter claim.
- `a_hidden_mutation_requires_an_explicitly_weaker_claim` → OPEN — Refuse hidden writes under strict modes and bind weaker replay to the exact observed field paths.
- `partial_observations_still_require_equal_returns_and_cannot_enable_tuning` → OPEN — Reject unequal returns under partial observation and refuse tuning with weakened equivalence.

## `crates/kamotsu/tests/learn/exact.rs`

- `an_unbounded_affine_function_is_learned_proved_and_evaluated` → OPEN — Fit and prove the slope `2^900 + 17` and subtraction of `2^4096 − 3`, run native tests, evaluate the saved model and reject output reuse.
- `hidden_boundaries_near_two_to_the_500_are_located_exactly` → OPEN — Recover both piecewise cuts near 2^500 and verify adjacent values and exact cut metadata in the saved package.
- `records_arrays_and_mixed_widths_keep_their_layout` → OPEN — Preserve BigInt arrays, mixed-width records and Boolean branches through exact fitting, native tests and comparison.
- `labeled_examples_keep_quoted_and_bare_numbers_exact` → [Standalone command](../toolchain/learn/exact/standalone-check.sh) — Fit all twelve alternating bare and quoted rows. Check the slope, intercept, split and null bound, then prove, run native tests, build an unreviewed release and evaluate both spellings of `2^5000 + 1`.
- `an_unnamed_table_needs_no_module_in_the_current_package` → [Standalone command](../toolchain/learn/exact/standalone-check.sh) — Fit ten `u128` and `i128` boundary pairs inside a package without `model`. Check the training and holdout errors, counts of retained examples, a second small table, unchanged sources and refusal of the explicit name.
- `unproved_contract_examples_are_named_and_publish_nothing` → [Standalone command](../toolchain/learn/exact/standalone-check.sh) — Generate the original twelve rows and two 300-bit outputs. Require a proved report on success or all four diagnostic fragments and no output package on failure.
- `malformed_tables_publish_nothing` → [Standalone command](../toolchain/learn/exact/standalone-check.sh) — Require status 1, `K0603`, the original diagnostic fragment and no destination on each of [eleven malformed tables](../toolchain/learn/exact/malformed-tables.txt).
- `noisy_examples_report_the_reachable_error_before_publishing` → [Standalone command](../toolchain/learn/exact/standalone-check.sh) — Regenerate all sixty wide observations. Require no package before retry, use the suggested budget, check both measured errors and the null formal bound, and compare the saved and printed reports.
- `predictions_outside_the_result_type_are_clamped_by_the_contract` → [Standalone command](../toolchain/learn/exact/standalone-check.sh) — Fit and prove `scale::up`, check `u64::MAX` in the contract and evaluate the four original inputs from `−2^300` through `2^9000`.
- `preconditions_are_respected_and_failures_are_errors` → OPEN — [Teacher sampling](../toolchain/learn/exact/teacher-check.sh) checks skipped rows, nested failures and bounded enumeration. Still need the published BigUint contract, its evaluation refusals and the 21-point residue fit.
- `comparisons_report_signed_and_absolute_errors` → [Evaluation options and comparisons](../toolchain/learn/evaluate_command/command_check.sh) — Replay the [recorded rows and diagnostics](../toolchain/learn/evaluate_command/recorded/compare.txt) for signed errors, absolute totals, limits 6 and 7, invalid inputs, incompatible signatures and the maximum `u32` input. Build `q` matched all 56 answers in the two groups.
- `a_predeclared_target_keeps_its_contract` → OPEN — Preserve the declared target spec byte for byte, compare saved predictions and reject the default name when already taken.
- `the_published_example_data_learns_and_compares` → [Standalone command](../toolchain/learn/exact/standalone-check.sh) — Fit the published `examples/learn-bigint/observations.json`, compare the record with `learn.json`, and require exact holdout predictions and positive proof counts with no open obligations.
- `the_bigint_walkthrough_runs_as_written` → OPEN — Run every README shell block and match the displayed errors, call counts and resumed search totals.
- `a_private_function_without_a_contract_can_be_measured` → OPEN — Combine private exact fitting, native tests, independent comparison and minimization, including precondition and sealed-target refusals.

## `crates/kamotsu/tests/learn/feature_graphs.rs`

- `generated_feature_graphs_fit_without_observation_files_or_timing` → OPEN — Check 128 generated graphs, signed node and edge weights and absence of native timing in a proved static fit.
- `automatic_selection_uses_both_node_and_edge_channels` → OPEN — Verify both channel weights and 32 exact rows, then execute the emitted model with parallel edges, clipping and oversized inputs.
- `eight_hops_propagate_signed_attributes_on_every_edge` → OPEN — Check 48 exact fits and run the emitted eight-hop model on unseen signed paths and a self-loop.
- `invalid_feature_rows_are_rejected_before_training_or_publication` → OPEN — Reject malformed graph rows and oversized batches with distinct row and total-limit diagnostics and no output.
- `eight_hops_distinguish_walks_of_length_seven_and_eight` → OPEN — Check the learned eight-hop package distinguishes length-seven and length-eight walks on unseen inputs.
- `adaptive_hidden_width_keeps_supply_and_demand_separate` → OPEN — Require width-one rejection, identity propagation at width two, signed readout and two native trials.
- `explicit_hidden_width_works_with_a_single_node_column` → OPEN — Force width three across every trial and execute the single-column relay on an unseen chain.

## `crates/kamotsu/tests/learn/fold_extra.rs`

- `fold_distinguishes_missing_tail_from_a_zero_valued_child` → OPEN — Check tail presence and result as separate features and cross-check reported examples against native execution.

## `crates/kamotsu/tests/learn/function.rs`

- `graph_and_tree_infer_different_deadlines_past_255` → OPEN — Prove learned 257 and 300 offsets and replay identity, allocation and finite modes with the correct native candidates.
- `replay_nested_fusion_with_a_redundant_reservation` → OPEN — Recompute nested fusion depth and elided reservations from unchanged source, then reject altered evidence.
- `repeated_failure_is_distinct_from_an_empty_success` → OPEN — Replay all 264 allocation paths, distinguish repeated failure from empty success and reject changed evidence and behavior.

## `crates/kamotsu/tests/learn/fusion.rs`

- `independent_pooling_loops_fuse_under_both_allocation_policies` → OPEN — Verify two-loop pooling fusion under both allocation policies, including limits, reservation counts and tamper rejection.

## `crates/kamotsu/tests/learn/generalize.rs`

- `unseen_contexts_and_strict_proofs_both_gate_native_selection` → OPEN — [`function/generalize-check.sh`](../toolchain/learn/function/generalize-check.sh) checks held-out predictions. Require proof-gated native trials and replay for symbolic rules.
- `a_rule_that_only_fits_even_training_totals_cannot_pass_the_held_out_domain` → OPEN — Reject the even-only rule on the odd held-out domain with an equivalence counterexample and no output.
- `replay_rederives_the_dependence_from_core` → OPEN — Recompute the two-level dependent fusion from Core and reject a falsified dependency count.

## `crates/kamotsu/tests/learn/independent.rs`

- `learned_lengths_pass_native_selection_and_replay_every_input_in_the_domain` → OPEN — Replay graph and tree lengths after native selection and reject a changed emission threshold.
- `identical_executable_models_replay_for_all_graph_and_tree_inputs` → OPEN — Bind all-input graph and tree proofs to equal canonical Core digests and replay the saved reports.
- `exact_training_cannot_hide_an_unseen_exception_or_publish_an_unproved_model` → OPEN — Reject the unseen exception at 77 under finite and all-input proofs before publication.

## `crates/kamotsu/tests/learn/minimize.rs`

- `full_width_minimum_is_measured_without_editing_or_emitting_a_package` → OPEN — Require the review-pinned three-query prefix, four-query target and unchanged package, then refuse an unrelated unproved assertion.
- `signed_thresholds_and_costs_use_the_declared_return_type` → OPEN — Check the two-call i128 minimum with an explicit threshold, then require a type-minimum stop and null target status by default.
- `supplied_rows_use_original_indices_and_validate_even_unqueried_inputs` → OPEN — [`big/checked_candidate_tests.mkt`](../toolchain/learn/big/checked_candidate_tests.mkt) checks unqueried inputs. Require package indices and costs for machine, sequence and meter cases.
- `synthesis_flags_invalid_limits_and_wrong_objectives_fail_closed` → OPEN — Distinguish all 16 option errors from an invalid unsigned threshold and an unsupported objective, with no result event.
- `bounds_pin_context_and_allow_arbitrary_full_width_intervals` → OPEN — Verify a pinned context and the top two u128 values, then reject malformed bounds with package status 1.
- `open_search_finds_distant_minima_with_exact_large_costs` → OPEN — Run both distant signed and unsigned minima within 32 calls and check exact targets in the package report.
- `big_defaults_distinguish_zero_from_a_type_minimum` → OPEN — Report distinct BigUint zero and unbounded BigInt defaults, including the three-call negative target.
- `big_bounds_pool_and_thresholds_preserve_low_bits_and_sign` → OPEN — Bind exact large spans, signed thresholds and original pool index two to package observations.
- `big_search_rejects_lossy_or_out_of_domain_values_before_querying` → OPEN — [`big/checked_candidate_tests.mkt`](../toolchain/learn/big/checked_candidate_tests.mkt) validates values. Require correct usage and data statuses for lossy limits, negative bounds and malformed unqueried rows.
- `a_saved_search_continues_the_uninterrupted_sequence` → OPEN — [Command checks](../toolchain/learn/command-check.sh) inspect 12 rows, compare every observation, check the best index and refuse a missing filename. Still require package saves after three then nine calls to match one uninterrupted run, zero-call reuse and overwrite refusal.
- `new_bounds_keep_only_the_saved_measurements_inside` → OPEN — Replay narrowed then widened bounds and account for excluded rows and all 14 recovered observations.
- `altered_or_mismatched_saves_are_rejected` → OPEN — [Trace validation](../toolchain/learn/big/saved_tests.mkt) and [command checks](../toolchain/learn/command-check.sh) cover malformed input, truncation and missing files with `K0603`. Still require package identity and signature checks, best-row rechecks and resume and save failures.
- `saved_candidate_lists_need_the_same_candidates` → OPEN — Resume all five original indices for scalar, big and sequence pools and refuse missing or changed candidate lists.
- `guides_propose_inputs_but_only_the_objective_is_reported` → OPEN — Check three guide strategies and refuse direct, indirect, wrong-arity and absent guides while reporting only objective scores.
- `an_endless_descent_is_reported_as_evidence` → OPEN — Verify package descent evidence after 24 calls and its absence at the bounded minimum of −10,000.

## `crates/kamotsu/tests/learn/outputs.rs`

- `graph_output_shapes_preserve_order_padding_and_all_channels` → OPEN — Check zero-assumption proofs, two native trials and unseen padded array and record values in vertex order.
- `malformed_output_rows_never_publish` → OPEN — Reject a supplied root, 65 nodes and an invalid endpoint with `K0603` before publishing graph output.
- `vector_folds_have_room_for_sixteen_payloads_in_addition_to_links` → OPEN — Fit all 16 payload fields beside child links and verify width two and zero subtree error in the proved model.
- `folded_vectors_disambiguate_equal_subtrees_at_unseen_depth` → OPEN — Refuse the narrow fold, compare three native trials and execute the selected model at unseen depth for result 130.

## `crates/kamotsu/tests/learn/owned_outputs.rs`

- `owned_graph_rows_have_no_padding_and_follow_vertex_indices` → OPEN — Check native compact-buffer selection and unpadded node order for every owned result shape.
- `learned_tree_streams_are_postorder_and_stack_safe` → OPEN — Check 146 training nodes, native reservation selection and postorder values on a deep tree without stack growth.
- `mismatched_teacher_length_never_publishes` → OPEN — Require the one-node teacher length diagnostic and no published package on mismatch.
- `fallible_graph_inference_returns_an_error_on_allocation_failure` → OPEN — Inject first-allocation failure into the native-selected fallible graph and verify one allocation and the error variant.
- `tree_record_outputs_preserve_named_fields_at_width_four` → OPEN — Check named have and want fields at hidden width four after native selection on 40 rows.

## `crates/kamotsu/tests/learn/predicate.rs`

- `predicate_native_selection_checks_every_held_out_length_and_byte` → OPEN — Check both native candidates, all held-out steps and coordinates, and the differing second-allocation failure behavior.
- `success_proof_replays_and_cannot_be_promoted_to_strict_equivalence` → OPEN — Replay the successful-allocation claim, count two versus one reservations and reject promotion to strict equivalence.
- `a_changed_guard_outside_training_blocks_success_and_finite_proofs` → OPEN — Reject the unseen guard mutation under both successful-allocation and finite proof modes.
- `successful_reservations_still_have_to_cover_every_push` → OPEN — Reject an uncovered push with `K0201` even when successful allocation is assumed.
- `a_nonmonotone_bit_test_survives_native_emission_and_replay` → OPEN — Verify the emitted bit-two predicate, both native trials and saved finite proof replay.

## `crates/kamotsu/tests/learn/refine_contracts.rs`

- `different_helper_sequences_need_checked_equations_and_replay_their_digests` → OPEN — Require checked helper equations, two distinct 64-character digests and replay rejection after digest substitution.
- `helper_state_must_be_specified_and_match_even_when_results_agree` → OPEN — Reject omitted or changed helper writebacks even for identical return values.
- `opaque_loop_calls_share_results_and_writebacks_under_nested_guards` → OPEN — Share opaque results and writes across nested guards, then reject wrong arguments and stale mutable state.
- `different_mutating_loop_calls_need_checked_writeback_equations` → OPEN — Require both mutating helper contracts and reject a lost writeback in the inductive loop proof.
- `checked_boolean_guard_matches_a_direct_loop_test` → OPEN — Compare an equation-backed Boolean helper to the direct guard and verify its digest and negative controls.

## `crates/kamotsu/tests/learn/refine_loops.rs`

- `induction_derives_the_guard_bound_and_checks_the_terminal_step` → OPEN — Derive the loop bound, check two return paths and reject unsupported strict gain.
- `strict_gain_requires_a_real_positive_trip_and_handles_zero_trips` → OPEN — Restrict strict witness bits to a real positive trip count and reject reversed or incorrect zero-trip behavior.
- `impossible_accumulator_values_cannot_supply_strict_witnesses` → OPEN — Accept behavioral refinement but reject strict witnesses drawn from unreachable accumulator values.
- `repeated_savings_preserve_mutable_state_and_reject_step_regression` → OPEN — Verify per-step savings without inventing absolute maxima and reject reversed cost or changed final state.
- `a_matching_nonterminating_back_edge_cannot_give_a_vacuous_proof` → OPEN — Refuse strict refinement when both loops share the same nonterminating back edge.
- `conditional_steps_keep_each_terminal_outcome_separate` → OPEN — Track all three terminal paths and require a strict witness beyond the lowest input bit.
- `regression_in_a_nonterminal_branch_is_checked_on_every_step` → OPEN — Detect the step regression confined to an intermediate iteration and accept the reverse comparison.
- `progress_must_have_the_same_direction_across_all_branches` → OPEN — Reject a strict proof when different branches advance the induction variable in opposite directions.
- `nested_full_state_checks_three_levels_of_mutable_carry` → OPEN — Check mutable parameter two across three loop levels and reject divergent carry under both proof modes.
- `nested_calls_compare_the_callee_arguments_and_mutable_prestate` → OPEN — Match the opaque callee, arguments and state before every nested call, rejecting changed inputs.
- `strict_nested_gain_requires_both_loops_and_every_opaque_reply` → OPEN — Require a witness entering both loops for every opaque reply and reject a changed zero-trip reset.
- `an_arbitrary_inner_predecessor_is_not_a_strict_witness` → OPEN — Disallow arbitrary inner predecessors as strict witnesses even when the behavioral relation holds.
- `nested_costs_check_nonterminal_branches_and_real_savings` → OPEN — Prove actual nested write savings and detect a step regression only when both loops continue.
- `outer_progress_cannot_hide_a_stalled_inner_loop` → OPEN — Distinguish a progressing nested proof from one with a stalled inner loop under both modes.
- `nested_refinement_charges_all_rounds_for_absolute_ceilings` → OPEN — Charge all three fully executed loops and test exact and one-short deadlines and resource limits.
- `dynamic_array_loans_check_each_index_and_write_back_to_the_same_element` → OPEN — Check dynamic index bounds and opaque writeback to the same array element on each iteration.
- `mutating_guard_updates_are_visible_on_zero_trips_and_repeated_checks` → OPEN — Account for mutable guard calls on entry and recheck, including zero trips and changed final state.
- `nested_early_exits_do_not_resume_the_wrong_continuation` → OPEN — Track both exit continuations and reject strict gain when an opaque reply can force a common return.
- `opaque_enum_branches_preserve_return_payloads_and_reject_lane_changes` → OPEN — Preserve enum payloads through two loop levels and reject changes to the selected lane.
- `repeated_visits_get_independent_answers_even_across_continue` → OPEN — Use independent opaque replies on repeated visits across continue and reject a correlated comparison.
- `counted_visits_charge_the_helper_once_per_inner_iteration` → OPEN — Charge exactly six matched helper calls and accept 42 I/O bytes while refusing 41.

## `crates/kamotsu/tests/learn/refine_policy.rs`

- `order_laws_cover_unreachable_outcomes_and_distinguish_ties` → OPEN — Check preorder, partial order, total preorder and total order laws beyond reachable results, including ties.
- `composition_checks_each_edge_and_certifies_transitivity` → OPEN — Certify both links through the middle function and reject invalid or nontransitive composition.
- `a_state_predicate_relaxes_only_the_selected_mutable_argument` → OPEN — Apply the state predicate only to parameter zero, preserve result equality and check the strict witness.
- `every_resource_metric_charges_statements_and_opaque_calls` → OPEN — Check statement and opaque call charges of 19 ns, 25 memory bytes, 37 allocations and 47 I/O bytes, then lower each limit by one.
- `one_strict_link_suffices_but_a_chain_of_ties_stays_weak` → OPEN — Check strict gain in either link, reject a chain of ties and verify the separate deadline witness.

## `crates/kamotsu/tests/learn/refine_search.rs`

- `repairs_a_timeout_without_relaxing_the_claim_or_editing_the_source` → OPEN — Synthesize a timeout repair without source edits, bind search attempts to the strict proof and reject a tie-only policy.
- `checks_each_implementations_own_answers_and_binds_the_rows_separately` → OPEN — Bind four timing rows separately from proof inputs and verify each implementation’s own answers and resource ceilings.
- `measures_fresh_mutable_transitions_under_a_state_predicate` → OPEN — Measure fresh state on three rows, check accepted write replacements and replay the selected state predicate.

## `crates/kamotsu/tests/learn/refinement.rs`

- `retrieval_requires_a_valid_result_and_preserves_successes` → OPEN — Preserve earlier retrieval successes and require a nonzero strict witness, pinned predicates and tamper rejection.
- `strict_improvement_needs_a_real_input_even_with_opaque_calls` → OPEN — Reject improvement dependent on one opaque reply and refuse predicates that inspect the helper.
- `deadlines_and_pointwise_costs_make_different_claims` → OPEN — Distinguish pointwise step and branch regressions from absolute deadlines and verify replay pins.
- `pareto_requires_every_objective_and_a_strict_improvement` → OPEN — Require every predicate and cost objective to hold and at least one to improve strictly.
- `mutable_state_remains_part_of_every_refinement` → OPEN — Reject changed mutable state across behavioral and timed checks and account for writes under cost refinement.
- `incomplete_or_mixed_requests_publish_nothing` → OPEN — Reject all 13 incomplete, duplicated and incompatible refinement requests without publishing.
- `trusted_policy_survives_candidate_edits_and_rejects_fresh_weaker_proofs` → OPEN — Keep the policy digest stable across candidate edits and reject a freshly proved weaker policy and the input-42 regression.
- `deadlines_are_absolute_and_recovery_requires_a_witness` → OPEN — Check absolute deadlines separately from recovery and require a real missed-deadline witness.
- `pareto_rejects_extensionally_equal_objectives` → OPEN — Reject a Pareto request using two differently named predicates with identical behavior.

## `crates/kamotsu/tests/learn/semantic_state.rs`

- `synthesis_replaces_a_wrong_mutable_body_and_publishes_a_replayable_proof` → OPEN — Replace the faulty mutable body, independently recompute native selection from batches and replay the full-state claim.
- `synthesis_requires_all_input_semantics_and_valid_timing_rows` → OPEN — Require all-input semantic synthesis and validate timing and tie rows before publication.
- `replay_semantic_state_and_reject_changed_observations` → OPEN — Recompute semantic state evidence and reject changes to helper identity, final state and returned observations.
- `native_latency_preserves_the_replayable_state_claim` → OPEN — Bind six native flag trials to the same replayable state proof and verify shared measurements and tie handling.
- `native_latency_rejects_weaker_claims_and_unobserved_changes` → OPEN — Reject weaker claims, invalid tie panels and changes to results or state invisible on timing rows.
- `synthesizes_joint_outputs_and_refuses_an_overfit_update` → OPEN — Prove both mutable writes and the return together and refuse a one-row overfit.
- `focused_search_requires_each_family_and_replays_the_winner` → OPEN — Reject a missing requested schedule family and replay the winner of an invert-exit-only search.

## `crates/kamotsu/tests/learn/sequence.rs`

- `native_selection_measures_generated_rows_and_replays_complete_finite_proofs` → OPEN — Verify both native decoder trials against generated sequences and replay lengths, empty outputs and all coordinates.
- `all_inputs_recomputes_scalar_equivalence_inside_loops_and_recursion` → OPEN — Recompute all-input scalar proofs through recursion and loops and reject forged region counts.
- `unseen_threshold_error_blocks_publication_without_a_domain` → OPEN — Reject an unseen threshold difference with distinct all-input and finite-domain diagnostics and no output.
- `fallible_decoder_uses_the_whole_graph_and_propagates_allocation_failure` → OPEN — Check whole-graph decoding and first-reservation failure after native selection and finite replay.

## `crates/kamotsu/tests/learn/shapes.rs`

- `latency_compares_verified_native_models_over_identical_rows` → OPEN — Require multiple proved candidates timed on the same 256 rows, validate winner rank and run native package tests.
- `ordered_slice_fold_distinguishes_permutations_and_keeps_the_length_guard` → OPEN — [`dynamic/package-check.sh`](../toolchain/learn/dynamic/package-check.sh) exercises drops and the length boundary. The selected fold still needs a proof with zero assumptions.
- `compose_sequences_graphs_and_a_deep_network_then_run_unseen_cases` → OPEN — [`dynamic/package-check.sh`](../toolchain/learn/dynamic/package-check.sh) chains sequence and graph fits. Add native fused-reduction selection, the deep model and proof checks on the combined package.
- `linked_records_compare_guarded_and_direct_implementations` → OPEN — [`records/check.sh`](../toolchain/learn/records/check.sh) checks linked records. Compare guarded and direct bodies under native selection and replay the package tests.
- `binary_tree_features_distinguish_left_from_right` → OPEN — [`records/check.sh`](../toolchain/learn/records/check.sh) fits tree projections. Require native selection of direct fields, unchanged specs and native tests.
- `signed_vectors_use_only_endpoints_and_handle_empty_inputs` → OPEN — [`dynamic/package-check.sh`](../toolchain/learn/dynamic/package-check.sh) checks all 256 rows, signed endpoints and empty vectors. Require the two native trials and proved report.
- `missing_native_tools_stop_publication_unless_static_selection_is_requested` → OPEN — Require status 3 and `K0603` with missing tools, then prove the static fit has no native trial.
- `two_hops_distinguish_graphs_with_identical_root_neighborhoods` → OPEN — Reject one hop and prove the two-layer automatic graph model before running native tests.
- `four_hops_relay_a_reading_on_unseen_chains_and_cycles` → OPEN — Reject the shorter graph model and verify 12 exact rows plus unseen chains and cycles after four-hop fitting.
- `shared_tree_rule_handles_unseen_depth_and_both_branches` → OPEN — Check the decreasing self-contained fold, subtree errors, formatting, native tests and unseen branch results.
- `explicit_fold_accepts_training_trees_beyond_the_fixed_path_limit` → OPEN — Reject the bounded affine fit, then prove a 126-node explicit fold across 33 inputs.
- `incompatible_structured_modes_and_invalid_hops_are_rejected` → OPEN — Refuse the four inconsistent sequence architecture, hop and hidden-width combinations with `K0603` and no output.

## `crates/kamotsu/tests/learn/stop.rs`

- `stopping_rules_match_unseen_inputs_and_native_selection_respects_the_proof` → OPEN — Require two native trials, replay all graph and tree coordinates at 0, 1 and 257 steps and reject changed evidence.
- `loop_proofs_replay_unrolling_and_peeling_and_reject_forged_counts` → OPEN — Recompute loop unroll and peel counts from distinct Core bodies and reject altered counts.
- `a_fault_in_only_the_second_copy_blocks_both_proofs` → OPEN — Block publication for a fault confined to the second loop copy under both finite and all-input proofs.
- `a_rising_byte_can_stop_at_the_graph_context_without_a_steps_argument` → OPEN — Verify a before-emit context comparison with limit 4096, two native trials and domain replay without a steps parameter.
- `capped_prefixes_alone_cannot_identify_a_stop` → OPEN — Refuse capped-only training with the safety-limit diagnostic and no package.
- `a_cyclic_decoder_reserves_only_for_accepted_rows_and_propagates_failure` → OPEN — Replay 60 cases, then inject first-allocation failure and verify that zero accepted rows make no allocation.

## `crates/kamotsu/tests/learn/stream.rs`

- `native_stream_selection_covers_every_graph_or_tree_at_each_requested_length` → OPEN — Compare both native stream candidates, replay rows and bytes at three horizons and reject changed evidence.
- `control_equivalence_replays_swapped_and_nested_stream_branches` → OPEN — Recompute symbolic regions and branch counts for swapped and nested control flow and reject altered evidence.
- `wrong_result_in_unseen_nested_arm_blocks_both_stream_proofs` → OPEN — Reject a wrong return in an unseen nested branch under both proof modes without publication.

## `crates/kamotsu/tests/learn/warm_start.rs`

- `learns_a_start_and_measures_complete_searches_on_separate_rows` → OPEN — Prove the warm start, preserve the search loop and compare step totals on 13 rows separate from the 51 seed rows.
- `a_bad_guess_cannot_bypass_a_bound_even_when_all_training_rows_allow_it` → OPEN — Reject a direct guess and emit the input-bound check despite all five selected rows admitting the guess.
- `no_speedup_or_unsupported_search_publishes_nothing` → OPEN — Refuse both an unimproved constant seed and an unsupported search with distinct diagnostics and no output.
- `native_times_each_input_with_the_real_loop_and_checks_both_outputs` → OPEN — Time complete searches on four inputs and independently check the mean of per-input medians and speedup.

## `crates/kamotsu/tests/learn/warm_wide.rs`

- `exact_machine_and_signed_searches_preserve_all_digits` → OPEN — Prove exact seeds near the u64 and u128 maxima and `−2^350`, then verify step savings on two rows withheld from each fit.
- `native_warm_start_at_four_hundred_bits` → OPEN — Prove the unsigned warm start near `2^400`, check exact results and require positive per-row native timings.
- `uint_is_one_unsigned_coordinate_per_parameter` → OPEN — Keep each U256 argument as one coordinate and verify the eight-row fit and two withheld complete searches.
- `generated_wide_rows_are_split_before_fitting` → OPEN — Check that 32 generated signed rows split into 25 training and seven selection rows before fitting.
- `learns_a_fractional_slope_above_machine_precision` → OPEN — Verify the exact affine divisor of two and every selected result for targets above machine precision.
- `rejects_out_of_range_arguments_and_excess_seed_error` → OPEN — Reject u64 and u128 overflow, negative BigUint and excessive seed error with distinct diagnostics and no output.
- `legacy_u64_can_learn_a_residual_from_a_smaller_threshold` → OPEN — Prove the legacy u64 residual without emitting BigInt and independently check saturating subtraction.
