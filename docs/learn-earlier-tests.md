# Learn test coverage at `ba7a73b93`

This index accounts for 804 tests by their original file and function
name. Four maps describe 464 of them. The 340 entries below cover the
earlier ports and the remaining Lean package cases. One of those entries
explains how the package runner replaced a guard in the former test
harness. A case can run more than once.

| Suite | Existing map | Additional entries | Total |
| --- | ---: | ---: | ---: |
| [Learn library](learn-library-tests.md) | 87 | 292 | 379 |
| [Command](learn-command-tests.md) | 159 | 33 | 192 |
| [Package](learn-package-tests.md) | 194 | 3 | 197 |
| [Core equivalence and Lean](learn-equivalence-tests.md) | 24 | 12 | 36 |

The headings give historical paths at `ba7a73b93`. Each link points to
the current check. Where a row gives only a file, its Makoto test keeps
the original name. Some checks exercise several cases in one run.

The [retirement tracker](rust-retirement.md) records the comparisons and
their inputs. The [minimizer tests](../toolchain/learn/check.sh),
[block tests](../examples/learn-minimize/scaling/overhead/test.sh) and
[arbitrary-precision checks](../examples/learn-minimize/scaling/big/check.sh)
build separate test programs. The [induction study](../toolchain/learn/induction/check.sh)
includes the teacher fixture. The [counterexample study](../toolchain/learn/induction/multiple-check.sh)
also checks the bounded parity calculation.

## `crates/kamotsu/src/commands/learn/cases.rs`

- `publication_cannot_create_package_inputs_or_replace_existing_files` → [`general/publication-check.sh`](../toolchain/learn/general/publication-check.sh) — The publisher rejects protected source, proof, lock and manifest paths, accepts a vacant sibling and preserves an existing file byte for byte.
- `sealed_teacher_and_target_must_be_distinct_and_eligible` → [`general/publication-check.sh`](../toolchain/learn/general/publication-check.sh) — The sealed tone fixture rejects its own name, a different module and both missing and ineligible lookup keys without publishing.

## `crates/kamotsu/src/commands/learn/cases/numeric.rs`

- `feature_use_includes_hidden_units_and_tree_children` → [`general/parameter_tests.mkt`](../toolchain/learn/general/parameter_tests.mkt) — The model tests compare active columns and exact parameter JSON for deep and ReLU networks, nested and boosted trees, and a constant.

## `crates/kamotsu/src/commands/learn/dynamic/tests.rs`

- `graph_reductions_match_in_both_directions` → [`dynamic/check.sh`](../toolchain/learn/dynamic/check.sh) — Generated Core replays both edge directions on 32 graphs per type with eight columns for i8 and bool and six for i32.
- `sequence_reductions_match_for_empty_signed_boolean_and_wide_elements` → [`dynamic/check.sh`](../toolchain/learn/dynamic/check.sh) — Four signatures replay 24 sequences apiece, checking empty rows, extrema and the narrower feature set for u32.

## `crates/kamotsu/src/commands/learn/equivalence/failures.rs`

- `failures_can_change_the_number_of_later_allocations` → [`writers/prefixes.mkt`](../toolchain/learn/writers/prefixes.mkt) — The retry walk matches all five failure prefixes and the first-failure walk counts 91 paths for 90 queries.

## `crates/kamotsu/src/commands/learn/equivalence/tests.rs`

- `domain_schema_is_strict_and_rejects_vacuous_domains` → [`writers/equivalence/check.sh`](../toolchain/learn/writers/equivalence/check.sh) — The domain reader refuses duplicate keys, invalid limits, missing or extra fields and empty or repeated values, then round-trips a valid graph.
- `even_equal_results_fail_when_the_contract_fails` → [`writers/equivalence/check.sh`](../toolchain/learn/writers/equivalence/check.sh) — The `contract_bad` comparison fails its postcondition even though both functions return empty vectors.
- `graph_covers_each_feature_independently_without_edges` → [`writers/equivalence/check.sh`](../toolchain/learn/writers/equivalence/check.sh) — The `features` fixture enumerates 20 distinct edgeless graphs, including swapped coordinates, and reports zero output coordinates.
- `graph_enumerates_ordered_edges_features_and_empty_rows_ignoring_capacity` → [`writers/equivalence/check.sh`](../toolchain/learn/writers/equivalence/check.sh) — The `graph` comparison checks 306 unique inputs including ordered parallel loops, 300 output rows and 600 coordinates despite different allocation behavior.
- `graph_mutations_report_a_new_case_and_check_exact_lengths` → [`writers/equivalence/check.sh`](../toolchain/learn/writers/equivalence/check.sh) — The short and skipped outputs report missing rows and the zeroed output first disagrees at row zero when value 9 enters the domain.
- `horizons_form_a_checked_cartesian_product_and_appear_in_counterexamples` → [`writers/equivalence/check.sh`](../toolchain/learn/writers/equivalence/check.sh) — Graph and tree cases cross each input with 0, 257 and the maximum unsigned word, reject invalid step sets and report the failing step.
- `oversized_domains_are_rejected_before_enumeration` → [`writers/equivalence/check.sh`](../toolchain/learn/writers/equivalence/check.sh) — The 16-node graph and tree requests both report the 65,536-case limit before enumeration.
- `shared_outcomes_cover_asymmetric_allocations_and_trees` → [`writers/equivalence/check.sh`](../toolchain/learn/writers/equivalence/check.sh) — Shared allocation outcomes give 612 paths across 306 graphs and expose a tree allocation failure confined to the candidate.
- `tree_covers_all_ordered_shapes_payloads_and_boolean_values` → [`writers/equivalence/check.sh`](../toolchain/learn/writers/equivalence/check.sh) — The tree cases count 356 unique binary trees and 14 unary trees, then check a negative signed payload and reject an out-of-range byte.

## `crates/kamotsu/src/commands/learn/hidden_emit/tests.rs`

- `a_delay_line_forgets_isolated_inputs_after_two_hops` → [`writers/graph_plan.mkt`](../toolchain/learn/writers/graph_plan.mkt) — The delay line has constant isolated output zero after two hops and loses that guarantee when shortened to one.
- `cross_channel_cancellation_retains_large_parallel_sums` → [`writers/graph_cases.mkt`](../toolchain/learn/writers/graph_cases.mkt) — The `cancellation` replay recovers 42 by subtracting two totals above 65,535 across 300 parallel edges and one extra input.
- `isolation_depends_on_self_weights_and_preserves_endpoint_checks` → [`writers/graph_cases.mkt`](../toolchain/learn/writers/graph_cases.mkt) — The `isolation` cases check output 62 before a self-weight change and 90 afterward, preserving endpoint guards in both networks.
- `malformed_shapes_and_weights_do_not_emit` → [`writers/graph_writer.mkt`](../toolchain/learn/writers/graph_writer.mkt) — The scalar writer refuses a missing argument, a weight of −3 and a missing node projection, with valid controls.
- `recurrent_crossed_updates_read_the_previous_vector` → [`writers/graph_cases.mkt`](../toolchain/learn/writers/graph_cases.mkt) — The `crossed` case replays five synchronous channel rotations on graphs of 4, 64 and 65 nodes.
- `signed_outputs_share_eight_layers_at_a_root_and_every_vertex` → [`writers/graph_replay.mkt`](../toolchain/learn/writers/graph_replay.mkt) — The eight-hop ring checks three signed readouts at the root and every vertex, including the zero-padded fourth slot.
- `signed_projections_parallel_edges_and_invalid_endpoints_at_all_depths` → [`writers/graph_cases.mkt`](../toolchain/learn/writers/graph_cases.mkt) — The `signed_depths` cases replay parallel edges with signed node and edge projections at depths one through eight, then add an invalid source.
- `two_hop_gather_crosses_the_sixteen_edge_boundary` → [`writers/graph_cases.mkt`](../toolchain/learn/writers/graph_cases.mkt) — The `boundary` replay exercises 0, 1, 3, 16 and 17 edges and rules out gather after adding a second-layer self-weight.

## `crates/kamotsu/src/commands/learn/minimize/trace.rs`

- `a_saved_value_must_fit_the_declared_types` → [`big/saved_tests.mkt`](../toolchain/learn/big/saved_tests.mkt) — Typed replay distinguishes an unbounded i8 axis from a saved measurement of 5 above the output limit of 4.
- `written_measurements_read_back_exactly` → [`big/checkpoint_cases.mkt`](../toolchain/learn/big/checkpoint_cases.mkt) — The writer reads back the empty trace and each of three rows, retaining the guide, excluded row and first occurrence of the tied minimum of −3 × 2⁵⁰⁰⁰.

## `crates/kamotsu/src/commands/learn/recursive.rs`

- `branches_keep_their_positions_and_guard_unobserved_paths` → [`records/check.sh`](../toolchain/learn/records/check.sh) — The branch replay returns 4, 10, 23 and 33 in their original positions and falls back to 900 on an unseen child path.
- `coordinate_budget_applies_to_the_union_of_observed_paths` → [`records/check.sh`](../toolchain/learn/records/check.sh) — Each five-node chain fits alone and their 17-column union triggers the 16-coordinate diagnostic.
- `malformed_or_unrepresentable_nodes_are_rejected_before_training` → [`records/panel_tests.mkt`](../toolchain/learn/records/panel_tests.mkt) — Required records reject missing, mistyped, extra or out-of-range fields and accept five nested nodes but refuse six.
- `optional_nodes_preserve_zero_presence_and_fall_back_at_depth` → [`records/check.sh`](../toolchain/learn/records/check.sh) — The optional-node replay distinguishes absence from a present zero, returns 0, 1 and 2 for known shapes and falls back to 700 at greater depth.

## `crates/kamotsu/src/commands/learn/rows.rs`

- `fallible_predictions_require_success_and_exact_row_shape` → [`writers/labels.mkt`](../toolchain/learn/writers/labels.mkt) — The result decoder preserves the four labels of two valid rows, accepts empty success and rejects errors, wrong counts, types and widths.
- `sequence_labels_can_cross_byte_boundaries` → [`writers/labels.mkt`](../toolchain/learn/writers/labels.mkt) — Appending sequences of 255 and 256 bytes preserves 511 labels, rejects a mismatched learned length and accepts an empty sequence.

## `crates/kamotsu/src/commands/learn/structured/outputs.rs`

- `only_active_vertices_become_training_rows` → [`writers/labels.mkt`](../toolchain/learn/writers/labels.mkt) — Only the two active vertices append labels in row order, while nonzero padding and short or long columns are refused.
- `rooted_records_keep_field_order_and_type_identity` → [`writers/labels.mkt`](../toolchain/learn/writers/labels.mkt) — The rooted record yields 10 followed by 3 and rejects both another record identity and an array holding the same bytes.

## `crates/kamotsu/tests/lean_full_state.rs`

- `alignment_records_which_side_takes_each_step` → [`lean-state-loops.sh`](../toolchain/package-tests/lean-state-loops.sh) — Check that the alignment advances one side once and the other side twice.
- `early_return_keeps_every_field_and_every_mutable_parameter` → [`lean-state-helpers.sh`](../toolchain/package-tests/lean-state-helpers.sh) — Change one field on an early return that depends on an opaque reply and require Lean to reject the comparison.
- `explicit_mode_requires_all_and_a_pinned_checker` → [`lean-state-modes.sh`](../toolchain/package-tests/lean-state-modes.sh) — Refuse an absent checker, an observed result and a domain restricted to successful calls. Check that no proof directory appears.
- `generation_never_certifies_itself_or_specializes_a_helper` → [`lean-state-helpers.sh`](../toolchain/package-tests/lean-state-helpers.sh) — Keep the theorem unchanged when only the opaque helper body changes. A new write must change the theorem.
- `kernel_checks_different_loop_boundaries` → [`lean-state-loops.sh`](../toolchain/package-tests/lean-state-loops.sh) — Compare unrolled, peeled and nested loops and reject changed call order or a changed final write.
- `large_array_preserves_opaque_writeback_and_checks_last_byte` → [`lean-state-large.sh`](../toolchain/package-tests/lean-state-large.sh) — Use a 4,097-byte state and alter its final byte after an opaque call.
- `large_arrays_stay_compact_across_opaque_calls_and_nested_writes` → [`compare_command/pairs.sh`](../toolchain/learn/compare_command/pairs.sh) — The `large_state` pair checks 4,129 input coordinates, vector types and the write at index 4,095.
- `large_byte_literal_elaborates_with_unequal_halves` → [`lean-state-literal.sh`](../toolchain/package-tests/lean-state-literal.sh) — Send a 4,097-byte literal to Lean as two halves of unequal lengths.
- `native_lean_requires_all_and_a_pinned_checker` → [`lean-state-modes.sh`](../toolchain/package-tests/lean-state-modes.sh) — Reject unsupported native modes before looking for Lean and refuse a missing checker without publishing.
- `native_synthesis_and_tuning_preserve_lean_full_state` → [`lean-state-native.sh`](../toolchain/package-tests/lean-state-native.sh) — Check that native ranking selects a proved candidate and preserves the full-state report.
- `nested_opaque_calls_and_full_state_replay` → [`lean-state-nested.sh`](../toolchain/package-tests/lean-state-nested.sh) — Replay the nested comparison and reject changed evidence, a changed mode or an extra write.
- `pinned_lean_is_required_for_the_end_to_end_test` → [`check.sh`](../toolchain/package-tests/check.sh) — The former test guarded the Rust test runner. The package runner reports a missing Lean 4.30.0 as a skip and returns status 3.

## `crates/kamotsu/tests/learn/automatic.rs`

- `incompatible_options_bad_labels_and_unfit_data_publish_nothing` → [`general/package-check.sh`](../toolchain/learn/general/package-check.sh) — Eight incompatible option pairs exit with status 2 and four invalid or unfit tables return K0603 without publishing a package.
- `inferred_names_do_not_replace_an_existing_body_and_review_pins_still_apply` → [`general/package-check.sh`](../toolchain/learn/general/package-check.sh) — The inferred `model::predict` name cannot overwrite a function, the old review pin blocks a new declaration and the unpinned fit adds `predict_learned`.

## `crates/kamotsu/tests/learn/shapes.rs`

- `malformed_dynamic_inputs_do_not_publish_a_model` → [`dynamic/package-check.sh`](../toolchain/learn/dynamic/package-check.sh) — A byte overflow, 4,097 readings, invalid edge or root indices, an incomplete edge and an empty nested node each produce K0603 with no package.

## `crates/makoto-learn/src/bit_tree.rs`

- `balanced_interaction_and_partial_bitmap` → [`bit_tree/tests.mkt`](../toolchain/learn/bit_tree/tests.mkt) — `balanced_interaction_and_partial_bitmap` checks two active inputs on balanced rows and a constant 64-bit output with no active inputs.
- `cross_bit_predictions_on_unseen_words` → [`bit_tree/tests.mkt`](../toolchain/learn/bit_tree/tests.mkt) — `cross_bit_predictions_on_unseen_words` selects bits 3 and 127 and rejects a short input.
- `one_output_can_depend_on_multiple_lower_bits` → [`bit_tree/tests.mkt`](../toolchain/learn/bit_tree/tests.mkt) — `carries_use_multiple_lower_bits` checks each four-bit sum against the fitted forest.
- `rejects_malformed_or_conflicting_observations` → [`bit_tree/tests.mkt`](../toolchain/learn/bit_tree/tests.mkt) — `reject_bad_rows_even_outside_selection` refuses bad widths, invalid values and contradictory duplicates.

## `crates/makoto-learn/src/bit_tree/emit.rs`

- `fallback_preserves_nested_word_and_boolean_tests_and_skips_zero_terms` → [`bit_tree/render.mkt`](../toolchain/learn/bit_tree/render.mkt) — `fallback_preserves_nested_tests_and_skips_zero_terms` compares the nested conditional text byte for byte.
- `packed_identity_and_nonlocal_fallback` → [`bit_tree/render.mkt`](../toolchain/learn/bit_tree/render.mkt) — `packed_identity_and_nonlocal_fallback` checks identity packing, missing widths and a bit swap that needs separate tests.

## `crates/makoto-learn/src/boosted/tests.rs`

- `disjoint_signed_interactions_need_depth_two` → [`general/study.mkt`](../toolchain/learn/general/study.mkt) — `products_of_two_inputs_need_depth_two` checks that stumps fail and three depth-two trees with bias six fit the rows.
- `extreme_labels_keep_wide_signed_corrections` → [`general/study.mkt`](../toolchain/learn/general/study.mkt) — `corrections_reach_both_ends_of_the_range` checks the signed difference between extreme labels.
- `half_steps_survive_quantization_and_recover_unseen_combinations` → [`general/study.mkt`](../toolchain/learn/general/study.mkt) — `small_corrections_add_up_on_unseen_rows` checks the sizes of successive fits and exact predictions at six trees.
- `indistinguishable_labels_prune_to_a_minimax_intercept` → [`general/study.mkt`](../toolchain/learn/general/study.mkt) — `contradictions_leave_the_middle_value` checks that inconsistent labels reduce the fit to an intercept of −2.
- `refitting_removes_bias_from_correlated_inputs` → [`general/study.mkt`](../toolchain/learn/general/study.mkt) — `a_second_tree_revises_the_first` checks the exact refit on correlated inputs.

## `crates/makoto-learn/src/discover/support.rs`

- `arbitrary_positions_and_different_parent_counts` → [`discover/support.mkt`](../toolchain/learn/discover/support.mkt) — `arbitrary_positions_and_different_parent_counts` checks the offsets and parent bits for outputs with one, two and zero parents.
- `rejects_unknown_assignments_and_conflicting_rows` → [`discover/support.mkt`](../toolchain/learn/discover/support.mkt) — `rejects_unknown_assignments_and_conflicting_rows` rejects missing coverage and contradictory labels and leaves no partial support.

## `crates/makoto-learn/src/discover/tests.rs`

- `aligned_parity_emits_word_xor` → [`discover/tests.mkt`](../toolchain/learn/discover/tests.mkt) — `aligned_parity_is_word_xor` compares the emitted expression with word XOR.
- `all_three_input_functions_replay_without_a_gate_catalogue` → [`discover/tests.mkt`](../toolchain/learn/discover/tests.mkt) — `all_three_bit_truth_tables` fits and checks all 256 Boolean functions of three bits.
- `packed_lowering_uses_observed_alignment` → [`discover/tests.mkt`](../toolchain/learn/discover/tests.mkt) — `packed_lanes_share_a_boolean_guard` checks a two-layer graph with 16 nodes and one shared guard.
- `wiring_depth_and_map_arity_follow_the_labels` → [`discover/tests.mkt`](../toolchain/learn/discover/tests.mkt) — `direct_wires_majority_and_shared_subgraphs` checks depth, fan-in and node reuse for three learned circuits.

## `crates/makoto-learn/src/feature_graph/tests.rs`

- `cycles_parallel_edges_and_signed_clipping_are_synchronous` → [`structured/attributes.mkt`](../toolchain/learn/structured/attributes.mkt) — `synchronous_parallel_edges_and_loops` checks signed clipping and invariance under reversed edges and vertex renaming.
- `deeper_rows_and_edge_free_channels` → [`structured/attributes.mkt`](../toolchain/learn/structured/attributes.mkt) — `eight_hops_without_edge_channels` checks the eighth model on an unseen chain with expected value 157.
- `learns_a_signed_layer_with_nonzero_bias` → [`structured/attributes.mkt`](../toolchain/learn/structured/attributes.mkt) — `learns_inhibition_and_bias` checks the fitted signed weights and nonzero bias.
- `learns_sparse_weights_with_eight_channels_per_row` → [`structured/attributes.mkt`](../toolchain/learn/structured/attributes.mkt) — `learns_sparse_eight_channel_projections` checks all 19 fitted projection and layer parameters.
- `shape_and_parameter_limits_hold_before_prediction_or_fit` → [`structured/attribute_checks.mkt`](../toolchain/learn/structured/attribute_checks.mkt) — `graph_rows_and_all_active_parameters_are_checked` rejects malformed records and out-of-range parameters alongside the dimension checks in attributes.mkt.
- `signed_feature_projections_learned_from_root_labels` → [`structured/attributes.mkt`](../toolchain/learn/structured/attributes.mkt) — `learns_signed_projections` repeats the two-layer fit and checks a held-out prediction of 71.
- `sparse_training_preserves_reachable_features_in_edge_order` → [`structured/attributes.mkt`](../toolchain/learn/structured/attributes.mkt) — `compacts_unreachable_features` checks the order of all three retained edges and compares compact and full predictions.

## `crates/makoto-learn/src/fold.rs`

- `clipped_fold_extrapolates_to_unseen_depth_without_a_depth_feature` → [`structured/study.mkt`](../toolchain/learn/structured/study.mkt) — `extrapolate_clipped_sum` checks every depth through 10,000 against a sum capped at 255.
- `rejects_forward_links_and_uses_predictions_instead_of_labels` → [`structured/fold.mkt`](../toolchain/learn/structured/fold.mkt) — `both_children_must_precede_the_parent` rejects invalid links and predicted_children checks the recursively predicted values.

## `crates/makoto-learn/src/geometry/tests.rs`

- `coincident_features_still_have_distinct_positions` → [`geometry/probe_tests.mkt`](../toolchain/learn/geometry/probe_tests.mkt) — `coincident_rows_are_distinct_requests` checks every index in order and a single view of weight one.
- `observations_identify_an_oblique_direction` → [`geometry/probe_tests.mkt`](../toolchain/learn/geometry/probe_tests.mkt) — `an_oblique_direction_keeps_its_sign` checks learned coefficients of one half and negative one half.
- `one_path_serves_every_output_and_reweights_irrelevant_axes` → [`geometry/probe_tests.mkt`](../toolchain/learn/geometry/probe_tests.mkt) — `every_output_shares_the_grid_measurements` checks a common probe order and normalized weights favoring the informative axis.
- `queries_only_the_prefix_it_reports` → [`geometry/probe_tests.mkt`](../toolchain/learn/geometry/probe_tests.mkt) — `step_teachers_only_reveal_the_requested_prefix` checks adaptive prefixes, repeatability and a hidden spike.
- `rejects_bad_inputs_and_stops_on_oracle_failure` → [`geometry/probe_tests.mkt`](../toolchain/learn/geometry/probe_tests.mkt) — `stop_before_a_failed_or_inconsistent_measurement` checks failed calls and resumption alongside the invalid pool tests in study.mkt.

## `crates/makoto-learn/src/graph/tests.rs`

- `a_signed_readout_uses_the_input_and_both_hidden_states` → [`structured/scalar_checks.mkt`](../toolchain/learn/structured/scalar_checks.mkt) — `signed_weights_on_all_three_root_readings` checks weights 2, −1 and 3, bias four and a held-out result of −169.
- `cycles_self_loops_and_parallel_edges_use_the_previous_state` → [`structured/scalar_checks.mkt`](../toolchain/learn/structured/scalar_checks.mkt) — `permutation_and_parallel_edge_limits` checks three propagation steps before and after relabeling the same cyclic graph.
- `deeper_propagation_seeds_have_linear_size_and_preserve_early_paths` → [`structured/scalar_checks.mkt`](../toolchain/learn/structured/scalar_checks.mkt) — `linear_seed_count_and_early_binary_paths` bounds the path count and checks retention of early paths.
- `distant_inputs_with_no_early_signal_are_learned_at_the_first_possible_hop` → [`structured/scalar_checks.mkt`](../toolchain/learn/structured/scalar_checks.mkt) — `first_informative_hop` checks the earliest successful fit at each distance from one to eight.
- `learns_hidden_weights_and_refines_a_threshold_between_grid_points` → [`structured/scalar.mkt`](../toolchain/learn/structured/scalar.mkt) — `between_grid_points` checks learned hidden weights and refinement on generated graphs.
- `malformed_graphs_and_readouts_fail_without_panicking` → [`structured/scalar_checks.mkt`](../toolchain/learn/structured/scalar_checks.mkt) — `invalid_graphs_and_readouts` rejects invalid roots, edges, sizes and model parameters.
- `projected_neighborhood_matches_full_scatter_at_every_prefix` → [`structured/scalar_checks.mkt`](../toolchain/learn/structured/scalar_checks.mkt) — `every_projected_prefix_matches_full_graph` compares projected root readings with independent full propagation.

## `crates/makoto-learn/src/hidden_fold.rs`

- `channels_mix_independently_for_each_child_position` → [`hidden_fold/train.mkt`](../toolchain/learn/hidden_fold/train.mkt) — `cross_child` swaps just the right-child rows and checks outputs of 70, 70 and zero.
- `deep_chain_uses_iterative_postorder` → [`hidden_fold/train.mkt`](../toolchain/learn/hidden_fold/train.mkt) — `chains` checks the scalar prediction of 137 at all 65,536 nodes.
- `flat_and_root_predictions_are_stack_safe` → [`hidden_fold/study.mkt`](../toolchain/learn/hidden_fold/study.mkt) — `deep_root_is_iterative` checks the two-channel root of a 65,536-node chain alongside the full history in train.mkt.
- `four_independent_totals_feed_a_single_signed_readout` → [`hidden_fold/train.mkt`](../toolchain/learn/hidden_fold/train.mkt) — `four_independent_totals_feed_a_signed_readout` checks alternating signs and held-out clipping before subtraction.
- `joint_readouts_share_the_states_of_every_subtree` → [`hidden_fold/study.mkt`](../toolchain/learn/hidden_fold/study.mkt) — `last_node_of_a_forest` checks the shared readouts on training and unseen subtrees at widths two through four.
- `later_labels_drive_shared_projection_and_single_state_supports_eight_heads` → [`hidden_fold/train.mkt`](../toolchain/learn/hidden_fold/train.mkt) — `all_labels_train_the_transition` checks eight heads over one state when the first label is constant.
- `malformed_labels_and_readouts_are_rejected` → [`hidden_fold/train.mkt`](../toolchain/learn/hidden_fold/train.mkt) — `malformed_labels_and_readouts_are_rejected` checks inconsistent labels, malformed nodes and invalid fitted heads.
- `same_child_output_can_have_different_effects_on_parents` → [`hidden_fold/train.mkt`](../toolchain/learn/hidden_fold/train.mkt) — `distinct_states_with_equal_outputs` checks different parent results from children with equal scalar outputs.
- `width_and_postorder_are_checked` → [`hidden_fold/train.mkt`](../toolchain/learn/hidden_fold/train.mkt) — `training_rejections` checks invalid widths, label lengths and child references.

## `crates/makoto-learn/src/hidden_graph/tests.rs`

- `all_four_channels_contribute_to_the_learned_signed_readout` → [`hidden_graph/fit_checks.mkt`](../toolchain/learn/hidden_graph/fit_checks.mkt) — `all_four_channels_contribute_to_the_learned_signed_readout` checks four signed coefficients, bias 13 and a held-out prediction of 37.
- `clipping_before_matrix_multiplication_would_lose_large_cancellations` → [`hidden_graph/network.mkt`](../toolchain/learn/hidden_graph/network.mkt) — `sum_before_clipping` checks that large opposing sums cancel before clipping and yield six.
- `dimensions_weights_biases_and_graph_indices_are_checked` → [`hidden_graph/refusals.mkt`](../toolchain/learn/hidden_graph/refusals.mkt) — `graph_prediction_and_fit_check_the_same_packed_records` and the active-column checks reject invalid dimensions, records and coefficients.
- `eight_hops_recover_both_distances_from_one_scalar_channel` → [`hidden_graph/fit_checks.mkt`](../toolchain/learn/hidden_graph/fit_checks.mkt) — `eight_hops_recover_both_distances_from_one_scalar_channel` checks the delayed channel and an unseen prediction of 90.
- `fits_joint_two_round_readouts_with_variable_vertex_counts` → [`hidden_graph/search.mkt`](../toolchain/learn/hidden_graph/search.mkt) — `joint_scopes_and_label_sizes` checks both rounds on variable-size chains with root and all-vertex labels.
- `fits_two_independently_clipped_channels_from_root_labels` → [`hidden_graph/fit_checks.mkt`](../toolchain/learn/hidden_graph/fit_checks.mkt) — `fits_two_independently_clipped_channels_from_root_labels` repeats the fit and checks the two-channel difference on new graphs.
- `multi_output_rejects_malformed_labels_and_invalid_heads` → [`hidden_graph/refusals.mkt`](../toolchain/learn/hidden_graph/refusals.mkt) — `all_vertex_labels_and_fitted_final_head_must_be_complete` checks incomplete label rows and malformed final heads.
- `refinement_learns_an_off_diagonal_connection_before_clipping` → [`hidden_graph/study.mkt`](../toolchain/learn/hidden_graph/study.mkt) — `mixing` checks the off-diagonal coefficient, signed readout and result 155 on the held-out pair.
- `shared_heads_read_vertices_and_root_in_order` → [`hidden_graph/network.mkt`](../toolchain/learn/hidden_graph/network.mkt) — `shared_readouts_follow_vertex_order` compares all vertex outputs and each selected root.
- `signed_matrices_mix_previous_and_incoming_vectors_synchronously` → [`hidden_graph/network.mkt`](../toolchain/learn/hidden_graph/network.mkt) — `synchronous_signed_updates` checks edge reversal, signed mixing and saturated outputs.
- `wide_inputs_use_channels_outside_the_initial_projections_and_refit_all_rows` → [`hidden_graph/search.mkt`](../toolchain/learn/hidden_graph/search.mkt) — `wide_features` checks all refitted rows and two unseen inputs using later channels.

## `crates/makoto-learn/src/induction/comparisons.rs`

- `comparison_values_are_bounded_in_first_occurrence_order` → [`induction/operand_tests.mkt`](../toolchain/learn/induction/operand_tests.mkt) — Keep the first 32 distinct comparison values in order when 128 values arrive in descending order.
- `nested_comparisons_follow_constants_and_ignore_return_literals` → [`induction/operand_tests.mkt`](../toolchain/learn/induction/operand_tests.mkt) — Recover both unsigned maxima through nested comparisons and exclude the return literal.

## `crates/makoto-learn/src/induction/costs.rs`

- `builtin_is_reproducible_from_size_solutions` → [`induction/corpus.mkt`](../toolchain/learn/induction/corpus.mkt) — Rebuild the 600 costs from 46 solutions in both orders and check typed operator costs against the built-in table.
- `relative_frequencies_change_priorities_without_excluding_operators` → [`induction/corpus.mkt`](../toolchain/learn/induction/corpus.mkt) — Refuse empty training and map frequencies of 7, 3, 1 and 0 to costs 1 through 4.

## `crates/makoto-learn/src/induction/explore.rs`

- `prefixes_are_deterministic_and_errors_propagate` → [`induction/exploration_tests.mkt`](../toolchain/learn/induction/exploration_tests.mkt) — Compare four prefixes of 5,000 probes, including shifts, and preserve the first teacher error.
- `shift_hit_tries_more_anchors_within_budget` → [`induction/exploration_tests.mkt`](../toolchain/learn/induction/exploration_tests.mkt) — Check the shift by three on two or nine distinct anchors and cover every non-power-of-two distance through 63.
- `strata_cover_each_axis_and_balance_narrow_fields` → [`induction/exploration_tests.mkt`](../toolchain/learn/induction/exploration_tests.mkt) — Cover every wide bin in 4,096 requests and require exactly 16 occurrences of each byte.
- `wide_pairs_fit_and_include_both_ends` → [`induction/exploration_tests.mkt`](../toolchain/learn/induction/exploration_tests.mkt) — Reach zero, near-maximum pairs and interior powers of two in fewer than 46,000 requests.

## `crates/makoto-learn/src/induction/probes.rs`

- `all_pairs_include_distant_and_opposite_columns` → [`induction/panel_tests.mkt`](../toolchain/learn/induction/panel_tests.mkt) — Place 127 and 255 in both orders for every pair of columns in panels with 2, 5, 6 and 16 columns.
- `bounded_grids_use_typed_axes_and_stop_on_failure` → [`induction/panel_tests.mkt`](../toolchain/learn/induction/panel_tests.mkt) — Enumerate all 98 points of the 2 by 7 by 7 grid, refuse 17 axes and stop when the eighth request fails.
- `deterministic_prefix_and_immediate_stop_on_error` → [`induction/panel_tests.mkt`](../toolchain/learn/induction/panel_tests.mkt) — Compare seven prefixes against the full 162 probes and stop on the refusal at call 23.
- `guidance_checks_neighbors_and_respects_budget_and_widths` → [`induction/hints.mkt`](../toolchain/learn/induction/hints.mkt) — Check the clipped 64-bit and byte neighborhood in 11 calls and reject a short budget, a diagonal conflict or a refused neighbor.
- `relationships_are_bidirectional_and_width_limited` → [`induction/panel_tests.mkt`](../toolchain/learn/induction/panel_tests.mkt) — Compare all 30 forward and reverse relationships and their shift counts while keeping the byte field in range.
- `typed_probes_cover_extremes_and_neighbors_without_overflow` → [`induction/panel_tests.mkt`](../toolchain/learn/induction/panel_tests.mkt) — Check 637 mixed-width probes for extrema, the high bit and both neighbors of 79.

## `crates/makoto-learn/src/induction/tests.rs`

- `a_biased_ranking_retries_in_size_order_without_querying_again` → [`induction/retry_tests.mkt`](../toolchain/learn/induction/retry_tests.mkt) — Reuse four teacher requests in the size fallback, reproduce the baseline program and refuse when eight work units run out.
- `absent_option_payloads_have_one_canonical_teacher_answer` → [`induction/checked_tests.mkt`](../toolchain/learn/induction/checked_tests.mkt) — Check all 257 canonical option states with 254 new queries and refuse malformed layouts before querying.
- `adaptive_joins_two_composite_operands_under_one_budget` → [`induction/join_tests.mkt`](../toolchain/learn/induction/join_tests.mkt) — Fit the wrapping sum of two Gray codes within 65,536 work units and check both fits on every byte pair.
- `adjacent_grid_disagreements_require_a_refit` → [`induction/grid_tests.mkt`](../toolchain/learn/induction/grid_tests.mkt) — Require a refit after two adjacent differences and prevent publication when one work unit runs out.
- `an_order_test_can_control_the_entire_word` → [`induction/size_tests.mkt`](../toolchain/learn/induction/size_tests.mkt) — `an_order_test_controls_the_word` checks the conditional minimum on all 65,536 byte pairs.
- `checked_faults_matter_only_in_the_selected_arm` → [`induction/size_tests.mkt`](../toolchain/learn/induction/size_tests.mkt) — `division_faults_only_in_the_selected_arm` checks 255 divided by each byte, with zero handled by the other arm.
- `compact_probes_cover_interior_points_without_claiming_global_coverage` → [`induction/grid_tests.mkt`](../toolchain/learn/induction/grid_tests.mkt) — Correct one interior exception, retain XOR at the unseen pair (8123, 9654) and leave exhaustive coverage false.
- `comparison_bit_is_one_parity_over_the_bounded_prefix` → [`induction/comparisons.mkt`](../toolchain/learn/induction/comparisons.mkt) — Check parity on empty and mixed traces, then confirm the 33rd ordering cannot change the result.
- `comparison_feedback_reaches_nested_guards_with_reversed_operands_and_no_repeats` → [`induction/ordered_tests.mkt`](../toolchain/learn/induction/ordered_tests.mkt) — Find the nested exception with reversed comparisons across three widths, avoiding repeated queries and checking a diagonal neighbor.
- `discover_intermediates_and_reuse_the_same_input` → [`induction/field_tests.mkt`](../toolchain/learn/induction/field_tests.mkt) — Retain three of four inputs after 265 requests, reject missing field names and check 512 held-out predictions.
- `distinguish_checked_from_wrapping_on_a_later_overflow` → [`induction/size_tests.mkt`](../toolchain/learn/induction/size_tests.mkt) — `later_overflow_requires_wrapping_addition` checks that another round selects wrapping addition on every byte pair.
- `exhaustive_probes_repair_only_observed_exceptions_without_requerying` → [`induction/grid_tests.mkt`](../toolchain/learn/induction/grid_tests.mkt) — Reuse three observed byte pairs, query the other 65,533 once and check both corrections and the emitted expression.
- `exhaustive_requests_and_bad_teacher_answers_fail_closed` → [`induction/checked_tests.mkt`](../toolchain/learn/induction/checked_tests.mkt) — Reject exhaustive requests above 16 input bits and prevent publication after failed or out-of-range teacher answers.
- `feedback_continues_past_boundary_and_bisected_exceptions` → [`induction/ordered_tests.mkt`](../toolchain/learn/induction/ordered_tests.mkt) — Find four interior points or two interior points plus the maximum corner within the feedback budget.
- `feedback_handles_an_earlier_guard_at_the_midpoint_or_endpoint` → [`induction/ordered_tests.mkt`](../toolchain/learn/induction/ordered_tests.mkt) — Check three corrections when an earlier guard lies at the midpoint or the maximum.
- `feedback_is_advisory_and_a_label_only_teacher_cannot_reveal_an_unqueried_exception` → [`induction/ordered_tests.mkt`](../toolchain/learn/induction/ordered_tests.mkt) — Match the label-only query order with empty feedback and keep the hidden exception undiscovered when its comparison comes 33rd.
- `feedback_rejects_a_second_disagreement_at_a_diagonal_neighbor` → [`induction/ordered_tests.mkt`](../toolchain/learn/induction/ordered_tests.mkt) — Require a refit for two diagonal disagreements and reject a partial repair when the budget runs out.
- `feedback_requires_an_explicit_channel_and_checks_every_answer` → [`induction/ordered_tests.mkt`](../toolchain/learn/induction/ordered_tests.mkt) — Refuse a missing channel or excessive limit before learning and stop on an unavailable teacher or invalid label.
- `feedback_reuses_one_equality_for_several_nested_matches` → [`induction/ordered_tests.mkt`](../toolchain/learn/induction/ordered_tests.mkt) — Discover three exceptions behind the same first-coordinate equality and verify their neighborhoods.
- `five_observed_exceptions_do_not_publish_a_partial_repair` → [`induction/ordered_tests.mkt`](../toolchain/learn/induction/ordered_tests.mkt) — Find all five exceptions and refuse publication when the required refit exhausts the shared budget.
- `guided_probes_only_suggest_inputs_and_never_supply_labels` → [`induction/guided_tests.mkt`](../toolchain/learn/induction/guided_tests.mkt) — Use the caller’s label 222 at the point suggested by a teacher returning 111 and preserve XOR at all eight neighbors.
- `large_values_and_mixed_widths_retain_their_types` → [`induction/size_tests.mkt`](../toolchain/learn/induction/size_tests.mkt) — `mixed_widths_keep_the_declared_types` accepts 198, rejects 256 in the byte field and recovers the largest 64-bit constant.
- `learned_order_preserves_lazy_checked_division_and_counts_every_candidate` → [`induction/retry_tests.mkt`](../toolchain/learn/induction/retry_tests.mkt) — `learned_order_preserves_lazy_division_and_counts_every_candidate` recounts the rounds and checks guarded division on all byte pairs.
- `no_unsupported_or_contradictory_observations` → [`induction/size_tests.mkt`](../toolchain/learn/induction/size_tests.mkt) — `contradictory_rows_invalid_values_and_empty_work` rejects contradictory labels, invalid widths, overflowing answers and zero work.
- `opaque_bisects_both_ends_of_a_right_hand_field_without_requerying` → [`induction/opaque_tests.mkt`](../toolchain/learn/induction/opaque_tests.mkt) — Find both interval endpoints on the second field without duplicate queries, point corrections or refits.
- `opaque_confirms_shifted_copies_in_both_directions` → [`induction/opaque_tests.mkt`](../toolchain/learn/induction/opaque_tests.mkt) — Require one guard in each shift direction and test both the exact copy and a changed low bit.
- `opaque_crosses_unpaired_values_and_checks_the_whole_neighborhood` → [`induction/opaque_tests.mkt`](../toolchain/learn/induction/opaque_tests.mkt) — Cross all 64 values in 4,096 pairs and query 16 neighbors before accepting two isolated corrections.
- `opaque_larger_allowance_covers_the_byte_corner_and_preserves_full_width_checks` → [`induction/opaque_tests.mkt`](../toolchain/learn/induction/opaque_tests.mkt) — Check a high 64-bit pair and distinguish (255, 249) from (256, 249) with the larger grid.
- `opaque_power_hit_releases_the_unused_small_grid_budget` → [`induction/ordered_tests.mkt`](../toolchain/learn/induction/ordered_tests.mkt) — Find three power-boundary exceptions with the released budget and check that no small grid ran.
- `opaque_preserves_option_padding_and_propagates_bad_teacher_results` → [`induction/opaque_tests.mkt`](../toolchain/learn/induction/opaque_tests.mkt) — Keep absent payloads zero and propagate a failed query or a label above the byte limit.
- `opaque_probes_follow_multiple_near_maximum_points_using_only_labels` → [`induction/ordered_tests.mkt`](../toolchain/learn/induction/ordered_tests.mkt) — Find three near-maximum pairs using labels alone and require zero feedback queries.
- `opaque_rejects_a_shift_guard_that_only_works_for_odd_results` → [`induction/opaque_tests.mkt`](../toolchain/learn/induction/opaque_tests.mkt) — Use an even result to disprove the proposed shift guard and force a refit.
- `opaque_requires_a_matching_cache_even_after_successful_local_checks` → [`induction/opaque_tests.mkt`](../toolchain/learn/induction/opaque_tests.mkt) — Reject a locally valid range that conflicts with other cached labels and prevent publication after the refit fails.
- `opaque_unrelated_values_do_not_fabricate_an_answer_or_bypass_type_checks` → [`induction/opaque_tests.mkt`](../toolchain/learn/induction/opaque_tests.mkt) — Bound the narrow input at 65,535, reject a label of 256 and keep unrelated valid hints from creating corrections.
- `opaque_validates_the_allowance_and_vocabulary_before_querying` → [`induction/opaque_tests.mkt`](../toolchain/learn/induction/opaque_tests.mkt) — Refuse budgets outside the allowed interval, duplicate hints and 65 distinct values before any query.
- `probes_reopen_dormant_fields_and_share_the_refinement_budget` → [`induction/grid_tests.mkt`](../toolchain/learn/induction/grid_tests.mkt) — Reopen a dormant field at 8 and 64 bits and compare full and exhausted runs with the same query count.
- `shift_counts_are_u32_even_for_byte_inputs` → [`induction/size_tests.mkt`](../toolchain/learn/induction/size_tests.mkt) — `byte_shift_uses_a_word_count` checks a right shift on bytes with a 32-bit count.
- `short_trials_can_recover_an_order_test_at_a_tight_budget` → [`induction/pilot_tests.mkt`](../toolchain/learn/induction/pilot_tests.mkt) — Compare three orders on the same four requests and recover the minimum in the adaptive trial within 2,048 work units.

## `crates/makoto-learn/src/memory/tests.rs`

- `accepts_an_irregular_non_positional_cut` → [`memory/study.mkt`](../toolchain/learn/memory/study.mkt) — `accepts_an_irregular_non_positional_cut` checks both sides of the split at 1,000,003 and rejects word packing.
- `arbitrary_memory_including_unseen_entries` → [`memory/study.mkt`](../toolchain/learn/memory/study.mkt) — `arbitrary_memory_including_unseen_entries` checks all 256 table entries and refuses an out-of-range lookup.
- `identical_endpoints_do_not_justify_word_packing` → [`memory/study.mkt`](../toolchain/learn/memory/study.mkt) — `identical_endpoints_do_not_justify_word_packing` checks the hidden exception at 197 and retains a table expression.
- `translated_blocks_can_recover_a_guarded_mask_in_both_orders` → [`memory/study.mkt`](../toolchain/learn/memory/study.mkt) — `translated_blocks_recover_a_guarded_mask_in_both_orders` checks both operand orders on fresh inputs.

## `crates/makoto-learn/src/minimize/big/curve.rs`

- `integral_differences_identify_polynomials` → [`big/curve.mkt`](../toolchain/learn/big/curve.mkt) — `integral_differences`.
- `rounding_is_to_the_nearest_integer` → [`big/curve.mkt`](../toolchain/learn/big/curve.mkt) — `signed_rounding`.

## `crates/makoto-learn/src/minimize/big/planes.rs`

- `envelopes_match_a_direct_search` → [`big/planes.mkt`](../toolchain/learn/big/planes.mkt) — `envelopes_match_direct_search`.

## `crates/makoto-learn/src/minimize/big/solve.rs`

- `curvature_decides_which_systems_qualify` → [`big/solve.mkt`](../toolchain/learn/big/solve.mkt)
- `solutions_are_exact` → [`big/solve.mkt`](../toolchain/learn/big/solve.mkt)
- `steep_coordinates_follow_the_rounded_ones` → [`big/solve.mkt`](../toolchain/learn/big/solve.mkt)

## `crates/makoto-learn/src/minimize/big/tests.rs`

- `a_changed_domain_still_learns_from_prior_measurements` → [`big/replay.mkt`](../toolchain/learn/big/replay.mkt)
- `a_fine_texture_does_not_hide_a_bowl` → [`big/interaction_tests.mkt`](../toolchain/learn/big/interaction_tests.mkt)
- `a_kink_between_two_coordinates_is_not_mistaken_for_independence` → [`big/interaction_tests.mkt`](../toolchain/learn/big/interaction_tests.mkt)
- `a_resumed_pool_continues_the_same_sequence` → [`big/candidate_tests.mkt`](../toolchain/learn/big/candidate_tests.mkt) — `saved_pool_prefixes_reproduce_the_same_queries`.
- `a_resumed_search_continues_the_same_sequence` → [`big/replay.mkt`](../toolchain/learn/big/replay.mkt)
- `a_ridge_is_followed_when_unit_moves_and_diagonals_fail` → [`big/interaction_tests.mkt`](../toolchain/learn/big/interaction_tests.mkt)
- `a_single_feature_guides_the_choice_of_candidates` → [`big/pool.mkt`](../toolchain/learn/big/pool.mkt) — `one_feature_finds_a_distant_target`.
- `bad_prior_measurements_are_rejected` → [`big/replay.mkt`](../toolchain/learn/big/replay.mkt)
- `bounds_hold_at_any_width` → [`big/width_tests.mkt`](../toolchain/learn/big/width_tests.mkt)
- `cross_terms_need_one_call_per_pair` → [`big/interaction_tests.mkt`](../toolchain/learn/big/interaction_tests.mkt)
- `endless_descents_stop_at_the_budget_with_bounded_growth` → [`big/width_tests.mkt`](../toolchain/learn/big/width_tests.mkt)
- `exact_costs_and_locations_across_wide_boxes` → [`big/width_tests.mkt`](../toolchain/learn/big/width_tests.mkt)
- `exhausted_slices_use_the_cursor_until_a_new_best_reopens_search` → [`big/finite_tests.mkt`](../toolchain/learn/big/finite_tests.mkt)
- `exploration_scales_keep_growing_on_open_sides` → [`big/width_tests.mkt`](../toolchain/learn/big/width_tests.mkt)
- `finite_products_exhaust_exactly_even_with_ties` → [`big/finite_tests.mkt`](../toolchain/learn/big/finite_tests.mkt)
- `guides_suggest_but_never_decide` → [`big/replay.mkt`](../toolchain/learn/big/replay.mkt) — `guides_only_suggest_measured_improvements`.
- `invalid_domains_and_failed_measurements_abort` → [`big/width_tests.mkt`](../toolchain/learn/big/width_tests.mkt)
- `mixed_domains_and_pinned_fields` → [`big/width_tests.mkt`](../toolchain/learn/big/width_tests.mkt)
- `mixed_width_pool_compares_normalized_distances_exactly` → [`big/pool.mkt`](../toolchain/learn/big/pool.mkt) — `normalized_distances_and_distinct_indices`.
- `negative_outputs_work_without_a_type_floor` → [`big/width_tests.mkt`](../toolchain/learn/big/width_tests.mkt)
- `open_intervals_extrapolate_then_check_the_suggestion` → [`big/width_tests.mkt`](../toolchain/learn/big/width_tests.mkt)
- `open_queries_can_leave_flat_coordinate_slices` → [`big/finite_tests.mkt`](../toolchain/learn/big/finite_tests.mkt)
- `pool_keeps_indices_even_when_features_collide` → [`big/pool.mkt`](../toolchain/learn/big/pool.mkt) — `repeated_features_are_distinct_candidates`.
- `prior_measurements_can_answer_a_new_question` → [`big/replay.mkt`](../toolchain/learn/big/replay.mkt) — `saved_results_report_every_row_before_stopping` checks the box. The pool also runs `a_new_goal_reads_all_prior_candidates_before_stopping`.
- `rounded_costs_need_few_more_calls_than_exact_ones` → [`big/interaction_tests.mkt`](../toolchain/learn/big/interaction_tests.mkt)
- `sharp_ridges_need_joint_moves` → [`big/interaction_tests.mkt`](../toolchain/learn/big/interaction_tests.mkt)
- `small_boxes_match_brute_force` → [`big/finite_tests.mkt`](../toolchain/learn/big/finite_tests.mkt)
- `unknown_floors_cost_a_few_calls_at_any_width` → [`big/width_tests.mkt`](../toolchain/learn/big/width_tests.mkt)

## `crates/makoto-learn/src/minimize/block.rs`

- `cached_columns_match_direct_draws_across_the_boundary` → [`projection_checks.mkt`](../toolchain/learn/projection_checks.mkt)
- `first_shuffle_matches_direct_draws_and_preserves_stream` → [`block_checks.mkt`](../toolchain/learn/block_checks.mkt)
- `grouped_center_keys_match_full_width_weighted_sums` → [`block_checks.mkt`](../toolchain/learn/block_checks.mkt)
- `one_word_conversions_preserve_full_width_rounding` → [`rounding_tests.mkt`](../toolchain/learn/rounding_tests.mkt)
- `short_step_and_difference_match_full_width_boundaries` → [`rounding_tests.mkt`](../toolchain/learn/rounding_tests.mkt)
- `signed_masks_do_not_displace_endpoint_bits` → [`projection_checks.mkt`](../toolchain/learn/projection_checks.mkt)
- `weighted_probe_keys_cross_the_single_word_limit` → [`projection_checks.mkt`](../toolchain/learn/projection_checks.mkt)
- `word_conversion_preserves_rounding_at_the_limits` → [`rounding_tests.mkt`](../toolchain/learn/rounding_tests.mkt)

## `crates/makoto-learn/src/minimize/regions.rs`

- `a_plan_descends_between_measured_points_at_full_width` → [`regions.mkt`](../toolchain/learn/regions.mkt) — `full_width_interval`.
- `a_profile_stays_small_and_keeps_its_incumbent` → [`regions.mkt`](../toolchain/learn/regions.mkt) — `bounded_profile`.
- `a_surprise_never_drops_the_incumbent` → [`regions.mkt`](../toolchain/learn/regions.mkt) — `retain_incumbent_across_lines`.
- `carried_costs_survive_only_while_they_predict` → [`regions.mkt`](../toolchain/learn/regions.mkt) — `retain_predictive_costs`.

## `crates/makoto-learn/src/minimize/tests.rs`

- `a_corner_probe_that_holds_until_progress_resumes_recenters_at_128` → [`window_tests.mkt`](../toolchain/learn/window_tests.mkt)
- `a_dead_end_gives_way_to_another_region_and_keeps_the_winner` → [`region_tests.mkt`](../toolchain/learn/region_tests.mkt)
- `a_failed_joint_step_and_a_winning_preview_use_different_anchors` → [`review_tests.mkt`](../toolchain/learn/review_tests.mkt)
- `a_late_burst_requires_a_full_window_without_a_new_record` → [`recovery_tests.mkt`](../toolchain/learn/recovery_tests.mkt)
- `a_late_burst_with_moderate_total_progress_keeps_the_winner` → [`sparse_tests.mkt`](../toolchain/learn/sparse_tests.mkt)
- `a_late_record_can_confirm_a_sparse_provisional_start` → [`sparse_tests.mkt`](../toolchain/learn/sparse_tests.mkt)
- `a_lone_early_gain_then_frequent_records_can_extend_the_sign_cycle` → [`review_tests.mkt`](../toolchain/learn/review_tests.mkt)
- `a_lone_probe_winner_needs_two_record_fits_at_the_quarter_review` → [`window_tests.mkt`](../toolchain/learn/window_tests.mkt)
- `a_narrow_corner_sweep_needs_repeated_large_setbacks` → [`review_tests.mkt`](../toolchain/learn/review_tests.mkt)
- `a_productive_joint_step_rechecks_a_setback_after_a_narrow_start` → [`window_tests.mkt`](../toolchain/learn/window_tests.mkt)
- `a_provisional_step_can_win_but_cannot_bias_the_complete_fit` → [`projection_tests.mkt`](../toolchain/learn/projection_tests.mkt) — `a_provisional_winner_does_not_bias_the_complete_fit`.
- `a_reversed_burst_regroups_when_progress_slows_or_after_one_more_window` → [`recovery_tests.mkt`](../toolchain/learn/recovery_tests.mkt)
- `a_rotated_valley_is_followed_along_its_floor` → [`region_tests.mkt`](../toolchain/learn/region_tests.mkt)
- `a_shorter_recovery_step_must_leave_room_for_the_second_batch` → [`review_tests.mkt`](../toolchain/learn/review_tests.mkt)
- `a_small_box_measures_its_axes_before_any_joint_step` → [`region_tests.mkt`](../toolchain/learn/region_tests.mkt) — `axes_before_descent`.
- `a_small_third_gain_then_a_flat_window_can_end_the_wait_early` → [`window_tests.mkt`](../toolchain/learn/window_tests.mkt)
- `a_smaller_gain_with_sustained_records_then_a_stop_restarts_halfway` → [`review_tests.mkt`](../toolchain/learn/review_tests.mkt)
- `a_sparse_delayed_start_rechecks_the_fourth_center` → [`sparse_tests.mkt`](../toolchain/learn/sparse_tests.mkt)
- `a_sparse_pair_needs_two_losses_or_a_confirmed_record` → [`sparse_tests.mkt`](../toolchain/learn/sparse_tests.mkt)
- `a_sparse_sweep_can_stall_after_a_weak_joint_fit` → [`window_tests.mkt`](../toolchain/learn/window_tests.mkt)
- `a_stall_after_uneven_gains_uses_the_order_of_the_last_two_gains` → [`review_tests.mkt`](../toolchain/learn/review_tests.mkt)
- `a_strong_second_window_requires_small_gains_and_frequent_late_records` → [`window_tests.mkt`](../toolchain/learn/window_tests.mkt)
- `a_two_sided_reversal_after_uphill_corner_trials_probes_the_midpoint` → [`review_tests.mkt`](../toolchain/learn/review_tests.mkt)
- `a_weak_first_fit_and_a_confirmed_fourth_fit_choose_different_centers` → [`review_tests.mkt`](../toolchain/learn/review_tests.mkt)
- `a_weak_fit_and_a_slow_third_window_recenter_before_the_full_sweep` → [`sparse_tests.mkt`](../toolchain/learn/sparse_tests.mkt)
- `a_weak_joint_fit_waits_for_three_strict_center_losses` → [`recovery_tests.mkt`](../toolchain/learn/recovery_tests.mkt)
- `a_weak_second_fit_can_recover_a_surviving_local_winner` → [`review_tests.mkt`](../toolchain/learn/review_tests.mkt)
- `accelerating_records_after_a_slow_start_keep_half_the_displacement` → [`window_tests.mkt`](../toolchain/learn/window_tests.mkt)
- `after_a_preview_recheck_opposing_centers_and_probe_winners` → [`recovery_tests.mkt`](../toolchain/learn/recovery_tests.mkt)
- `an_isolated_axis_gain_can_mask_a_rough_window` → [`sparse_tests.mkt`](../toolchain/learn/sparse_tests.mkt)
- `axis_searches_find_a_basin_beyond_the_local_probes` → [`region_tests.mkt`](../toolchain/learn/region_tests.mkt)
- `bad_domains_and_oracle_errors_never_produce_a_result` → [`big/fixed_tests.mkt`](../toolchain/learn/big/fixed_tests.mkt)
- `balanced_probes_recover_a_joint_direction_from_small_cost_differences` → [`sweep_tests.mkt`](../toolchain/learn/sweep_tests.mkt) — `small_contrasts_recover_a_joint_direction`.
- `cost_order_and_coordinate_distances_survive_large_offsets` → [`big/fixed_tests.mkt`](../toolchain/learn/big/fixed_tests.mkt)
- `coupled_pairs_exhaust_the_box_across_pinned_fields` → [`big/fixed_width_tests.mkt`](../toolchain/learn/big/fixed_width_tests.mkt)
- `declining_projection_probes_exchange_one_center_for_a_measured_midpoint` → [`projection_tests.mkt`](../toolchain/learn/projection_tests.mkt) — `declining_probes_exchange_one_center_for_a_measured_midpoint`.
- `deferred_fits_and_a_delayed_halfway_crossing_change_the_next_batch_only` → [`window_tests.mkt`](../toolchain/learn/window_tests.mkt)
- `delayed_fits_crossing_the_first_probe_winner_can_regroup_on_a_probe_reversal` → [`review_tests.mkt`](../toolchain/learn/review_tests.mkt)
- `delayed_projection_retraces_only_a_strict_center_reversal` → [`projection_tests.mkt`](../toolchain/learn/projection_tests.mkt)
- `delayed_sweep_blends_only_after_sustained_then_slowing_progress` → [`recovery_tests.mkt`](../toolchain/learn/recovery_tests.mkt)
- `delayed_sweeps_distinguish_a_complete_stop_from_small_records` → [`window_tests.mkt`](../toolchain/learn/window_tests.mkt)
- `distinct_keys_in_one_bucket_survive_growth` → [`history.mkt`](../toolchain/learn/history.mkt) — `different_keys_same_bucket`.
- `early_batch_recoveries_respect_probe_fit_and_preview_ties` → [`review_tests.mkt`](../toolchain/learn/review_tests.mkt)
- `early_reviews_distinguish_reversals_from_new_records` → [`review_tests.mkt`](../toolchain/learn/review_tests.mkt)
- `equal_distance_keys_do_not_hide_points_or_allow_repeated_queries` → [`sweep_tests.mkt`](../toolchain/learn/sweep_tests.mkt) — `equal_keys_still_visit_every_point_once`.
- `equal_weighted_keys_preserve_distinct_rows_across_wraparound_and_growth` → [`history.mkt`](../toolchain/learn/history.mkt) — `same_key_across_growth`.
- `equally_sparse_batches_wait_for_three_measured_fits` → [`window_tests.mkt`](../toolchain/learn/window_tests.mkt)
- `every_region_search_is_distinct_in_bounds_and_independent_of_the_budget` → [`region_tests.mkt`](../toolchain/learn/region_tests.mkt) — `replay_partial_and_target_runs`.
- `exact_full_width_shift_and_stopping` → [`big/fixed_tests.mkt`](../toolchain/learn/big/fixed_tests.mkt)
- `fading_and_renewed_sweeps_keep_different_fractions_of_the_winning_move` → [`recovery_tests.mkt`](../toolchain/learn/recovery_tests.mkt)
- `flat_projection_restarts_locally_without_losing_the_winner` → [`projection_tests.mkt`](../toolchain/learn/projection_tests.mkt) — `flat_or_rounded_batches_restart_locally`.
- `growing_probe_support_needs_a_fourth_batch_reversal_to_regroup` → [`sparse_tests.mkt`](../toolchain/learn/sparse_tests.mkt)
- `interactions_and_products_wider_than_a_machine_word` → [`big/fixed_tests.mkt`](../toolchain/learn/big/fixed_tests.mkt)
- `isolated_records_after_a_strong_middle_keep_most_of_the_winning_move` → [`sparse_tests.mkt`](../toolchain/learn/sparse_tests.mkt)
- `joint_steps_follow_small_cost_differences_near_the_type_maximum` → [`sweep_tests.mkt`](../toolchain/learn/sweep_tests.mkt) — `joint_steps_follow_costs_near_the_maximum`.
- `keep_a_winning_preview_only_after_the_third_batch_retreats` → [`window_tests.mkt`](../toolchain/learn/window_tests.mkt)
- `large_local_changes_keep_probes_near_the_incumbent_after_failed_steps` → [`sweep_tests.mkt`](../toolchain/learn/sweep_tests.mkt) — `large_local_changes_keep_the_last_probe_nearby`.
- `leaving_a_stalled_sweep_preserves_the_greedy_winner_and_prefix` → [`sweep_tests.mkt`](../toolchain/learn/sweep_tests.mkt) — `stalled_sweep_keeps_the_winner_and_prefix`.
- `midpoint_probes_use_the_rate_of_records_before_a_delayed_start` → [`window_tests.mkt`](../toolchain/learn/window_tests.mkt)
- `mixed_groups_cover_a_full_width_box_including_the_short_final_group` → [`sweep_tests.mkt`](../toolchain/learn/sweep_tests.mkt) — `full_width_box_includes_the_short_final_group`.
- `mixed_spans_take_exact_downhill_steps_in_a_balanced_batch` → [`projection_tests.mkt`](../toolchain/learn/projection_tests.mkt) — `mixed_spans_take_exact_downhill_steps`.
- `offset_sweep_reuses_the_corner_only_while_measuring_contrasts` → [`sweep_tests.mkt`](../toolchain/learn/sweep_tests.mkt) — `offset_sweep_uses_the_corner_only_for_contrasts`.
- `pool_keeps_colliding_feature_rows_separate` → [`big/fixed_tests.mkt`](../toolchain/learn/big/fixed_tests.mkt)
- `predictions_retain_rows_beyond_the_proposal_window` → [`history.mkt`](../toolchain/learn/history.mkt) — `nearest_across_window`.
- `productive_rough_search_postpones_the_projection` → [`projection_tests.mkt`](../toolchain/learn/projection_tests.mkt) — `a_productive_search_postpones_the_first_balanced_probe`.
- `productive_wide_sweep_keeps_the_original_step` → [`sweep_tests.mkt`](../toolchain/learn/sweep_tests.mkt) — `productive_sweeps_keep_the_original_step`.
- `projected_probes_balance_full_width_axes_and_follow_the_contrast` → [`projection_tests.mkt`](../toolchain/learn/projection_tests.mkt) — `full_width_contrasts_and_losing_centers`.
- `projection_rounded_to_the_center_does_not_charge_a_repeat` → [`projection_tests.mkt`](../toolchain/learn/projection_tests.mkt) — `flat_or_rounded_batches_restart_locally`.
- `quarter_review_needs_a_flat_window_and_two_record_centers` → [`sparse_tests.mkt`](../toolchain/learn/sparse_tests.mkt)
- `region_searches_exhaust_small_boxes_and_stop_on_any_failed_call` → [`region_tests.mkt`](../toolchain/learn/region_tests.mkt) — `exhaust_small_boxes_and_stop_at_every_failed_measurement`.
- `repeated_fine_probe_abandons_the_incomplete_direction` → [`sweep_tests.mkt`](../toolchain/learn/sweep_tests.mkt) — `repeated_fine_probes_abandon_incomplete_directions`.
- `repeated_small_gains_can_reopen_an_inconclusive_window` → [`projection_tests.mkt`](../toolchain/learn/projection_tests.mkt) — `repeated_small_gains_reopen_an_inconclusive_window`.
- `rising_probe_wins_and_a_reversed_fit_regroup_only_after_review` → [`projection_tests.mkt`](../toolchain/learn/projection_tests.mkt) — `rising_probe_wins_and_a_reversal_regroup_only_after_review`.
- `rising_records_after_two_flat_windows_keep_half_the_displacement` → [`window_tests.mkt`](../toolchain/learn/window_tests.mkt)
- `rough_joint_fits_recover_around_a_measured_winner` → [`recovery_tests.mkt`](../toolchain/learn/recovery_tests.mkt)
- `rough_search_keeps_each_measured_coordinate_improvement` → [`sweep_tests.mkt`](../toolchain/learn/sweep_tests.mkt) — `rough_search_keeps_each_improvement`.
- `scaled_coordinate_step_preserves_the_word_boundary` → [`sweep_tests.mkt`](../toolchain/learn/sweep_tests.mkt)
- `search_is_anytime_and_uses_outputs_to_select_queries` → [`big/fixed_tests.mkt`](../toolchain/learn/big/fixed_tests.mkt)
- `several_confirmations_of_one_record_do_not_count_as_continued_progress` → [`review_tests.mkt`](../toolchain/learn/review_tests.mkt)
- `shallow_slopes_on_wide_intervals_and_pinned_fields` → [`big/fixed_tests.mkt`](../toolchain/learn/big/fixed_tests.mkt)
- `six_rising_centers_can_narrow_a_fading_sweep` → [`sparse_tests.mkt`](../toolchain/learn/sparse_tests.mkt)
- `small_boxes_exhaust_without_duplicates_even_on_flat_objectives` → [`big/fixed_tests.mkt`](../toolchain/learn/big/fixed_tests.mkt)
- `smaller_probes_find_a_direction_when_coarse_steps_all_climb` → [`sweep_tests.mkt`](../toolchain/learn/sweep_tests.mkt) — `smaller_probes_find_the_deeper_well`.
- `sparse_probe_wins_keep_the_preview_and_blend_with_the_incumbent` → [`recovery_tests.mkt`](../toolchain/learn/recovery_tests.mkt)
- `sparse_records_require_progress_and_setbacks_in_both_windows` → [`sparse_tests.mkt`](../toolchain/learn/sparse_tests.mkt)
- `sparse_recovery_compares_measured_fits_across_a_deferred_center` → [`sparse_tests.mkt`](../toolchain/learn/sparse_tests.mkt)
- `sparse_reversals_use_the_measured_centers_after_four_batches` → [`sparse_tests.mkt`](../toolchain/learn/sparse_tests.mkt)
- `stalled_blocks_can_cross_a_barrier_or_a_plateau_without_extra_queries` → [`sweep_tests.mkt`](../toolchain/learn/sweep_tests.mkt) — `stalled_blocks_cross_a_barrier_or_plateau`.
- `strong_fit_crossing_half_the_corner_spread_allows_one_more_block` → [`window_tests.mkt`](../toolchain/learn/window_tests.mkt)
- `strong_initial_step_requires_a_stall_before_midpoint_recovery` → [`projection_tests.mkt`](../toolchain/learn/projection_tests.mkt)
- `two_record_bursts_after_a_flat_window_favor_the_local_winner` → [`sparse_tests.mkt`](../toolchain/learn/sparse_tests.mkt)
- `uniform_fits_match_full_width_steps_across_the_signed_limit` → [`review_tests.mkt`](../toolchain/learn/review_tests.mkt)
- `uniform_word_probes_match_the_full_width_path` → [`recovery_tests.mkt`](../toolchain/learn/recovery_tests.mkt)
- `uninformative_mixed_probes_return_to_local_search` → [`sweep_tests.mkt`](../toolchain/learn/sweep_tests.mkt) — `no_contrast_returns_to_a_single_axis`.
- `wide_boxes_keep_the_exact_measured_prefix_and_winner` → [`big/fixed_width_tests.mkt`](../toolchain/learn/big/fixed_width_tests.mkt)
- `wide_boxes_stop_immediately_on_a_late_hit_or_failure` → [`big/fixed_width_tests.mkt`](../toolchain/learn/big/fixed_width_tests.mkt)
- `wide_rough_search_slows_decay_only_after_large_variation` → [`sweep_tests.mkt`](../toolchain/learn/sweep_tests.mkt) — `only_large_variation_slows_decay`.

## `crates/makoto-learn/src/ordered.rs`

- `empty_singleton_signed_and_repeated_values` → [`general/ordered_tests.mkt`](../toolchain/learn/general/ordered_tests.mkt) — `empty_singleton_signed_and_repeated_values` checks all nine reductions on empty, signed, singleton and repeated inputs.
- `short_binary_traces_learn_rules_for_longer_inputs` → [`general/ordered_tests.mkt`](../toolchain/learn/general/ordered_tests.mkt) — `short_binary_traces_learn_rules_for_longer_inputs` fits short binary traces and replays longer traces for each reduction.

## `crates/makoto-learn/src/representation/places.rs`

- `affine_whole_fields_include_the_full_unsigned_domain` → [`representation/place_checks.mkt`](../toolchain/learn/representation/place_checks.mkt) — `affine_whole_fields_include_the_full_unsigned_domain` checks the single scale across the unsigned range in at most twelve queries.
- `mixed_radices_and_large_breakpoints` → [`representation/place_checks.mkt`](../toolchain/learn/representation/place_checks.mkt) — `mixed_radices_and_large_breakpoints` checks scales of 1, 3 and 15 and a large unsigned breakpoint.
- `scales_are_contextual_and_can_differ_by_field` → [`representation/place_checks.mkt`](../toolchain/learn/representation/place_checks.mkt) — `scales_are_contextual_and_can_differ_by_field` distinguishes ternary, decimal and whole fields in one context.

## `crates/makoto-learn/src/representation/tests.rs`

- `a_single_interaction_can_involve_twenty_four_fields` → [`representation/tests.mkt`](../toolchain/learn/representation/tests.mkt) — `one_interaction_can_span_twenty_four_fields` checks a single product containing all 24 inputs.
- `aligned_integer_terms_are_packed_only_after_fitting` → [`representation/tests.mkt`](../toolchain/learn/representation/tests.mkt) — `pack_aligned_integer_terms_after_fitting` checks 64 terms, the emitted mask and predictions on fresh rows.
- `coefficients_can_mix_different_places_and_radices` → [`representation/tests.mkt`](../toolchain/learn/representation/tests.mkt) — `coefficients_mix_places_and_radices` checks the three field scales and a predicted value of 1,049.
- `conflicting_interventions_cannot_be_published` → [`representation/tests.mkt`](../toolchain/learn/representation/tests.mkt) — `conflicting_interventions_and_invalid_coordinates` refuses contradictory answers and out-of-domain observations.
- `many_inputs_can_change_the_same_output_position` → [`representation/tests.mkt`](../toolchain/learn/representation/tests.mkt) — `many_fields_can_affect_the_same_output_position` checks all 24 single-field changes and the sum at maximum inputs.
- `same_observations_support_whole_and_nonbinary_coordinates` → [`representation/tests.mkt`](../toolchain/learn/representation/tests.mkt) — `whole_and_ternary_coordinates_from_the_same_inputs` compares identity and remainder modulo three on the same rows.

## `crates/makoto-learn/src/tests.rs`

- `a_balanced_tree_can_learn_an_arbitrary_byte_map_and_xor` → [`general/study.mkt`](../toolchain/learn/general/study.mkt) — `a_tree_holds_any_map_of_bytes` checks all 256 byte predictions and the depth-two XOR fit.
- `adjacent_intervals_do_not_overlap_and_ties_choose_first` → [`lookup/stride.mkt`](../toolchain/learn/lookup/stride.mkt) — `adjacent_intervals_and_repeated_observations` checks the first tied divisor and both orders of repeated observations.
- `all_channel_values_select_a_shift_within_one_level` → [`general/study.mkt`](../toolchain/learn/general/study.mkt) — `all_channel_values` checks that tolerance one selects divisor 256 across 65,536 inputs and exact fitting fails.
- `architecture_and_objective_control_the_integer_predictions` → [`general/study.mkt`](../toolchain/learn/general/study.mkt) — `the_goal_decides_between_a_constant_and_a_step` checks the constant six versus the exact step and accounts for validation rows.
- `boosted_checks_every_prefix_and_saturates_only_the_result` → [`general/study.mkt`](../toolchain/learn/general/study.mkt) — `only_the_final_sum_stops_at_the_range` checks both clamps, the emitted cost and rejection of unsafe partial sums.
- `emits_braced_candidates_with_short_circuit_neighbor_checks` → [`lookup/guard.mkt`](../toolchain/learn/lookup/guard.mkt) — `both_neighbor_checks_short_circuit` compares emitted text for both guarded neighbor checks.
- `generated_slot_does_not_shadow_arguments_or_teacher` → [`lookup/guard.mkt`](../toolchain/learn/lookup/guard.mkt) — `slot_preserves_all_three_bindings` checks the generated slot against both argument names and the teacher.
- `handles_u32_domain_boundaries_and_unreachable_ranks` → [`lookup/stride.mkt`](../toolchain/learn/lookup/stride.mkt) — `boundary_and_unreachable_ranks` checks unsigned limits and the surviving divisor for mixed reachable and unreachable ranks.
- `large_table_fits_stride_beyond_a_small_grid` → [`lookup/stride.mkt`](../toolchain/learn/lookup/stride.mkt) — `table_limits_and_large_divisors` recovers stride 5,000 and checks the table size limits.
- `minimize_total_error_then_divisor_in_both_families` → [`general/study.mkt`](../toolchain/learn/general/study.mkt) — `published_divisors` checks the effect of repeated labels on both families of tied divisors.
- `nested_tree_preserves_branch_order_cost_and_zero_bias` → [`general/study.mkt`](../toolchain/learn/general/study.mkt) — `code_costs_count_splits_and_sums` checks branch order, costs six and seven, and rejection of a missing child.
- `one_neuron_lowers_to_two_bounded_affine_branches` → [`general/study.mkt`](../toolchain/learn/general/study.mkt) — `one_unit_becomes_one_comparison` checks both signs of absolute difference on all byte pairs and the emitted branches.
- `rejects_empty_data_and_impossible_predictions` → [`general/study.mkt`](../toolchain/learn/general/study.mkt) — `published_divisors` rejects empty and contradictory scale samples alongside the empty and impossible rank cases in lookup/stride.mkt.
- `scale_fits_agree_with_full_divisor_enumeration` → [`general/study.mkt`](../toolchain/learn/general/study.mkt) — `divisors_match_a_full_enumeration` checks scale fits against an exhaustive search at each tolerance.
- `size_search_prefers_a_small_additive_model_on_stepped_sensors` → [`general/study.mkt`](../toolchain/learn/general/study.mkt) — `small_code_prefers_a_sum_of_steps` checks that the validated boosted fit predicts all 256 rows exactly.
- `speed_preference_only_applies_inside_the_error_budget` → [`general/study.mkt`](../toolchain/learn/general/study.mkt) — `published_divisors` checks the preferred divisor changes from 256 to 327 as the allowed error falls from 55 to 54.
- `stride_sweep_agrees_with_exhaustive_small_tables` → [`lookup/stride.mkt`](../toolchain/learn/lookup/stride.mkt) — `every_small_sorted_table_matches_direct_division` checks the winning divisor on 6,434 tables.
- `validation_cannot_relax_domain_or_arithmetic_checks` → [`general/study.mkt`](../toolchain/learn/general/study.mkt) — `search_refuses_malformed_rows_before_partitioning` rejects missing data, wrong dimensions and out-of-range values before validation.

## `crates/makoto-learn/src/tree/bounded/tests.rs`

- `equal_keys_move_together_even_at_signed_and_unsigned_limits` → [`general/study.mkt`](../toolchain/learn/general/study.mkt) — `equal_inputs_stay_together_at_the_ends_of_the_range` checks tied keys and predictions immediately around the extreme split.
- `fewer_tests_than_the_squared_error_split` → [`general/study.mkt`](../toolchain/learn/general/study.mkt) — `an_error_limit_needs_fewer_comparisons` compares the greedy error of two with a one-split fit inside tolerance one.
- `full_refit_recovers_an_exception_outside_the_shuffled_subset` → [`general/study.mkt`](../toolchain/learn/general/study.mkt) — `an_exception_outside_the_first_rows_is_found_again` checks that refitting covers all 4,097 rows and retains validation accuracy.
- `leaf_and_lookahead_limits_do_not_publish_an_unchecked_fit` → [`general/study.mkt`](../toolchain/learn/general/study.mkt) — `a_search_beyond_its_limits_gives_nothing` checks both refusal limits and the corresponding smaller successful fits.
- `lookahead_sees_xor_behind_seven_uninformative_columns` → [`general/study.mkt`](../toolchain/learn/general/study.mkt) — `two_levels_find_xor_behind_other_inputs` checks the single ranked depth-two solution on all 512 rows.
- `minimum_leaf_count_matches_every_small_contiguous_partition` → [`general/study.mkt`](../toolchain/learn/general/study.mkt) — `no_partition_of_five_rows_has_fewer_leaves` checks the minimum feasible leaf count and error against exhaustive partitions.
