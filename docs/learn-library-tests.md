# Learn library test coverage

The Rust paths and test names in this map are historical identifiers.

All 87 tests in `crates/makoto-learn` at the start of the bit-probe migration have Makoto checks. See the [retirement tracker](rust-retirement.md) for results.
The [earlier test index](learn-earlier-tests.md) covers another 292 library tests from `ba7a73b93`.

## `crates/makoto-learn/src/exact/tests.rs`

Run `sh toolchain/learn/exact/check.sh target/toolchain/makoto-seed` for the [interval](../toolchain/learn/exact/interval_tests.mkt), [sampling](../toolchain/learn/exact/sampler_tests.mkt), [minimax](../toolchain/learn/exact/minimax_tests.mkt), [polynomial fitting](../toolchain/learn/exact/fit_tests.mkt) and [scoring](../toolchain/learn/exact/polynomial.mkt) checks. The same study checks [model selection](../toolchain/learn/exact/search_tests.mkt), [plane boundaries](../toolchain/learn/exact/plane_tests.mkt), [segmented fits and tables](../toolchain/learn/exact/segment_tests.mkt) and [teacher queries](../toolchain/learn/exact/refine_tests.mkt). The [exact package command](../toolchain/learn/exact_command/lexisting_command.mkt) uses the Makoto search.

- `affine_coefficients_are_exact_at_every_magnitude` → [`fit_tests.mkt`](../toolchain/learn/exact/fit_tests.mkt#L98) — fit both signs of slopes and intercepts from 128 through 16,384 bits and recover the exact affine leaf on unseen inputs.
- `a_float_sized_perturbation_changes_the_model` → [`fit_tests.mkt`](../toolchain/learn/exact/fit_tests.mkt#L118) — distinguish three constant models a single unit apart around 2⁴⁰⁹⁶.
- `polynomials_include_cross_terms_and_large_centers` → [`fit_tests.mkt`](../toolchain/learn/exact/fit_tests.mkt#L143) — recover a shifted square’s linear coefficient, a large cross term and a degree-six polynomial.
- `half_integers_and_quotients_keep_an_exact_divisor` → [`fit_tests.mkt`](../toolchain/learn/exact/fit_tests.mkt#L194) — retain the exact divisors 2, 3 and 2³⁰⁰ through polynomial and affine fitting.
- `continuous_pieces_meet_exactly_without_nearby_observations` → [`plane_tests.mkt`](../toolchain/learn/exact/plane_tests.mkt#L39) — infer the unsampled corner of an absolute value up to 4,096 bits and check all seven nearby points.
- `oblique_and_crossing_boundaries_are_found_in_two_dimensions` → [`plane_tests.mkt`](../toolchain/learn/exact/plane_tests.mkt#L115) — fit oblique absolute values, maxima and crossing cuts from anchored stencils and check 300 fresh rows per teacher.
- `bisection_finds_a_jump_that_no_formula_predicts` → [`refine_tests.mkt`](../toolchain/learn/exact/refine_tests.mkt#L68) — isolate a 500-bit jump to adjacent inputs in fewer than 530 calls and report exhaustion at ten.
- `minimax_level_matches_exhaustive_search` → [`minimax_tests.mkt`](../toolchain/learn/exact/minimax_tests.mkt#L75) compares 60 exact fits with the largest half-gap over all 5,040 triples and checks each of the 540 residuals.
- `noise_leaves_the_smallest_reachable_error_and_short_constants` → [`search_tests.mkt`](../toolchain/learn/exact/search_tests.mkt#L81) — fit alternating noise of magnitude seven and distinguish size from accuracy when shortening large coefficients.
- `smooth_curves_use_pieces_within_a_budget` → [`segment_tests.mkt`](../toolchain/learn/exact/segment_tests.mkt#L41) — approximate a translated quartic on 200 points with fewer than 20 leaves and maximum error 200,000.
- `scores_count_clamped_predictions` → [`polynomial.mkt`](../toolchain/learn/exact/polynomial.mkt#L75) — clamp 300-bit extremes to bytes before scoring one exact prediction, maximum error three and total error four.
- `a_table_reproduces_unrelated_rows_and_is_never_automatic` → [`segment_tests.mkt`](../toolchain/learn/exact/segment_tests.mkt#L84) — fit all 20 unrelated rows with an explicit table and rule out table selection in automatic mode.
- `simplest_rationals_match_a_scan_of_denominators` → [`interval_tests.mkt`](../toolchain/learn/exact/interval_tests.mkt#L18) checks inclusion and the least denominator against an independent scan of 13,920 closed intervals.
- `malformed_observations_are_errors` → [`search_tests.mkt`](../toolchain/learn/exact/search_tests.mkt#L120) — reject empty, zero-width, mismatched and ragged exact data, negative tolerance and labels outside the range.
- `samples_respect_open_and_closed_ends` → [`sampler_tests.mkt`](../toolchain/learn/exact/sampler_tests.mkt#L60) checks all 400 distinct rows, matching seeded streams, both magnitude tails, axis lengths and bounds.

## `crates/makoto-learn/src/induction/tests.rs`

The [induction study](../toolchain/learn/induction/study.mkt) registers 18 direct probe tests and 40 teacher tests under their original names. Run them with [induction/check.sh](../toolchain/learn/induction/check.sh).

- `one_bit_recovers_close_guards_after_a_boundary_hit` → [`bit_teacher_tests.mkt`](../toolchain/learn/induction/bit_teacher_tests.mkt)
- `one_bit_revisits_a_lone_change_after_a_deferred_relationship_hit` → [`bit_teacher_tests.mkt`](../toolchain/learn/induction/bit_teacher_tests.mkt)
- `one_bit_retries_a_lone_boundary_change_after_eleven_levels` → [`bit_teacher_tests.mkt`](../toolchain/learn/induction/bit_teacher_tests.mkt)
- `one_bit_recovers_two_canceling_pairs_on_an_initially_flat_axis` → [`bit_teacher_cases.mkt`](../toolchain/learn/induction/bit_teacher_cases.mkt)
- `one_bit_recovers_pairs_still_flat_after_midpoints` → [`bit_teacher_cases.mkt`](../toolchain/learn/induction/bit_teacher_cases.mkt)
- `one_bit_recovers_a_close_pair_alongside_two_visible_changes` → [`bit_teacher_cases.mkt`](../toolchain/learn/induction/bit_teacher_cases.mkt)
- `one_bit_retries_a_cancelled_pair_beyond_the_fourteenth_bit` → [`bit_teacher_cases.mkt`](../toolchain/learn/induction/bit_teacher_cases.mkt)
- `one_bit_finds_a_narrow_pair_between_dyadic_cuts` → [`bit_teacher_cases.mkt`](../toolchain/learn/induction/bit_teacher_cases.mkt)
- `one_bit_still_bisects_after_both_axes_are_flat_at_depth_ten` → [`bit_teacher_cases.mkt`](../toolchain/learn/induction/bit_teacher_cases.mkt)
- `one_bit_finds_narrow_pairs_near_the_edge_of_a_cell` → [`bit_teacher_cases.mkt`](../toolchain/learn/induction/bit_teacher_cases.mkt)
- `one_bit_retries_when_both_pairs_hide_between_all_binary_cuts` → [`bit_teacher_cases.mkt`](../toolchain/learn/induction/bit_teacher_cases.mkt)
- `one_bit_retries_flat_cells_near_thirds_and_edges` → [`bit_teacher_cases.mkt`](../toolchain/learn/induction/bit_teacher_cases.mkt)
- `one_bit_staggers_flat_cuts_in_opposite_blocks` → [`bit_probe_tests.mkt`](../toolchain/learn/induction/bit_probe_tests.mkt)
- `one_bit_stops_a_flat_retry_after_two_distinct_brackets` → [`bit_probe_tests.mkt`](../toolchain/learn/induction/bit_probe_tests.mkt)
- `one_bit_bisects_the_eighth_next_to_the_midpoint_after_an_early_retry` → [`bit_teacher_cases.mkt`](../toolchain/learn/induction/bit_teacher_cases.mkt)
- `one_bit_staggers_cuts_after_two_or_more_flat_sweeps` → [`bit_teacher_cases.mkt`](../toolchain/learn/induction/bit_teacher_cases.mkt)
- `one_bit_staggers_the_first_retry_at_both_ends_and_near_quarters` → [`bit_teacher_cases.mkt`](../toolchain/learn/induction/bit_teacher_cases.mkt)
- `one_bit_staggers_the_last_binary_retry` → [`bit_teacher_cases.mkt`](../toolchain/learn/induction/bit_teacher_cases.mkt)
- `one_bit_reaches_the_first_quarter_of_an_outer_eighth` → [`bit_teacher_cases.mkt`](../toolchain/learn/induction/bit_teacher_cases.mkt)
- `one_bit_staggers_short_and_deep_cuts_in_reflected_cells` → [`bit_teacher_cases.mkt`](../toolchain/learn/induction/bit_teacher_cases.mkt)
- `one_bit_staggers_end_cells_after_the_last_flat_pass` → [`bit_teacher_cases.mkt`](../toolchain/learn/induction/bit_teacher_cases.mkt)
- `one_bit_finds_a_pair_near_an_edge_and_another_at_the_midpoint` → [`bit_teacher_cases.mkt`](../toolchain/learn/induction/bit_teacher_cases.mkt)
- `one_bit_tries_rounded_thirds_after_a_flat_sweep` → [`bit_teacher_cases.mkt`](../toolchain/learn/induction/bit_teacher_cases.mkt)
- `one_bit_keeps_sevenths_for_deeper_retries` → [`bit_teacher_cases.mkt`](../toolchain/learn/induction/bit_teacher_cases.mkt)
- `one_bit_checks_the_inner_quarters_with_two_visible_changes` → [`bit_teacher_cases.mkt`](../toolchain/learn/induction/bit_teacher_cases.mkt)
- `one_bit_separates_inner_guards_in_the_same_binary_cell` → [`bit_teacher_cases.mkt`](../toolchain/learn/induction/bit_teacher_cases.mkt)
- `one_bit_brackets_the_midpoint_behind_a_shared_guard` → [`bit_teacher_cases.mkt`](../toolchain/learn/induction/bit_teacher_cases.mkt)
- `one_bit_splits_the_outer_tenths_behind_a_shared_guard` → [`bit_teacher_cases.mkt`](../toolchain/learn/induction/bit_teacher_cases.mkt)
- `one_bit_keeps_the_fifth_next_to_the_staggered_cut` → [`bit_teacher_cases.mkt`](../toolchain/learn/induction/bit_teacher_cases.mkt)
- `one_bit_checks_just_inside_the_fifths_behind_a_shared_guard` → [`bit_teacher_cases.mkt`](../toolchain/learn/induction/bit_teacher_cases.mkt)
- `one_bit_staggers_quarters_and_fifths_behind_a_shared_guard` → [`bit_teacher_cases.mkt`](../toolchain/learn/induction/bit_teacher_cases.mkt)
- `one_bit_brackets_the_quarter_without_losing_the_nearby_tenth` → [`bit_teacher_cases.mkt`](../toolchain/learn/induction/bit_teacher_cases.mkt)
- `one_bit_splits_narrow_pairs_across_a_shared_block` → [`bit_teacher_cases.mkt`](../toolchain/learn/induction/bit_teacher_cases.mkt)
- `one_bit_splits_narrow_pairs_next_to_an_inner_grid_line` → [`bit_teacher_cases.mkt`](../toolchain/learn/induction/bit_teacher_cases.mkt)
- `one_bit_stops_on_well_separated_inner_changes` → [`bit_teacher_cases.mkt`](../toolchain/learn/induction/bit_teacher_cases.mkt)
- `one_bit_resumes_outer_search_before_refining_a_single_inner_change` → [`bit_probe_tests.mkt`](../toolchain/learn/induction/bit_probe_tests.mkt)
- `one_bit_limits_the_cost_of_a_single_nested_change` → [`bit_probe_tests.mkt`](../toolchain/learn/induction/bit_probe_tests.mkt)
- `one_bit_flat_sweep_hands_a_new_disagreement_to_interval_search` → [`bit_teacher_tests.mkt`](../toolchain/learn/induction/bit_teacher_tests.mkt)
- `one_bit_flat_retry_reuses_the_grid_and_respects_remaining_attempts` → [`bit_probe_tests.mkt`](../toolchain/learn/induction/bit_probe_tests.mkt)
- `one_bit_fills_the_word_edges_on_flat_and_boundary_changes` → [`bit_probe_tests.mkt`](../toolchain/learn/induction/bit_probe_tests.mkt)
- `one_bit_follows_nested_guards_near_either_word_edge` → [`bit_teacher_tests.mkt`](../toolchain/learn/induction/bit_teacher_tests.mkt)
- `one_bit_resolves_three_edge_changes_before_interior_refinement` → [`bit_probe_tests.mkt`](../toolchain/learn/induction/bit_probe_tests.mkt)
- `one_bit_bisects_three_visible_changes_without_filling_both_edges` → [`bit_probe_tests.mkt`](../toolchain/learn/induction/bit_probe_tests.mkt)
- `one_bit_skips_flat_edge_fill_when_another_field_changes` → [`bit_probe_tests.mkt`](../toolchain/learn/induction/bit_probe_tests.mkt)
- `one_bit_checks_flat_midpoints_before_filling_edges` → [`bit_probe_tests.mkt`](../toolchain/learn/induction/bit_probe_tests.mkt)
- `one_bit_bisects_four_inner_guards_from_their_endpoints` → [`bit_probe_tests.mkt`](../toolchain/learn/induction/bit_probe_tests.mkt)
- `one_bit_skips_redundant_quarters_between_close_landmarks` → [`bit_probe_tests.mkt`](../toolchain/learn/induction/bit_probe_tests.mkt)
- `one_bit_checks_both_short_edge_offsets_in_reflected_blocks` → [`bit_probe_tests.mkt`](../toolchain/learn/induction/bit_probe_tests.mkt)
- `one_bit_alternates_quarter_splits_across_short_groups` → [`bit_probe_tests.mkt`](../toolchain/learn/induction/bit_probe_tests.mkt)
- `one_bit_subdivides_the_observed_gap_with_label_only_rows` → [`bit_probe_tests.mkt`](../toolchain/learn/induction/bit_probe_tests.mkt)
- `one_bit_refines_thirds_on_retry_and_behind_a_shared_guard` → [`bit_teacher_cases.mkt`](../toolchain/learn/induction/bit_teacher_cases.mkt)
- `one_bit_limits_the_fine_grid_when_both_changes_are_visible` → [`bit_probe_tests.mkt`](../toolchain/learn/induction/bit_probe_tests.mkt)
- `one_bit_cancelled_pair_keeps_the_bisection_reserve` → [`bit_probe_tests.mkt`](../toolchain/learn/induction/bit_probe_tests.mkt)
- `one_bit_fine_grid_uses_distinct_cuts_on_short_words` → [`bit_probe_tests.mkt`](../toolchain/learn/induction/bit_probe_tests.mkt)
- `one_bit_confirms_an_early_shift_before_requesting_bits` → [`bit_teacher_tests.mkt`](../toolchain/learn/induction/bit_teacher_tests.mkt)
- `one_bit_finishes_training_neighbors_while_point_slots_remain` → [`bit_teacher_tests.mkt`](../toolchain/learn/induction/bit_teacher_tests.mkt)
- `one_bit_requires_the_requested_signal_and_no_others` → [`bit_teacher_tests.mkt`](../toolchain/learn/induction/bit_teacher_tests.mkt)
- `changing_bits_cannot_override_labels_or_exhaust_the_query_budget` → [`bit_teacher_tests.mkt`](../toolchain/learn/induction/bit_teacher_tests.mkt)

## `crates/makoto-learn/src/regression.rs`

The [general learner study](../toolchain/learn/general/study.mkt) runs through [general/check.sh](../toolchain/learn/general/check.sh).

- `integer_refit_handles_signed_division_and_redundant_features` → [`signed_division_and_repeated_inputs`](../toolchain/learn/general/study.mkt#L202) checks three divisors on every signed byte pair.
- `one_unit_generalizes_to_every_byte_pair` → [`one_unit_covers_every_pair_of_bytes`](../toolchain/learn/general/study.mkt#L232) checks the first two fits agree and enumerates every byte pair for difference, minimum and maximum.
- `close_knots_are_resolved_at_machine_boundaries` → [`close_thresholds_near_the_largest_input`](../toolchain/learn/general/study.mkt#L257) checks the shifted absolute value and unsigned 32-bit saturation.
- `extra_units_improve_a_held_out_curve` → [`more_units_follow_a_curve_more_closely`](../toolchain/learn/general/study.mkt#L297) compares both complete fits at widths 1, 2, 4 and 8, then checks that the held-out error improves twice and ends at most two.
- `constant_or_dependent_columns_do_not_create_spurious_units` → [`equal_rows_need_no_unit`](../toolchain/learn/general/study.mkt#L318) refuses an empty affine fit and predicts 82 for repeated rows with no hidden unit at any width.

## `crates/makoto-learn/src/regression/deep.rs`

The [general learner study](../toolchain/learn/general/study.mkt) runs through [general/check.sh](../toolchain/learn/general/check.sh).

- `auto_discovers_a_genuine_second_layer_and_generalizes` → [`the_largest_of_three_needs_a_second_layer`](../toolchain/learn/general/study.mkt#L371) repeats the search and compares every split, trial, coefficient and rank, then checks both layer dependencies and the held-out predictions.
- `depth_tracks_the_number_of_nonlinear_comparisons` → [`depth_follows_the_number_of_comparisons`](../toolchain/learn/general/study.mkt#L429) checks depth, the number and direction of emitted comparisons for minima and maxima, and the absence of `raw`.
- `adaptive_bias_fits_an_unseen_turn_on_a_folded_coordinate` → [`a_second_turn_on_a_folded_input`](../toolchain/learn/general/study.mkt#L458) checks second-layer bias 77 and predictions across all 256 inputs.
- `layers_share_only_preceding_values_and_reject_unsafe_arithmetic` → [`later_layers_read_earlier_ones_within_range`](../toolchain/learn/general/study.mkt#L477) checks the emitted first hidden unit, all signed byte predictions, overflow and rejection of an extra final weight during prediction and emission.

## `crates/makoto-learn/src/wide.rs`

Run `sh toolchain/learn/wide/check.sh target/toolchain/makoto-seed` for the [model comparison](../toolchain/learn/wide/selection_tests.mkt) and [column selection](../toolchain/learn/wide/study.mkt). The [selector](../toolchain/learn/wide/selection.mkt) uses the general fitter and the bit forest on the same split. The [wide record adapter](../toolchain/learn/wide_command/lwide_fit.mkt) supplies the model and validation data to Kamotsu.

- `same_inputs_choose_distinct_families_from_labels` → [`selection_tests.mkt`](../toolchain/learn/wide/selection_tests.mkt#L46) — switch among constant, affine and bit-tree models on the same 24-column inputs, keep both tree trials and check validation and all predictions.
- `numeric_ensembles_keep_their_limits_in_wide_search` → [`selection_tests.mkt`](../toolchain/learn/wide/selection_tests.mkt#L77) — retain boosted trials at depth limits one and two with capacity eight and refit every trial on all 256 rows.
- `unsupported_numeric_width_and_malformed_observations` → [`selection_tests.mkt`](../toolchain/learn/wide/selection_tests.mkt#L106) — route 64-bit data to a bit tree without numeric columns and reject out-of-width and contradictory rows.

## `crates/makoto-learn/src/wide/numeric.rs`

- `selection_uses_only_training_rows_and_prefers_a_copy` → [`study.mkt`](../toolchain/learn/wide/study.mkt#L29) — screen only training rows, exclude the 64-bit field and select the copy in column 18 before columns 2 through 16.
- `constant_output_breaks_ties_in_input_order` → [`study.mkt`](../toolchain/learn/wide/study.mkt#L47) — keep all three columns in input order for a constant output, including the constant column.
