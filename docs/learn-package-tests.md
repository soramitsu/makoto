# Learn package test coverage

All 194 tests across 29 files have Makoto checks. The Rust paths and test names are historical identifiers.
The [earlier test index](learn-earlier-tests.md) covers three additional package tests from `ba7a73b93`.

Run the [lookup suite](../toolchain/learn/training/lookup-check.sh) with `LOOKUP_TESTS=all` and the [numeric suite](../toolchain/learn/training/numeric-check.sh) with `NUMERIC_TESTS=all` for the package checks, including native execution. Both take the seed and the complete Kamotsu executable.

The shared `report` helper in `crates/kamotsu/tests/learn.rs` required a `makoto.learn.v1` report with the selected names and a positive proof obligation count. The exact and minimization suites have their own report checks. The loop refinement tests also call the prover directly.

The [evaluation](../toolchain/learn/evaluate/check.sh), [package review](../toolchain/learn/review/check.sh) and [induction](../toolchain/learn/induction/check.sh) suites check separate parts of these workflows. See the [retirement tracker](rust-retirement.md) for the runs and their scope.

## `crates/kamotsu/tests/learn.rs`

- `both_models_compose_without_changing_the_inputs_or_contracts` → [Composition](../toolchain/learn/training/lookup-check.sh) — Match both event reports, the review pin and the source digest between tone and lookup. Preserve inputs and specifications, remove the final report, replay all 98 obligations and run the examples.
- `the_fitted_stride_depends_on_the_keys` → [Stride and unseen inputs](../toolchain/learn/training/lookup-check.sh) — verify divisor 13, 96 obligations and the emitted division. The [independent event checker](../toolchain/learn/training/ltrain_lookup_test.mkt) requires observed indices 1, 1 and 2 and distinguishes an allowed alternative from the observed result.
- `malformed_options_and_invalid_keys_publish_nothing` → [Command refusals](../toolchain/learn/training/lookup-check.sh) — the three option errors return 2 with `K0001`. All six invalid key files return 1 with `K0603`. No refusal leaves a report, staging path or package.
- `duplicate_training_keys_keep_their_rank_but_always_defer_to_the_teacher` → [Duplicate keys](../toolchain/learn/training/lookup-check.sh) — match the saved report and command event for divisor 10, three observations, three direct hits and five inputs. Independently replay 96 obligations and check zero assumptions.
- `a_different_channel_and_default_destination_use_the_selected_names` → [Numeric package tests](../toolchain/learn/training/numeric-check.sh) — Publish to the default destination, keep `pixel / 300` in the selected function, check all 65,536 inputs and reload the input package.
- `invalid_fits_and_output_paths_leave_the_input_package_loadable` → [Numeric package tests](../toolchain/learn/training/numeric-check.sh) — Refuse an impossible fit, a changed review pin and four protected destinations. Check the original files and replay all 87 obligations.
- `missing_teachers_and_incompatible_signatures_are_rejected` → [Numeric package tests](../toolchain/learn/training/numeric-check.sh) — Refuse the missing tone function and the incompatible search signature with `K0603`. The destination parent stays empty.
- `an_unproved_teacher_is_refused_even_when_its_samples_fit` → [Numeric package tests](../toolchain/learn/training/numeric-check.sh) — Changing the rounding offset to 127 fails the teacher proof even though the requested budget allows an error of one.
- `the_requested_error_budget_cannot_override_a_stronger_postcondition` → [Numeric package tests](../toolchain/learn/training/numeric-check.sh) — Strengthen the target to require exact rounding at 129 and check that the failed proof leaves neither the target nor a staging directory.
- `an_existing_output_directory_is_never_overwritten` → [Existing destination](../toolchain/learn/training/lookup-check.sh) — Both tone and lookup return status 1 with `K0603` and leave only the unchanged `learn.json` sentinel.
- `automatic_search_selects_distinct_models_and_replays_each_contract` → [Numeric package tests](../toolchain/learn/training/numeric-check.sh) — Replay all four chained packages, compare the emitted sources and specifications, check formatting and run the 31 examples.
- `proof_failure_advances_to_a_different_architecture` → [Numeric package tests](../toolchain/learn/training/numeric-check.sh) — Check the four rejected attempts and the accepted tree at rank four. Forcing the constant fails its postcondition and publishes nothing.
- `sampled_error_is_distinct_from_proof_and_unseen_inputs` → [Numeric package tests](../toolchain/learn/training/numeric-check.sh) — Refuse malformed inputs and a one-sided affine fit. The ten supplied rows fit a ReLU exactly and replay 117 obligations without an exhaustive claim.
- `sampled_structured_output_restores_signed_array_and_boolean_fields` → [Numeric package tests](../toolchain/learn/training/numeric-check.sh) — Two 128-row fits of a signed pair with a Boolean produce identical source and reports. Replay 91 obligations and all 15 examples.
- `accuracy_search_recovers_exact_rounding_while_static_latency_prefers_a_shift` → [Numeric package tests](../toolchain/learn/training/numeric-check.sh) — Check the accepted static trials, divisors 257 and 256, and 65,536 versus 49,280 exact results. Neither report has native timings.

## `crates/kamotsu/tests/learn/automatic.rs`

- `a_teacher_can_generate_named_and_default_targets_in_a_separate_package` → [Numeric package tests](../toolchain/learn/training/numeric-check.sh) — Check appended contracts and implementation bytes for both names, with 118 and 125 obligations and no assumptions.
- `a_lone_teacher_with_examples_in_its_implementation_needs_no_wrapper` → [Numeric package tests](../toolchain/learn/training/numeric-check.sh) — Keep the inherited contract and both inline examples. All four examples agree with native execution.

## `crates/kamotsu/tests/learn/bit_tree.rs`

- `learns_a_nested_word_past_the_numeric_feature_limit` → [Training command](../toolchain/learn/training/families-check.sh) — Missing samples fail before publication. The bit tree learns `r.signal.level` from 512 rows and matches all 5,120 observations.
- `automatic_search_prefers_an_affine_projection_on_a_wide_record` → [Training command](../toolchain/learn/training/families-check.sh) — Both implicit and explicit auto select the affine field read on 31 coordinates. Both proved packages pass all five examples.
- `discovery_learns_direct_wires_without_family_trials` → [Training command](../toolchain/learn/training/families-check.sh) — Discovery emits the direct field read with no graph nodes or family trials.
- `learned_representation_keeps_a_copied_field_whole` → [Training command](../toolchain/learn/training/families-check.sh) — The proved numeric expansion uses just scale 1 and omits trials, trees and graphs.
- `induction_learns_a_single_field_read_on_a_wide_record` → [Training command](../toolchain/learn/training/families-check.sh) — Size and learned ranking agree on the one-instruction program, queries and search counters. Only learned ranking records a cost digest.
- `memory_learns_a_copied_field_on_a_wide_record` → [Training command](../toolchain/learn/training/families-check.sh) — The memory model counts every additional query and excludes fields from unrelated model families.
- `wide_record_search_respects_explicit_overrides` → [Training command](../toolchain/learn/training/families-check.sh) — Explicit native selection and the numeric tree return distinct `K0603` reasons without creating a package.
- `counterexamples_catch_a_rare_pair_before_the_independent_panels` → [Induction package checks](../toolchain/learn/training/induction-check.sh) — `pair8` checks 65,408 additional queries, 65,536 exhaustive checks, one repair, the work sum and an independent holdout before running the hidden pair.
- `wide_counterexamples_report_only_the_checked_grid` → [Induction package checks](../toolchain/learn/training/induction-check.sh) — `pair64` bounds the grid by the actual checked inputs, requires nonexhaustive coverage and one correction, then runs the published example.
- `guided_probes_find_a_full_width_exception_outside_the_validation_panels` → [Induction package checks](../toolchain/learn/training/induction-check.sh) — `guided` checks two guidance values, at least nine probes, one correction and no grid. Four examples exercise the exception and its neighbors.
- `comparison_feedback_recovers_a_full_width_pair_without_values` → [Induction package checks](../toolchain/learn/training/induction-check.sh) — `feedback` enforces the 131,072 query limit, one repair and no supplied or guided values. The published package passes four new examples.
- `comparison_feedback_recovers_three_disjoint_full_width_pairs` → [Induction package checks](../toolchain/learn/training/induction-check.sh) — `three-feedback` checks the three repairs, the 65,536 query budget and absence of bit counts. It adds 12 positive, cross-pair and neighbor examples after publication.
- `one_bit_feedback_recovers_three_disjoint_full_width_pairs` → [Induction package checks](../toolchain/learn/training/induction-check.sh) — `three-bit` requires three corrections and bounds the bit count between the feedback and total calls. All 12 new examples run on the published source.
- `one_bit_feedback_rejects_input_values_before_publication` → [Induction package checks](../toolchain/learn/training/induction-check.sh) — `bit-values` requires a failure naming `--probe-values` and opaque mode without publishing a package or reporting success.
- `opaque_probe_values_recover_a_full_width_xor_exception` → [Induction package checks](../toolchain/learn/training/induction-check.sh) — `not-distinct` rejects a repeated value. `opaque` verifies the six-word digest, query bounds and one repair without guidance or feedback before four unseen calls.
- `opaque_probes_learn_both_edges_of_a_hidden_u64_interval` → [Induction package checks](../toolchain/learn/training/induction-check.sh) — `interval` requires one range guard, bounded opaque queries and no guidance. Four additional examples check both sides of both edges.
- `exhaustive_cannot_silently_downgrade_on_a_wide_record` → [Training command](../toolchain/learn/training/families-check.sh) — Exhaustive induction reports the 16-bit bound before publication.

## `crates/kamotsu/tests/learn/counts.rs`

- `sequence_promotes_to_a_raw_feature_sum_and_keeps_position_past_255` → [Stream count checks](../toolchain/learn/training/sequence_checks/counts-check.sh) — `count-sum` checks the unit-weight raw sum and the low-byte position rule across the 255 boundary. Both native attempts and the static package pass without extra hidden-state pooling.
- `scaled_tree_count_is_independent_of_clipped_hidden_state` → [Count checks](../toolchain/learn/training/sequence_checks/counts-check.sh) — `stream-count` replays both selections, checks twice the unclipped sum plus one, rejects a public owned-vector C export, counts two internal traversals and checks all 16,387 output bytes at depth 8,193.
- `reject_bad_or_missing_horizons_before_fitting` → [Stream count checks](../toolchain/learn/training/sequence_checks/counts-check.sh) — Require K0603 mentioning `steps` and no published package for a missing horizon, a negative integer, a fraction, a string and an object.
- `graph_edge_counts_apply_a_negative_bias_without_underflow` → [Count checks](../toolchain/learn/training/sequence_checks/counts-check.sh) — Check the clipped edge count minus two in native and static selection, including the domain through six edges.

## `crates/kamotsu/tests/learn/custom_stop.rs`

- `predicate_takes_the_full_position_and_fixes_the_context_width` → [Caller-supplied guards](../toolchain/learn/training/sequence_checks/guards-check.sh) — Verify the published one-channel guard and replay the identity proof. The interpreter refuses missing arguments and checks positions 0, 256, 257, 258 and 514.
- `tree_calls_guard_with_every_row_and_context_channel` → [Caller-supplied guards](../toolchain/learn/training/sequence_checks/guards-check.sh) — Check the two-channel tree guard over 58 rows with native selection, then replay the reservation proof without the teacher package.
- `refuse_bad_signature_effects_and_wrong_stopping_decisions_before_publication` → [Caller-supplied guards](../toolchain/learn/training/sequence_checks/guards-check.sh) — Check K0603 for all six errors and require that none writes a package or emits a success event.

## `crates/kamotsu/tests/learn/equivalence_modes.rs`

- `executable_comparisons_require_the_selected_method` → [Comparison modes](../toolchain/learn/equivalence/modes-check.sh) — Verify identity, scalar, control-flow and loop proofs, replay the chosen method and refuse an inapplicable method.
- `automatic_comparison_cannot_skip_replay_by_removing_selection` → [Comparison modes](../toolchain/learn/equivalence/modes-check.sh) — Remove the automatic selection field and require a replay refusal.
- `structural_normalization_and_full_state_are_distinct_proofs` → [Comparison modes](../toolchain/learn/equivalence/modes-check.sh) — Check the normalized guard and semantic state proofs separately. The legacy semantic option must emit the same full-state report.
- `a_hidden_mutation_requires_an_explicitly_weaker_claim` → [Comparison modes](../toolchain/learn/equivalence/modes-check.sh) — Reject the hidden write under strict modes. Replay the precise observation list and reject removed, changed or invalid paths.
- `partial_observations_still_require_equal_returns_and_cannot_enable_tuning` → [Comparison modes](../toolchain/learn/equivalence/modes-check.sh) — Refuse unequal returns, inconsistent modes, missing observations and tuning under a return-only claim. No failed request publishes a package.

## `crates/kamotsu/tests/learn/exact.rs`

- `an_unbounded_affine_function_is_learned_proved_and_evaluated` → [Large integer replay](../toolchain/learn/exact_command/command_check.sh) and [independent arithmetic](../toolchain/learn/exact_command/answers_check.sh) — Recompute the slope, intercept and five predictions, including an input above `2^16384`. Run `prove`, both test modes and the refusal to overwrite. Check the complete lock against the active build.
- `hidden_boundaries_near_two_to_the_500_are_located_exactly` → [Large integer replay](../toolchain/learn/exact_command/command_check.sh) and [independent arithmetic](../toolchain/learn/exact_command/answers_test.mkt) — Check the two piecewise models, five inputs apiece around `2^500 + 98765`, and the jump’s exact limit and predecessor.
- `records_arrays_and_mixed_widths_keep_their_layout` → [Exact package replay](../toolchain/learn/exact_command/command_check.sh) — `first` and `contract` cover a Boolean branch, mixed signed and unsigned fields, an array of large integers, native tests and saved predictions at the `u64` limit.
- `labeled_examples_keep_quoted_and_bare_numbers_exact` → [Standalone command](../toolchain/learn/exact/standalone-check.sh) — Fit all twelve alternating bare and quoted rows. Check the slope, intercept, split and null bound, then prove, run native tests, build an unreviewed release and evaluate both spellings of `2^5000 + 1`.
- `an_unnamed_table_needs_no_module_in_the_current_package` → [Standalone command](../toolchain/learn/exact/standalone-check.sh) — Fit ten `u128` and `i128` boundary pairs inside a package without `model`. Check the training and holdout errors, counts of retained examples, a second small table, unchanged sources and refusal of the explicit name.
- `unproved_contract_examples_are_named_and_publish_nothing` → [Standalone command](../toolchain/learn/exact/standalone-check.sh) — Generate the original twelve rows and two 300-bit outputs. Require a proved report on success or all four diagnostic fragments and no output package on failure.
- `malformed_tables_publish_nothing` → [Standalone command](../toolchain/learn/exact/standalone-check.sh) — Require status 1, `K0603`, the original diagnostic fragment and no destination on each of [eleven malformed tables](../toolchain/learn/exact/malformed-tables.txt).
- `noisy_examples_report_the_reachable_error_before_publishing` → [Standalone command](../toolchain/learn/exact/standalone-check.sh) — Regenerate all sixty wide observations. Require no package before retry, use the suggested budget, check both measured errors and the null formal bound, and compare the saved and printed reports.
- `predictions_outside_the_result_type_are_clamped_by_the_contract` → [Standalone command](../toolchain/learn/exact/standalone-check.sh) — Fit and prove `scale::up`, check `u64::MAX` in the contract and evaluate the four original inputs from `−2^300` through `2^9000`.
- `preconditions_are_respected_and_failures_are_errors` → [Private and bounded cases](../toolchain/learn/exact_command/command_check.sh) and [independent checks](../toolchain/learn/exact_command/answers_check.sh) — Check the two copies of the BigUint precondition, skipped inputs, four evaluation refusals, a missing teacher and the full 21-point residue table after the unbounded refusal.
- `comparisons_report_signed_and_absolute_errors` → [Evaluation options and comparisons](../toolchain/learn/evaluate_command/command_check.sh) — Replay the [recorded rows and diagnostics](../toolchain/learn/evaluate_command/recorded/compare.txt) for signed errors, absolute totals, limits 6 and 7, invalid inputs, incompatible signatures and the maximum `u32` input. Build `q` matched all 56 answers in the two groups.
- `a_predeclared_target_keeps_its_contract` → [Exact package replay](../toolchain/learn/exact_command/command_check.sh) — `contract` compares the declared spec byte for byte, checks a prediction at `2^3000` and refuses to replace an occupied implicit name.
- `the_published_example_data_learns_and_compares` → [Standalone command](../toolchain/learn/exact/standalone-check.sh) — Fit the published `examples/learn-bigint/observations.json`, compare the record with `learn.json`, and require exact holdout predictions and positive proof counts with no open obligations.
- `the_bigint_walkthrough_runs_as_written` → [BigInt walkthrough](../toolchain/learn/exact_command/walkthrough_check.sh) — Run every `sh` block in order. Check every displayed line, both error totals, the two three-evaluation runs and the resumed search with eight saved evaluations. The [run without an error budget](../toolchain/learn/exact_command/no_budget_check.sh) must exit 1 within 120 CPU seconds and 1 GiB, reproduce the full K0603 diagnostic (973558433 on 347 inputs, suggested budget 973870003), and leave no output package.
- `a_private_function_without_a_contract_can_be_measured` → [Private command replay](../toolchain/learn/exact_command/command_check.sh) and [private precondition](../toolchain/learn/exact_command/answers_check.sh) — Verify three quadratic outputs and the minimum independently. Check the absent error bound, native execution, a private definition with `requires`, the missing public spec and the sealed-target refusal.

The [refusal check](../toolchain/learn/exact_command/no_budget_check.sh)
runs the [BigInt example](../examples/learn-bigint/README.md) in a fresh
package with `learn --item cost::calculate --out learned`. The first two
measurements come from the retirement run. The
[focused package driver](../toolchain/learn/exact_command/package_build.sh)
and the installed Kamotsu both used seed-10 and `-O2` on macOS arm64.

| Run | CPU seconds | Memory | Outcome |
| --- | ---: | ---: | --- |
| Reference | 34 | 48 MB | K0603, exit 1 |
| Makoto before the workspace change, build `s` | 771 | 15 GB | Stopped without an answer |
| Makoto with reusable word buffers, focused driver | 24.73 | 704.6 MiB peak | Identical K0603, exit 1 |
| Makoto with reusable word buffers, installed Kamotsu `918dda56` | 24.71 | 699.1 MiB peak | Identical K0603, exit 1 |

The interrupted run had already used over 31 times as much CPU time as
the installed driver. Both completed Makoto runs stayed below
the 1 GiB limit and used substantially more memory than the reference.
The installed driver also passed the rest of the walkthrough, including
evaluation, minimization and resuming a saved search.

In a separate run, the suggested `--max-error 973870003` produced the same
piecewise formulas and report as the focused driver. The maximum measured
error on 64 held-out inputs was 971027648. The unreviewed local release
and its locked rebuild matched byte for byte. Both verified all 43 goals.
Changing the threshold in `cost.mkt` from `-10891327340` to `-10891327339`
made verification reject the original Ofuda with O0701. The proof covers
the emitted formulas. The error against the teacher remains a measurement.

### Verifying the learned package after relocation

The arm64 macOS installation of Kamotsu `918dda56` verified the original
release from an unpacked archive in a path containing spaces. With an
empty cache and no Lean installation on the search path, the verifier
replayed all 43 evidence objects without proof search. A locked local
rebuild from the same sources reproduced the artifact, Ofuda, evidence
and lock byte for byte. Both verifications used `--unreviewed`.

The verifier refused an extra newline in the artifact with K0403, an
extra newline in one evidence file with O0804 and the changed cutoff
above with O0701. The [installation checks](../toolchain/driver/stages-check.sh)
also rejected a missing or changed `learn-minimize` helper. The unpacked
driver matched all 39 cases in the `scalar` and `command` groups of the
[minimizer replay](../toolchain/learn/minimize_command/check.sh).

For the [archive check](../toolchain/package.sh), the embedded source
inventory matched build ID `c079b5ae` in the lock. All 1,329 input
digests matched the checkout, including 431 Learn inputs. The
[driver build](../toolchain/driver/build.sh) reproduced `learn-minimize`
from the source archive with the snapshot compiler. Repacking with
`--stages` reused the other executables and reproduced both archives
byte for byte.

## `crates/kamotsu/tests/learn/feature_graphs.rs`

- `generated_feature_graphs_fit_without_observation_files_or_timing` → [Feature package checks](../toolchain/learn/training/feature_checks/check.sh) — `generated` checks 128 exact rows, node weights `[1,2]`, edge weights `[2,-1]` and no native timing.
- `automatic_selection_uses_both_node_and_edge_channels` → [Feature package checks](../toolchain/learn/training/feature_checks/check.sh) — `features` checks both channel counts and weights over 32 exact rows and evaluates nine unseen cases including clipping, parallel edges, malformed channels and oversized graphs.
- `eight_hops_propagate_signed_attributes_on_every_edge` → [Feature package checks](../toolchain/learn/training/feature_checks/check.sh) — `relays` checks 48 exact rows and both signed projections. The unseen eight-edge chain returns 21 and the self-loop returns 199.
- `invalid_feature_rows_are_rejected_before_training_or_publication` → [Feature package checks](../toolchain/learn/training/feature_checks/check.sh) — `invalid` distinguishes nine graph row errors from an aggregate limit and requires `K0603` with no package every time.
- `eight_hops_distinguish_walks_of_length_seven_and_eight` → [Feature package checks](../toolchain/learn/training/feature_checks/check.sh) — `walks` refuses seven hops, fits 24 rows at eight hops and checks five independent answers including the seven-edge and eight-edge walks.
- `adaptive_hidden_width_keeps_supply_and_demand_separate` → [Feature package checks](../toolchain/learn/training/feature_checks/check.sh) — `balance` rejects one hop and width one. Check 48 exact fits, identity propagation at width two, signed readout, two measured candidates and five independent answers.
- `explicit_hidden_width_works_with_a_single_node_column` → [Feature package checks](../toolchain/learn/training/feature_checks/check.sh) — `relay` checks width three in every trial, one node channel, no edge channels, twelve exact fits and an unseen four-hop chain.

## `crates/kamotsu/tests/learn/fold_extra.rs`

- `fold_distinguishes_missing_tail_from_a_zero_valued_child` → [Shape checks](../toolchain/learn/training/shapes-check.sh) — `list` separates `tail?` and `tail.result`, checks four exact fits, the unchanged specification and the native six-edge example.

## `crates/kamotsu/tests/learn/function.rs`

- `graph_and_tree_infer_different_deadlines_past_255` → [Sequence proof checks](../toolchain/learn/training/sequence_checks/claims-check.sh) — Check 257 and 300 offsets and replay both shapes under identity, finite inputs and allocation failure. Check 56 graph and 132 tree paths, without timing a rejected candidate.
- `replay_nested_fusion_with_a_redundant_reservation` → [Sequence proof checks](../toolchain/learn/training/sequence_checks/claims-check.sh) — `nested-fusion` checks two nested loops, the unchanged source, all allocation outcomes and the 2-to-1 elision counts. Refuse a changed teacher count.
- `repeated_failure_is_distinct_from_an_empty_success` → [Sequence proof checks](../toolchain/learn/training/sequence_checks/claims-check.sh) — `allocations` replays all 264 paths across 88 inputs, rejects a changed count and distinguishes an empty success from failures at both requests, even when ordinary execution still agrees.

## `crates/kamotsu/tests/learn/fusion.rs`

- `independent_pooling_loops_fuse_under_both_allocation_policies` → [Sequence proof checks](../toolchain/learn/training/sequence_checks/claims-check.sh) — Check both loops, accumulators, array bounds and reservation counts, reject an extra reservation in strict mode and detect a changed loop count.

## `crates/kamotsu/tests/learn/generalize.rs`

- `unseen_contexts_and_strict_proofs_both_gate_native_selection` → [Sequence proof checks](../toolchain/learn/training/sequence_checks/claims-check.sh) — Check the two symbolic rules over 5,275 and 10,107 output rows, replay the identity proofs and compare 352 graph and 144 tree contexts. Only the finite claims admit both timed candidates.
- `a_rule_that_only_fits_even_training_totals_cannot_pass_the_held_out_domain` → [Sequence proof checks](../toolchain/learn/training/sequence_checks/claims-check.sh) — Edit the graph teacher to stop early on one, require an equivalence counterexample on the held-out domain and no output package.
- `replay_rederives_the_dependence_from_core` → [Sequence proof checks](../toolchain/learn/training/sequence_checks/claims-check.sh) — `dependent-fusion` replays the depth-two proof and rejects a forged claim of zero dependencies.

## `crates/kamotsu/tests/learn/independent.rs`

- `learned_lengths_pass_native_selection_and_replay_every_input_in_the_domain` → [Sequence proof checks](../toolchain/learn/training/sequence_checks/claims-check.sh) — Check both thresholds and all 16 training inputs, replay 728 graphs and 356 trees, then reject edited counts and source.
- `identical_executable_models_replay_for_all_graph_and_tree_inputs` → [Sequence proof checks](../toolchain/learn/training/sequence_checks/claims-check.sh) — Both static models reproduce the execution digest and positive byte count under all-input replay.
- `exact_training_cannot_hide_an_unseen_exception_or_publish_an_unproved_model` → [Sequence proof checks](../toolchain/learn/training/sequence_checks/claims-check.sh) — `length-graph` adds an exception absent from the training set. Require a counterexample containing 77 and a distinct all-input refusal, both without publication.

## `crates/kamotsu/tests/learn/minimize.rs`

- `full_width_minimum_is_measured_without_editing_or_emitting_a_package` → [Package search](../toolchain/learn/minimize_command/check.sh) and [prefix checks](../toolchain/learn/big/prefix-check.sh) — Verify all four distances, the three-probe prefix, the review pin and the untouched package. An unrelated unproved assertion blocks the search in the `scalar` and `command` groups.
- `signed_thresholds_and_costs_use_the_declared_return_type` → [Package search](../toolchain/learn/minimize_command/check.sh) — Reach `i128::MIN` in two calls with the explicit threshold. Without one, stop at the type minimum with a null target. Refuse a threshold outside the type (part `scalar`).
- `supplied_rows_use_original_indices_and_validate_even_unqueried_inputs` → [Package search](../toolchain/learn/minimize_command/check.sh) — Compare indices and costs for machine integers, sequences and the meter record. Refuse repeated rows and values outside the type before the first call (parts `pools`, `scalar` and `readme`).
- `synthesis_flags_invalid_limits_and_wrong_objectives_fail_closed` → [Package search](../toolchain/learn/minimize_command/check.sh) — Compare every option error with status 2 and the whole help. An invalid unsigned threshold and an unsupported objective have status 1 and no result (parts `usage`, `scalar` and `pools`).
- `bounds_pin_context_and_allow_arbitrary_full_width_intervals` → [Package search](../toolchain/learn/minimize_command/check.sh) — Search a pinned context and the two largest `u128` values, and refuse short, crossed, wide and fractional bounds with status 1 (part `scalar`).
- `open_search_finds_distant_minima_with_exact_large_costs` → [Package search](../toolchain/learn/minimize_command/check.sh) — Find both distant minima within 32 calls and compare every exact observation (part `big`).
- `big_defaults_distinguish_zero_from_a_type_minimum` → [Package search](../toolchain/learn/minimize_command/check.sh) — Stop at the `BigUint` zero, search `BigInt` without a type minimum and reach −2 in three calls (part `big`).
- `big_bounds_pool_and_thresholds_preserve_low_bits_and_sign` → [Package search](../toolchain/learn/minimize_command/check.sh) — Compare bounds near 2^257, the signed threshold and the original pool index 2 (part `big`).
- `big_search_rejects_lossy_or_out_of_domain_values_before_querying` → [Package search](../toolchain/learn/minimize_command/check.sh) and [threshold checks](../toolchain/learn/big/prefix-check.sh) — Refuse seven invalid bounds and ten candidate files with status 1 before a measurement. Lossy limits return status 2 in `usage`.
- `a_saved_search_continues_the_uninterrupted_sequence` → [Package search](../toolchain/learn/minimize_command/check.sh) — Save after three calls, continue for nine and compare the saved bytes with an uninterrupted 12-call search. Reuse the best row without a new call and refuse to overwrite (part `saves`). A search stopped by a signal continues the same way (part `interrupted`). [Command checks](../toolchain/learn/command-check.sh) inspect 12 rows, compare every observation, check the best index and refuse a missing filename.
- `new_bounds_keep_only_the_saved_measurements_inside` → [Package search](../toolchain/learn/minimize_command/check.sh) — Narrow and widen the bounds and compare the excluded rows and all 14 recovered observations (part `rebound`).
- `altered_or_mismatched_saves_are_rejected` → [Package search](../toolchain/learn/minimize_command/check.sh) and [history checks](../toolchain/learn/big/prefix-check.sh) — Refuse 43 changes to identity, signature, domain, values and best rows across `altered`, `values` and `saves`. Check the failed write and missing history. [Trace validation](../toolchain/learn/big/saved_tests.mkt) and [inspection](../toolchain/learn/command-check.sh) cover obsolete schemas, malformed input and truncation.
- `saved_candidate_lists_need_the_same_candidates` → [Package search](../toolchain/learn/minimize_command/check.sh) — Resume five candidates to the end for machine integers, big integers and sequences. Refuse a resume without the list and with another one (part `lists`).
- `guides_propose_inputs_but_only_the_objective_is_reported` → [Package search](../toolchain/learn/minimize_command/check.sh) — Compare near, misleading and vague guides and a guided pool. Refuse the objective itself, an indirect call to it, other parameters and an absent guide (part `guides`).
- `an_endless_descent_is_reported_as_evidence` → [Package search](../toolchain/learn/minimize_command/check.sh) — Report the descent after 24 calls and its absence at the bounded minimum of −10,000 (part `big`).

## `crates/kamotsu/tests/learn/outputs.rs`

- `graph_output_shapes_preserve_order_padding_and_all_channels` → [Output package checks](../toolchain/learn/training/output_checks/check.sh) — `at`, `nodes` and `incoming` check two native candidates each, zero assumptions, unchanged specifications, exact coordinates, direct scatter and every unseen channel and padding byte.
- `malformed_output_rows_never_publish` → [Training command](../toolchain/learn/training/families-check.sh) — Reject a supplied root, a graph with 65 vertices and an out-of-range endpoint with `K0603`. Each leaves the output parent empty.
- `vector_folds_have_room_for_sixteen_payloads_in_addition_to_links` → [Training command](../toolchain/learn/training/families-check.sh) — Require all 16 payload features, hidden width two, 146 training nodes and zero subtree error. Replay 81 obligations.
- `folded_vectors_disambiguate_equal_subtrees_at_unseen_depth` → [Output package checks](../toolchain/learn/training/output_checks/check.sh) — `hidden` rejects width one with `K0603` and no package, checks three native candidates with 40 exact fits and runs the preview on a 16,384-edge alternating tree.

## `crates/kamotsu/tests/learn/owned_outputs.rs`

- `owned_graph_rows_have_no_padding_and_follow_vertex_indices` → [Output package checks](../toolchain/learn/training/output_checks/check.sh) — `owned-nodes` and `owned-incoming` check compact buffers and uncropped vertex order with repeated edges at lengths 1, 4, 64, 65 and 4,096.
- `learned_tree_streams_are_postorder_and_stack_safe` → [Output package checks](../toolchain/learn/training/output_checks/check.sh) — `root`, `each` and `both` check 146 training nodes, 80, 146 and 292 exact output coordinates, reserved output and postorder values on paths of lengths 1 and 8,193 with a sibling.
- `mismatched_teacher_length_never_publishes` → [Training command](../toolchain/learn/training/families-check.sh) — Reject a teacher returning no outputs for one vertex with the recorded `expected 1 node outputs` diagnostic and no publication.
- `fallible_graph_inference_returns_an_error_on_allocation_failure` → [Output package checks](../toolchain/learn/training/output_checks/check.sh) — `fallible` checks the successful bytes 4 and 7, then fails the first allocation and requires exactly one attempt, the error variant and all contracts.
- `tree_record_outputs_preserve_named_fields_at_width_four` → [Output package checks](../toolchain/learn/training/output_checks/check.sh) — `record` checks 40 exact fits at width four, the `have` and `want` field names and both values on an unseen tree.

## `crates/kamotsu/tests/learn/predicate.rs`

- `predicate_native_selection_checks_every_held_out_length_and_byte` → [Decoder package checks](../toolchain/learn/training/sequence_checks/check.sh) — Both native attempts pass on each package. Replay horizons 0, 2 and 17 for 1,620 graph inputs and 1,584 trees, including every output length and 5,597 emitted coordinates.
- `success_proof_replays_and_cannot_be_promoted_to_strict_equivalence` → [Decoder package checks](../toolchain/learn/training/sequence_checks/check.sh) — Replay both predicate models with one accepted native implementation each and two versus one reservations. Reject widened scope and strict training. [Failing the second allocation](../toolchain/learn/training/sequence_checks/allocation_test.mkt) separates the graph results.
- `a_changed_guard_outside_training_blocks_success_and_finite_proofs` → [Decoder package checks](../toolchain/learn/training/sequence_checks/check.sh) — At limit 511 the changed graph guard terminates too early. Reject it under both successful-allocation and finite proofs without publishing.
- `successful_reservations_still_have_to_cover_every_push` → [Decoder package checks](../toolchain/learn/training/sequence_checks/check.sh) — Reserve zero entries and require the `K0201` failure for `vec_push` with no published output.
- `a_nonmonotone_bit_test_survives_native_emission_and_replay` → [Decoder package checks](../toolchain/learn/training/sequence_checks/check.sh) — Change the teacher’s guard, confirm the learned test uses bit two of channel zero and replay the finite proof after both native trials.

## `crates/kamotsu/tests/learn/refine_contracts.rs`

- `different_helper_sequences_need_checked_equations_and_replay_their_digests` → [Contract recordings](../toolchain/learn/compare_command/recorded/contracts.txt) via [package replay](../toolchain/learn/compare_command/command_check.sh) — Require checked equations for `bump` and `skip`, replay both distinct digests and reject substitution of one for the other.
- `helper_state_must_be_specified_and_match_even_when_results_agree` → [Contract recordings](../toolchain/learn/compare_command/recorded/contracts.txt) via [package replay](../toolchain/learn/compare_command/command_check.sh) — Replay the checked `restore` writeback. Reject the changed state and an omitted guarantee even when return values agree.
- `opaque_loop_calls_share_results_and_writebacks_under_nested_guards` → [Contract recordings](../toolchain/learn/compare_command/recorded/contracts.txt) via [package replay](../toolchain/learn/compare_command/command_check.sh) — Match nested opaque calls and replay the inductive loop. Reject the changed token and the branch that reads stale state.
- `different_mutating_loop_calls_need_checked_writeback_equations` → [Contract recordings](../toolchain/learn/compare_command/recorded/contracts.txt) via [package replay](../toolchain/learn/compare_command/command_check.sh) — Require both writeback contracts, replay the loop proof with distinct digests and reject a lost increment.
- `checked_boolean_guard_matches_a_direct_loop_test` → [Contract recordings](../toolchain/learn/compare_command/recorded/contracts.txt) via [package replay](../toolchain/learn/compare_command/command_check.sh) — Match the checked `running` guard to a direct test and replay its digest. Reject the opaque helper and a shortened loop.

## `crates/kamotsu/tests/learn/refine_loops.rs`

- `induction_derives_the_guard_bound_and_checks_the_terminal_step` → [Loop refinements](../toolchain/learn/compare_command/refinements.txt) — `derived_bound` infers a single loop bound and checks both returns, including the terminal step and strict refusal.
- `strict_gain_requires_a_real_positive_trip_and_handles_zero_trips` → [Loop refinements](../toolchain/learn/compare_command/refinements.txt) — `positive_trip` restricts the witness to trip-count bits and rejects reversal and a wrong zero-trip start.
- `impossible_accumulator_values_cannot_supply_strict_witnesses` → [Loop refinements](../toolchain/learn/compare_command/refinements.txt) — `accumulator` proves behavior but rules out gains from unreachable accumulators.
- `repeated_savings_preserve_mutable_state_and_reject_step_regression` → [Loop refinements](../toolchain/learn/compare_command/refinements.txt) — `savings` proves fewer steps and writes, then rejects the reverse comparison and a changed final state.
- `a_matching_nonterminating_back_edge_cannot_give_a_vacuous_proof` → [Loop refinements](../toolchain/learn/compare_command/refinements.txt) — `stalled` refuses strict gain when neither counter advances.
- `conditional_steps_keep_each_terminal_outcome_separate` → [Loop refinements](../toolchain/learn/compare_command/refinements.txt) — `terminal_paths` checks all three outcomes, a witness above the low bit and the reverse refusal.
- `regression_in_a_nonterminal_branch_is_checked_on_every_step` → [Loop refinements](../toolchain/learn/compare_command/refinements.txt) — `step_regression` rejects a cost increase on a nonterminal round and proves the reverse.
- `progress_must_have_the_same_direction_across_all_branches` → [Loop refinements](../toolchain/learn/compare_command/refinements.txt) — `direction` refuses counters that advance in opposite directions on two branches.
- `nested_full_state_checks_three_levels_of_mutable_carry` → [Loop refinements](../toolchain/learn/compare_command/refinements.txt) — `three_levels` checks mutable parameter two across three loops and rejects changed carry under both claims.
- `nested_calls_compare_the_callee_arguments_and_mutable_prestate` → [Loop refinements](../toolchain/learn/compare_command/refinements.txt) — `nested_calls` rejects changes in callee, arguments, prestate, condition or call count.
- `strict_nested_gain_requires_both_loops_and_every_opaque_reply` → [Loop refinements](../toolchain/learn/compare_command/refinements.txt) — `both_loops` requires two positive trip counts and rejects gains for only one reply or a changed reset.
- `an_arbitrary_inner_predecessor_is_not_a_strict_witness` → [Loop refinements](../toolchain/learn/compare_command/refinements.txt) — `predecessor` proves behavior and rejects a strict witness from an arbitrary inner predecessor.
- `nested_costs_check_nonterminal_branches_and_real_savings` → [Loop refinements](../toolchain/learn/compare_command/refinements.txt) — `nested_costs` proves savings when both loops run and `nested_regression` detects a more expensive inner round.
- `outer_progress_cannot_hide_a_stalled_inner_loop` → [Loop refinements](../toolchain/learn/compare_command/refinements.txt) — `inner_stall` checks the advancing pair and refuses both claims when the inner counter stalls.
- `nested_refinement_charges_all_rounds_for_absolute_ceilings` → [Loop refinements](../toolchain/learn/compare_command/refinements.txt) — `ceilings` checks three fully executed loops, the reported maximum of 59 steps and the 118 ns limit, then rejects 58 steps and 117 ns.
- `dynamic_array_loans_check_each_index_and_write_back_to_the_same_element` → [Loop refinements](../toolchain/learn/compare_command/refinements.txt) — `array_loans` checks indexed writeback and rejects changed values, different destinations and out-of-bounds access.
- `mutating_guard_updates_are_visible_on_zero_trips_and_repeated_checks` → [Loop refinements](../toolchain/learn/compare_command/refinements.txt) — `guard_writes` checks at least three calls and rejects both uses of a stale guard value.
- `nested_early_exits_do_not_resume_the_wrong_continuation` → [Loop refinements](../toolchain/learn/compare_command/refinements.txt) — `early_exits` checks the two continuations, a changed early return and the reply that precludes strict gain.
- `opaque_enum_branches_preserve_return_payloads_and_reject_lane_changes` → [Loop refinements](../toolchain/learn/compare_command/refinements.txt) — `enum_payloads` checks three modes at depth two and rejects a payload from a different lane.
- `repeated_visits_get_independent_answers_even_across_continue` → [Loop refinements](../toolchain/learn/compare_command/refinements.txt) — `visits` and `visits_changed` require independent replies after a continue and reject reuse of the first reply.
- `counted_visits_charge_the_helper_once_per_inner_iteration` → [Loop refinements](../toolchain/learn/compare_command/refinements.txt) — `helper_charges` counts six calls, accepts the exact 42-byte limit and rejects 41.

## `crates/kamotsu/tests/learn/refine_policy.rs`

- `order_laws_cover_unreachable_outcomes_and_distinguish_ties` → [Runs 115–127](../toolchain/learn/compare_command/recorded/refine.txt#L4102) via [package replay](../toolchain/learn/compare_command/command_check.sh) and [JSON refusals](../toolchain/learn/training/refinement_checks/check.sh) — Replay all four law classes and reject an unreachable failure at 42, invalid ties, missing totality and a nontransitive chain.
- `composition_checks_each_edge_and_certifies_transitivity` → [Runs 128–132](../toolchain/learn/compare_command/recorded/refine.txt#L4733) via [package replay](../toolchain/learn/compare_command/command_check.sh) and [JSON refusals](../toolchain/learn/training/refinement_checks/check.sh) — Check the inferred preorder and both ordered edges through `step::middle`. Reject a swapped proof, nontransitive relation and regressing second edge.
- `a_state_predicate_relaxes_only_the_selected_mutable_argument` → [Runs 133–140](../toolchain/learn/compare_command/recorded/refine.txt#L4987) via [package replay](../toolchain/learn/compare_command/command_check.sh) and [JSON refusals](../toolchain/learn/training/refinement_checks/check.sh) — Relax only parameter zero, retain equal results and unchanged parameter one, and require strict improvement over a behavioral tie.
- `every_resource_metric_charges_statements_and_opaque_calls` → [Runs 141–154](../toolchain/learn/compare_command/recorded/refine.txt#L5435) via [package replay](../toolchain/learn/compare_command/command_check.sh) and [JSON refusals](../toolchain/learn/training/refinement_checks/check.sh) — Verify the exact statement and call charges at limits 19, 25, 37 and 47. Reject each lower limit, missing call prices and a slower candidate.
- `one_strict_link_suffices_but_a_chain_of_ties_stays_weak` → [Runs 155–161](../toolchain/learn/compare_command/recorded/refine.txt#L6366) via [package replay](../toolchain/learn/compare_command/command_check.sh) and [JSON refusals](../toolchain/learn/training/refinement_checks/check.sh) — Require a strict witness on the first or second link, reject an all-tie chain and replay a separate deadline recovery witness.

## `crates/kamotsu/tests/learn/refine_search.rs`

- `repairs_a_timeout_without_relaxing_the_claim_or_editing_the_source` → [Refinement publication](../toolchain/learn/training/state_checks/refine-check.sh) — Compare the repair with the direct strict claim, check the unchanged teacher, replay the policy pin and reject three substitutions.
- `checks_each_implementations_own_answers_and_binds_the_rows_separately` → [Refinement publication](../toolchain/learn/training/state_checks/refine-check.sh) — Measure four rows with distinct expected answers, check both raw timing series and resource counters, replay without timing evidence and reject 256.
- `measures_fresh_mutable_transitions_under_a_state_predicate` → [Refinement publication](../toolchain/learn/training/state_checks/refine-check.sh) — Measure three fresh rows under the state predicate, check the lowest score among accepted candidates and bind the selected refinement and sources to the publication.

## `crates/kamotsu/tests/learn/refinement.rs`

- `retrieval_requires_a_valid_result_and_preserves_successes` → [Runs 1–27](../toolchain/learn/compare_command/recorded/refine.txt#L1) via [package replay](../toolchain/learn/compare_command/command_check.sh) and [JSON refusals](../toolchain/learn/training/refinement_checks/check.sh) — Preserve successful reads, require a nonzero strict witness, and reject wrong pins, six altered proof fields, a changed helper and two invalid candidates.
- `strict_improvement_needs_a_real_input_even_with_opaque_calls` → [Runs 28–36](../toolchain/learn/compare_command/recorded/refine.txt#L764) via [package replay](../toolchain/learn/compare_command/command_check.sh) and [JSON refusals](../toolchain/learn/training/refinement_checks/check.sh) — Accept behavioral ties but refuse strict gains that depend on a hypothetical helper reply, and reject a predicate that calls the helper.
- `deadlines_and_pointwise_costs_make_different_claims` → [Runs 37–58](../toolchain/learn/compare_command/recorded/refine.txt#L1133) via [package replay](../toolchain/learn/compare_command/command_check.sh) and [JSON refusals](../toolchain/learn/training/refinement_checks/check.sh) — Compare four versus one Core step, reject pointwise regressions even with equal maxima, and replay the pinned metric and deadline.
- `pareto_requires_every_objective_and_a_strict_improvement` → [Runs 59–71](../toolchain/learn/compare_command/recorded/refine.txt#L1963) via [package replay](../toolchain/learn/compare_command/command_check.sh) and [JSON refusals](../toolchain/learn/training/refinement_checks/check.sh) — Prove the two-predicate and mixed objectives, then reject conflicting predicates, ties and a branch regression despite better results.
- `mutable_state_remains_part_of_every_refinement` → [Runs 72–78](../toolchain/learn/compare_command/recorded/refine.txt#L2565) via [package replay](../toolchain/learn/compare_command/command_check.sh) and [JSON refusals](../toolchain/learn/training/refinement_checks/check.sh) — Reject changes to borrowed state in behavioral and timed proofs. Confirm parameter zero and the write saving in only one direction.
- `incomplete_or_mixed_requests_publish_nothing` → [Runs 79–91](../toolchain/learn/compare_command/recorded/refine.txt#L2842) via [package replay](../toolchain/learn/compare_command/command_check.sh) and [JSON refusals](../toolchain/learn/training/refinement_checks/check.sh) — Reject all 13 malformed or conflicting requests with `K0603` and leave no output directory.
- `trusted_policy_survives_candidate_edits_and_rejects_fresh_weaker_proofs` → [Runs 92–103](../toolchain/learn/compare_command/recorded/refine.txt#L3122) via [package replay](../toolchain/learn/compare_command/command_check.sh) and [JSON refusals](../toolchain/learn/training/refinement_checks/check.sh) — Keep the policy pin across the candidate edit, report the counterexample at input 42 and reject the weaker proof against the approved pin.
- `deadlines_are_absolute_and_recovery_requires_a_witness` → [Runs 104–108](../toolchain/learn/compare_command/recorded/refine.txt#L3677) via [package replay](../toolchain/learn/compare_command/command_check.sh) and [JSON refusals](../toolchain/learn/training/refinement_checks/check.sh) — Enforce an absolute deadline even when both versions miss it. Require a recovery witness and reject a tie.
- `pareto_rejects_extensionally_equal_objectives` → [Runs 109–114](../toolchain/learn/compare_command/recorded/refine.txt#L3921) via [package replay](../toolchain/learn/compare_command/command_check.sh) and [JSON refusals](../toolchain/learn/training/refinement_checks/check.sh) — Run the examples for all three equivalent predicate spellings and reject each duplicated Pareto objective.

## `crates/kamotsu/tests/learn/semantic_state.rs`

- `synthesis_replaces_a_wrong_mutable_body_and_publishes_a_replayable_proof` → [Mutable synthesis](../toolchain/learn/training/state_checks/check.sh) — Refuse the wrong body, inspect the replacement and independently recompute native selection from the batch pairs. Remove the measurements, replay the full-state proof with zero assumptions and compare the direct proof report byte for byte.
- `synthesis_requires_all_input_semantics_and_valid_timing_rows` → [State recordings](../toolchain/learn/compare_command/recorded/state.txt) via [command replay](../toolchain/learn/compare_command/command_check.sh) — The `state` group rejects malformed main and tie inputs, duplicate or misplaced tie options, missing semantics, a weaker scope and a self-comparison.
- `replay_semantic_state_and_reject_changed_observations` → [State recordings](../toolchain/learn/compare_command/recorded/state.txt) via [command replay](../toolchain/learn/compare_command/command_check.sh) — The `state` group replays the exact claim. It rejects removed state or helper observations and four changes to the update, result or callee that still pass the examples.
- `native_latency_preserves_the_replayable_state_claim` → [Native state checks](../toolchain/learn/training/state_checks/check.sh) — Check six settings against the untimed proof, then replay with and without measurements. Recompute the selection from paired batches with and without tie inputs and reject three changed fields in both reports.
- `native_latency_rejects_weaker_claims_and_unobserved_changes` → [State recordings](../toolchain/learn/compare_command/recorded/state.txt) via [command replay](../toolchain/learn/compare_command/command_check.sh) — The `state` group rejects malformed rows, invalid options and value or state changes invisible to the timing panel. The recorded directory must remain unchanged.
- `synthesizes_joint_outputs_and_refuses_an_overfit_update` → [Native state checks](../toolchain/learn/training/state_checks/check.sh) — `joint` rejects the one-row constant transition before publication. Four rows produce a proved implementation of both writes and the return value without a teacher call. Replay with the measurements removed.
- `focused_search_requires_each_family_and_replays_the_winner` → [Focused search](../toolchain/learn/training/state_checks/check.sh) — Refuse a missing family without publication. Request `invert-exit` alone, require at least one attempt and no other family, then remove the timings and replay the winner.

## `crates/kamotsu/tests/learn/sequence.rs`

- `native_selection_measures_generated_rows_and_replays_complete_finite_proofs` → [Decoder package checks](../toolchain/learn/training/sequence_checks/check.sh) — Check two timed attempts per package and compare the complete replayed claims over 348 graph, 356 tree and 306 handoff inputs. Verify every transition weight in the three-channel decoder.
- `all_inputs_recomputes_scalar_equivalence_inside_loops_and_recursion` → [Decoder package checks](../toolchain/learn/training/sequence_checks/check.sh) — Run `sequence-graph-symbolic` and `sequence-tree-symbolic`. Check one accepted native candidate, distinct digests, two or more symbolic regions and a nonempty decision diagram, then replay and reject a zero region count.
- `unseen_threshold_error_blocks_publication_without_a_domain` → [Decoder package checks](../toolchain/learn/training/sequence_checks/check.sh) — The `sequence-graph-bad` case lowers the saturation threshold from 256 to 254. Require a Core difference and then a finite counterexample without publication.
- `fallible_decoder_uses_the_whole_graph_and_propagates_allocation_failure` → [Decoder package checks](../toolchain/learn/training/sequence_checks/check.sh) — In `sequence-graph-fallible`, verify two accepted implementations, own weight one and incoming weight zero. Replay the published proof and [fail the first allocation](../toolchain/learn/training/sequence_checks/allocation_test.mkt) on two isolated nodes. Check the error variant, a single attempt and clean contracts.

## `crates/kamotsu/tests/learn/shapes.rs`

- `latency_compares_verified_native_models_over_identical_rows` → [Shape checks](../toolchain/learn/training/shapes-check.sh) — The `tone` case compares at least two verified candidates on 256 identical rows. Check all 16 timing pairs, exclude rejected attempts, match the fastest candidate to the reported trial rank and run the winner’s native tests.
- `ordered_slice_fold_distinguishes_permutations_and_keeps_the_length_guard` → [Shape package checks](../toolchain/learn/training/shapes-check.sh) — `drops` checks 32 exact inputs and a single active feature. After comparing the unmodified contract, run two permutations and alternating vectors of lengths 4,096 and 4,098.
- `compose_sequences_graphs_and_a_deep_network_then_run_unseen_cases` → [Composition](../toolchain/learn/training/composition/check.sh) — Chain two exact 16-row fits with the 1,024-example deep model, compare fused and plain timing panels and check formatting. Run 18 native examples, remove the report and test six lengths, eight graphs and four new color triples.
- `linked_records_compare_guarded_and_direct_implementations` → [Shape package checks](../toolchain/learn/training/shapes-check.sh) — `history` checks 12 exact inputs, both timed implementations at equal rank, the unchanged contract and native examples including a deeper list.
- `binary_tree_features_distinguish_left_from_right` → [Shape command checks](../toolchain/learn/training/shapes-check.sh) — Check separate root, left and right values on 16 trees, compare direct fields and the guarded implementation with identical ranks, keep the specification and rerun native examples.
- `signed_vectors_use_only_endpoints_and_handle_empty_inputs` → [Shape package checks](../toolchain/learn/training/shapes-check.sh) — `window` compares two endpoint implementations at the same rank and checks 256 exact rows. The published code contains no loop and passes four unseen vectors including the empty vector and both signed extremes.
- `missing_native_tools_stop_publication_unless_static_selection_is_requested` → [Shape package checks](../toolchain/learn/training/shapes-check.sh) — `static` removes all tools from the search path, requires status 3 and `K0603` without publication, then verifies the static report has no timing.
- `two_hops_distinguish_graphs_with_identical_root_neighborhoods` → [Shape checks](../toolchain/learn/training/shapes-check.sh) — The `paths` case rejects one hop and checks two learned layers on 25 rows, the unchanged specification and native examples. Run ten new graphs including repeated edges, an isolated root and invalid indices.
- `four_hops_relay_a_reading_on_unseen_chains_and_cycles` → [Shape package checks](../toolchain/learn/training/shapes-check.sh) — `relay` refuses three hops before publication and fits all 12 inputs at four hops. Run the native examples and two unseen graphs including a cycle.
- `shared_tree_rule_handles_unseen_depth_and_both_branches` → [Fold package checks](../toolchain/learn/training/fold-check.sh) — Verify the decreasing recursive preview, unchanged contract, native timing and package tests. Interpret a path of depth 16,384 and two branching trees and check the three exact results.
- `explicit_fold_accepts_training_trees_beyond_the_fixed_path_limit` → [Fold package checks](../toolchain/learn/training/fold-check.sh) — Refuse affine fitting on the deep fixture with no publication. Fit the same 33 trees with the explicit fold and check all 126 training nodes.
- `incompatible_structured_modes_and_invalid_hops_are_rejected` → [Training command](../toolchain/learn/training/families-check.sh) — Reject the four incompatible architecture, hop and width requests on a sequence. Keep the starting package unchanged.

## `crates/kamotsu/tests/learn/stop.rs`

- `stopping_rules_match_unseen_inputs_and_native_selection_respects_the_proof` → [Decoder package checks](../toolchain/learn/training/sequence_checks/check.sh) — Verify two accepted native candidates per model. Replay 1,044 graph cases and 1,584 tree cases and all 19,361 and 10,517 output rows respectively. Reject shortening the horizon from 257 to two.
- `loop_proofs_replay_unrolling_and_peeling_and_reject_forged_counts` → [Decoder package checks](../toolchain/learn/training/sequence_checks/check.sh) — For `stop-graph-symbolic` and `stop-tree-symbolic`, check the stopping rule, both transitions, 603 and 179 output rows and one accepted native candidate each. Replay the teacher’s unroll or peel and reject an extra unroll.
- `a_fault_in_only_the_second_copy_blocks_both_proofs` → [Decoder package checks](../toolchain/learn/training/sequence_checks/check.sh) — Inject a wrong exit at step limit 511 only in the second copy. The `stop-graph-bad` case requires the Core refusal and a finite counterexample before publication.
- `a_rising_byte_can_stop_at_the_graph_context_without_a_steps_argument` → [Decoder package checks](../toolchain/learn/training/sequence_checks/check.sh) — Fit the 4,096-step context rule on six examples without a steps argument. Check both native candidates and replay the domain with values 0, 1, 9 and 255.
- `capped_prefixes_alone_cannot_identify_a_stop` → [Decoder package checks](../toolchain/learn/training/sequence_checks/check.sh) — The five capped runs never expose a natural stop. Require `K0603` identifying the missing early termination and no output directory.
- `a_cyclic_decoder_reserves_only_for_accepted_rows_and_propagates_failure` → [Decoder package checks](../toolchain/learn/training/sequence_checks/check.sh) — Check the threshold of three and replay 60 inputs. [Inject failure](../toolchain/learn/training/sequence_checks/allocation_test.mkt) at the first reservation. A terminal first row and a zero limit return successfully without allocating. An accepted row propagates the error after one request.

## `crates/kamotsu/tests/learn/stream.rs`

- `native_stream_selection_covers_every_graph_or_tree_at_each_requested_length` → [Decoder package checks](../toolchain/learn/training/sequence_checks/check.sh) — Compare two native candidates on each panel. Replay 270 graph inputs with 23,220 rows and 108 tree inputs with 9,288 two-channel rows. Reject both proofs after replacing the 257-step horizon with 256.
- `control_equivalence_replays_swapped_and_nested_stream_branches` → [Decoder package checks](../toolchain/learn/training/sequence_checks/check.sh) — For `stream-graph-symbolic` and `stream-tree-symbolic`, check 1,859 rows and the autoregressive weights. Replay the single accepted native implementation and the extra teacher branch in the tree. Reject an incremented branch count.
- `wrong_result_in_unseen_nested_arm_blocks_both_stream_proofs` → [Decoder package checks](../toolchain/learn/training/sequence_checks/check.sh) — The `stream-tree-bad` change returns 254 on a raw demand of 255. Require both the Core refusal and a finite counterexample on a single leaf, with no output directory.

## `crates/kamotsu/tests/learn/warm_start.rs`

- `learns_a_start_and_measures_complete_searches_on_separate_rows` → [Warm-start replay](../toolchain/learn/warm_command/command-check.sh) — `affine` compares the report with the event and sums the 13 selected rows separately from the 51 seed rows. Check the winning step count, loop and contract copies, then remove the report and run 20 inputs.
- `a_bad_guess_cannot_bypass_a_bound_even_when_all_training_rows_allow_it` → [Warm-start replay](../toolchain/learn/warm_command/command-check.sh) — `bounded` selects five of six probes, rejects the direct attempt, checks the generated input guard and runs the published tests.
- `no_speedup_or_unsupported_search_publishes_nothing` → [Warm-start refusals](../toolchain/learn/warm_command/command-check.sh) — `easy` and `general` compare status 1 and both message streams, preserve the input and leave the destination absent.
- `native_times_each_input_with_the_real_loop_and_checks_both_outputs` → [Warm-start replay](../toolchain/learn/warm_command/command-check.sh) — `native` checks four positive teacher and candidate times against both means within 0.0001 ns and requires a speedup above one.

## `crates/kamotsu/tests/learn/warm_wide.rs`

- `exact_machine_and_signed_searches_preserve_all_digits` → [Warm-start replay](../toolchain/learn/warm_command/command-check.sh) — `wide-trim64`, `wide-trim128` and `wide-signed` check every digit, probe membership, exact seed results and savings for each selected row.
- `native_warm_start_at_four_hundred_bits` → [Warm-start replay](../toolchain/learn/warm_command/command-check.sh) — `wide-unsigned` validates the 15-row pool at `2^400`, the ten probes, eight training and two selected rows, and positive candidate measurements.
- `uint_is_one_unsigned_coordinate_per_parameter` → [Warm-start replay](../toolchain/learn/warm_command/command-check.sh) — `wide-u256` preserves two coordinates through training and selection at the high unsigned limit and replays the emitted package.
- `generated_wide_rows_are_split_before_fitting` → [Warm-start replay](../toolchain/learn/warm_command/command-check.sh) — `wide-generated` verifies the generated signed panel, 25 exact training inputs, seven selected rows and reduced total steps.
- `learns_a_fractional_slope_above_machine_precision` → [Warm-start replay](../toolchain/learn/warm_command/command-check.sh) — `wide-half` requires the decimal divisor `2` and independently divides each held-out target before comparing the returned value.
- `rejects_out_of_range_arguments_and_excess_seed_error` → [Wide warm-start refusals](../toolchain/learn/warm_command/command-check.sh) — `wide-refused` checks the upper u64 and u128 boundaries, a negative BigUint and the seed error budget, with no publication.
- `legacy_u64_can_learn_a_residual_from_a_smaller_threshold` → [Warm-start replay](../toolchain/learn/warm_command/command-check.sh) — `wide-legacy` checks zero seed error as a decimal string, no emitted BigInt and the saturating unsigned residual on every selected row.
