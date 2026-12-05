import Lean
import audit.NativeProof.AssumptionLedger
import audit.NativeProof.CarrierDeclarations
import audit.NativeProof.Logic
import audit.NativeProof.Derivation
import audit.NativeProof.Radix
import audit.NativeProof.RadixDeclaration
import audit.NativeProof.RadixCodec
import audit.NativeProof.RadixBinding
import audit.NativeProof.Gates
import audit.NativeProof.WorklistFork
import audit.NativeProof.PrefixStack
import audit.NativeProof.GroundEncoding
import audit.NativeProof.GroundTerms
import audit.NativeProof.RawGroundTypes
import audit.NativeProof.GroundCases
import audit.NativeProof.ScalarConstruction
import audit.NativeProof.CoreExec
import audit.NativeProof.RuntimeComparison
import audit.NativeProof.TypeErasure
import audit.NativeProof.RuntimeHeight
import audit.NativeProof.CoreGroups
import audit.NativeProof.CoreMatch
import audit.NativeProof.RuntimeRaw
import audit.NativeProof.EvidenceWire
import audit.NativeProof.HostMatrix
import audit.NativeProof.MatrixDriver
import audit.NativeProof.Kernel
import audit.NativeProof.Prelude
import audit.NativeProof.DescentWalk
import audit.NativeProof.CountdownProjection
import audit.NativeProof.CountdownEmitted
import audit.NativeProof.CountdownMeasure
import audit.NativeProof.QuantifiedContext
import audit.NativeProof.GuardedSum
import audit.NativeProof.Measure
import audit.NativeProof.RuntimeMeasure
import audit.NativeProof.GoalInventory
import audit.NativeProof.BinderTranslation
import audit.NativeProof.RecordCall
import audit.NativeProof.BranchGoal
import audit.NativeProof.LoopGoal
import audit.NativeProof.PointwiseStore
import audit.NativeProof.PointwiseIds
import audit.NativeProof.PointwiseCopy
import audit.NativeProof.IntervalRead
import audit.NativeProof.IntervalVerdict
import audit.NativeProof.FrameFootprint
import audit.NativeProof.Polynomial

open Lean in
def checkNativeProofAxioms (n : Name) : Elab.Command.CommandElabM Unit := do
  for a in ← collectAxioms n do
    unless #[`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "Unexpected assumption {a} in {n}"

run_cmd
  checkNativeProofAxioms `NativeProof.AssumptionLedger.ghost_exact
  checkNativeProofAxioms `NativeProof.AssumptionLedger.exec_exact
  checkNativeProofAxioms `NativeProof.AssumptionLedger.records_checked
  checkNativeProofAxioms `NativeProof.AssumptionLedger.compiler_admission
  checkNativeProofAxioms `NativeProof.CountdownProjection.projection_exact
  checkNativeProofAxioms `NativeProof.CountdownProjection.whole_input
  checkNativeProofAxioms `NativeProof.CountdownProjection.original_rank
  checkNativeProofAxioms `NativeProof.RuntimeMeasure.interpreted
  checkNativeProofAxioms `NativeProof.CountdownEmitted.complete_declaration
  checkNativeProofAxioms `NativeProof.CountdownMeasure.source_rank
  checkNativeProofAxioms `NativeProof.CountdownMeasure.distinct_interval
  checkNativeProofAxioms `NativeProof.CountdownMeasure.selects_value
  checkNativeProofAxioms `NativeProof.CountdownMeasure.carriers
  checkNativeProofAxioms `NativeProof.CountdownMeasure.emitted
  checkNativeProofAxioms `NativeProof.CountdownEmitted.emitted_rank
  checkNativeProofAxioms `NativeProof.CarrierDefaults.instance_term
  checkNativeProofAxioms `NativeProof.CarrierDefaults.ground_default
  checkNativeProofAxioms `NativeProof.CarrierDefaults.field_default
  checkNativeProofAxioms `NativeProof.CarrierDefaults.enum_tag
  checkNativeProofAxioms `NativeProof.CarrierDefaults.source_read
  checkNativeProofAxioms `NativeProof.CarrierDefaults.source_repeated
  checkNativeProofAxioms `NativeProof.CarrierDeclarations.qualified_default
  checkNativeProofAxioms `NativeProof.CarrierDeclarations.qualified_payload

run_cmd
  for n in [`NativeProof.EvidenceWire.serialized, `NativeProof.EvidenceWire.core_branches,
      `NativeProof.EvidenceReplay.accepted, `NativeProof.EvidenceReplay.component_plan, `NativeProof.EvidenceReplay.refutes_all,
      `NativeProof.HostMatrix.signed, `NativeProof.HostMatrix.dispatch, `NativeProof.HostMatrix.encoded_coefficient,
      `NativeProof.HostMatrix.as_input, `NativeProof.HostMatrix.widen_word, `NativeProof.HostMatrix.column_cast,
      `NativeProof.HostMatrix.ragged_or_empty, `NativeProof.MatrixDriver.sound, `NativeProof.MatrixDriver.signed, `NativeProof.MatrixDriver.formula, `NativeProof.CoreExec.extend_observe,
      `NativeProof.Derivation.tree_sound, `NativeProof.Derivation.weighted_integer_cut,
      `NativeProof.Derivation.division_rows, `NativeProof.Derivation.disequality_rows,
      `NativeProof.Derivation.interval_remainder, `NativeProof.Derivation.shifted_quotient,
      `NativeProof.Derivation.transfer_multiple, `NativeProof.Derivation.eliminate_pivot, `NativeProof.Derivation.opposite_rows,
      `NativeProof.Derivation.marked_digit, `NativeProof.Derivation.excluding_option_arm,
      `NativeProof.Derivation.bounded_cases, `NativeProof.Derivation.invert_default,
      `NativeProof.RadixBinders.positional, `NativeProof.RadixBinders.binding,
      `NativeProof.RadixRange.normalized, `NativeProof.RadixRange.walk_trace,
      `NativeProof.RadixRange.comparison_chain, `NativeProof.RadixRange.rejects_hidden_proof,
      `NativeProof.RadixRange.rejects_parameter_shadow,
      `NativeProof.RadixSyntax.accepts_raw, `NativeProof.RadixSyntax.raw_decl,
      `NativeProof.RadixSyntax.raw_unique, `NativeProof.RadixSyntax.wrapper_unique,
      `NativeProof.RadixSyntax.power_decl, `NativeProof.RadixSyntax.width_decl,
      `NativeProof.RadixSyntax.short_decl, `NativeProof.RadixSyntax.marked_decl,
      `NativeProof.RadixSyntax.decoded_word, `NativeProof.RadixSyntax.encode_word,
      `NativeProof.RadixSyntax.projected, `NativeProof.RadixSyntax.reconstructed,
      `NativeProof.Radix.observed, `NativeProof.Radix.complete, `NativeProof.Radix.marked_at,
      `NativeProof.Radix.marked_congr, `NativeProof.Radix.add_aligned, `NativeProof.Radix.word_congr,
      `NativeProof.Derivation.radix_unique, `NativeProof.Derivation.prefix_unique,
      `NativeProof.MatrixClassify.classify, `NativeProof.MatrixClassify.eligible_iff,
      `NativeProof.MatrixAccumulate.short_negative, `NativeProof.MatrixAccumulate.short_positive,
      `NativeProof.MatrixAccumulate.wide_negative, `NativeProof.MatrixAccumulate.wide_positive,
      `NativeProof.MatrixWire.from_columns, `NativeProof.MatrixRead.read_weight, `NativeProof.MatrixRead.read_fields,
      `NativeProof.MatrixColumn.short_column, `NativeProof.MatrixColumn.wide_accepts,
      `NativeProof.ProductLoop.all_words, `NativeProof.ProductLoop.arithmetic,
      `NativeProof.Addition.all_digits, `NativeProof.Addition.observed_value,
      `NativeProof.Comparison.all_digits, `NativeProof.Comparison.word_order,
      `NativeProof.RuntimeBits.division, `NativeProof.RuntimeBits.shifting, `NativeProof.RuntimeBits.masking,
      `NativeProof.RuntimeBits.shift_direction, `NativeProof.RuntimeRvalue.divide_from_source,
      `NativeProof.RuntimeRvalue.shift_from_source, `NativeProof.RuntimeRvalue.mask_from_source,
      `NativeProof.RuntimeRvalue.binary_erases, `NativeProof.RuntimeRvalue.eval_erases,
      `NativeProof.CoreJson.controls, `NativeProof.CoreChunks.controls, `NativeProof.CoreGroups.result,
      `NativeProof.CoreJsonMatch.sound, `NativeProof.CoreMatch.refused, `NativeProof.RuntimeOperators.typed, `NativeProof.RuntimeRaw.success,
      `NativeProof.RuntimeRaw.erases, `NativeProof.RuntimeHeight.sufficient_height, `NativeProof.RuntimeVerdict.sound, `NativeProof.RuntimeEval.rhs_sound, `NativeProof.RuntimeMachine.invoke_sound,
      `NativeProof.RuntimeMachine.tick_complement, `NativeProof.RuntimeMachine.depth_complement,
      `NativeProof.RuntimeMachine.tick_mutant, `NativeProof.RuntimeMachine.counter_bounds,
      `NativeProof.RuntimeControl.loop_continues, `NativeProof.RuntimeTrace.block_sound, `NativeProof.RuntimeTrace.acceptance,
      `NativeProof.RuntimeFrame.inputs_erased, `NativeProof.RuntimeFrame.setup_erases, `NativeProof.RuntimeFrame.finalParam_read,
      `NativeProof.RuntimeFrame.copyOut_erases, `NativeProof.RuntimeFrame.call_step,
      `NativeProof.RuntimeFrame.slot_relation, `NativeProof.RuntimeFrame.put_erases, `NativeProof.RuntimeFrame.put_typed,
      `NativeProof.RuntimeFrame.read_erases, `NativeProof.RuntimeFrame.write_erases, `NativeProof.RuntimeFrame.update_fits,
      `NativeProof.RuntimeFrame.let_step, `NativeProof.RuntimeFrame.assign_step, `NativeProof.RuntimeFrame.assign_typed,
      `NativeProof.RuntimeFrame.bounds_from_frame, `NativeProof.RuntimeFrame.bounds_typed, `NativeProof.RuntimeFrame.bounds_off_by_one,
      `NativeProof.TypeErasure.equality_tag, `NativeProof.TypeErasure.erased_equal_iff,
      `NativeProof.TypeErasure.comparison_commutes, `NativeProof.TypeErasure.operand_fits, `NativeProof.TypeErasure.operand_commutes,
      `NativeProof.RuntimeWord.value_equality, `NativeProof.RuntimeWord.ordered_comparison, `NativeProof.RuntimeWord.mutated_equality,
      `NativeProof.RuntimeWord.agrees, `NativeProof.RuntimeWord.host_bounds, `NativeProof.RuntimeWord.changed_operator,
      `NativeProof.CoreExec.digit_step_exact, `NativeProof.CoreExec.checked_product,
      `NativeProof.Polynomial.mulTerm_value, `NativeProof.Polynomial.multiply_value,
      `NativeProof.Polynomial.merge_coefficients, `NativeProof.Polynomial.square_consequence,
      `NativeProof.Polynomial.product_consequence, `NativeProof.Polynomial.interval_stride,
      `NativeProof.Polynomial.lift_contradiction, `NativeProof.Gates.propagation_preserves,
      `NativeProof.Worklist.alias_exact, `NativeProof.Worklist.step_sound, `NativeProof.Worklist.run_sound,
      `NativeProof.GroundWord.word, `NativeProof.GroundWord.range, `NativeProof.GroundValues.arithmetic,
      `NativeProof.GroundValues.exponent, `NativeProof.GroundValues.read_correct, `NativeProof.GroundValues.update_correct,
      `NativeProof.GroundValues.slice_correct, `NativeProof.GroundValues.repeated_read, `NativeProof.GroundValues.repeated_slice,
      `NativeProof.GroundValues.representation_injective, `NativeProof.GroundValues.enumeration, `NativeProof.GroundValues.element_domain,
      `NativeProof.GroundValues.option_range, `NativeProof.GroundValues.option_witness, `NativeProof.GroundTerms.closed,
      `NativeProof.RawGround.constructor_transfer, `NativeProof.RawGround.reify_host, `NativeProof.RawGround.reify_source,
      `NativeProof.RawGround.compiled_projection, `NativeProof.RawGround.raw_acceptance, `NativeProof.RawGround.lexical_walk,
      `NativeProof.RawGround.inferred_scopes, `NativeProof.RawGround.sorted_raw, `NativeProof.RawGround.closed_proposition,
      `NativeProof.RawGround.source_sort, `NativeProof.RawGround.sorted_result,
      `NativeProof.RawGround.integer_source, `NativeProof.RawGround.proposition_source, `NativeProof.RawGround.prelude_toBool,
      `NativeProof.GroundEncoding.recognized_radix, `NativeProof.GroundEncoding.raw_radix,
      `NativeProof.GroundEncoding.forward_sound, `NativeProof.GroundEncoding.reverse_sound,
      `NativeProof.GroundEncoding.candidate_value, `NativeProof.GroundEncoding.candidate_prefix, `NativeProof.GroundEncoding.unchecked_candidate,
      `NativeProof.ScalarDag.binary_sound, `NativeProof.ScalarDag.checked_scale, `NativeProof.ScalarDag.checked_combine,
      `NativeProof.ScalarDag.expression, `NativeProof.ScalarDag.binders, `NativeProof.ScalarDag.weighted_implication,
      `NativeProof.ScalarDag.allocation, `NativeProof.ScalarDag.sparse_environment, `NativeProof.ScalarDag.allocated_expression, `NativeProof.ScalarDag.aliased_column_loses_value,
      `NativeProof.ScalarDag.four_false_controls, `NativeProof.ScalarNodes.simplified_sound,
      `NativeProof.ScalarNodes.append_sound, `NativeProof.ScalarNodes.complement_mutant,
      `NativeProof.ScalarConstruction.constant_atom, `NativeProof.ScalarConstruction.reduced_atom,
      `NativeProof.ScalarConstruction.constructed, `NativeProof.ScalarConstruction.source_root,
      `NativeProof.ScalarConstruction.plan_agrees, `NativeProof.ScalarConstruction.optimized_implication,
      `NativeProof.Prefix.recorded_exact, `NativeProof.Prefix.materialize_exact,
      `NativeProof.Prefix.model_survives, `NativeProof.Prefix.from_roots,
      `NativeProof.Prefix.tick_survives, `NativeProof.Prefix.stack_drained,
      `NativeProof.Prefix.empty_impossible, `NativeProof.Prefix.serialize_value,
      `NativeProof.Prefix.permuted_value, `NativeProof.Prefix.omitted_zeros,
      `NativeProof.Prefix.sentinel_refuses, `NativeProof.Prefix.reversed_difference,
      `NativeProof.Prefix.complement_constant_representable, `NativeProof.Prefix.euclidean_update,
      `NativeProof.Prefix.scan_gcd, `NativeProof.Prefix.gcd_normalization, `NativeProof.Prefix.extreme_divisor,
      `NativeProof.Prefix.opposite_rejects, `NativeProof.Prefix.completed_exact, `NativeProof.Prefix.selected_exact,
      `NativeProof.Prefix.cycle_rejects, `NativeProof.Prefix.empty_cut_satisfied, `NativeProof.Prefix.premature_cycle_keeps_model,
      `NativeProof.Prefix.runtime_gcd_rounds_down, `NativeProof.Prefix.truncated_gcd_changes_atom,
      `NativeProof.Prefix.runtime_projection, `NativeProof.Prefix.runtime_sentinel,
      `NativeProof.Prefix.wrong_complement, `NativeProof.Prefix.wrong_mark, `NativeProof.Prefix.dropped_runtime_case,
      `NativeProof.Worklist.leaves_cover, `NativeProof.Worklist.duplicated_fork_loses_model,
      `NativeProof.Worklist.flipped_negation_loses_model, `NativeProof.Worklist.flipped_equivalence_loses_model,
      `NativeProof.Limbs.limb_implication_sound, `NativeProof.Limbs.limbCheck_sound,
      `NativeProof.Limbs.mask_word, `NativeProof.Limbs.shift_word, `NativeProof.Limbs.digit_product,
      `NativeProof.reduce_row, `NativeProof.opposite_prefix, `NativeProof.implication_sound, `NativeProof.check_sound, `NativeProof.transport_exact,
      `NativeProof.Limbs.carry_value, `NativeProof.Limbs.add_at_value, `NativeProof.Limbs.carry_limits,
      `NativeProof.Limbs.short_bound, `NativeProof.Limbs.wide_bound, `NativeProof.Limbs.product_value,
      `NativeProof.FrameFootprint.Finite.sound, `NativeProof.FrameFootprint.local_agreement, `NativeProof.FrameFootprint.same_interval,
      `NativeProof.FrameFootprint.Rewrite.sound, `NativeProof.FrameFootprint.Rewrite.application,
      `NativeProof.FrameFootprint.Rewrite.integer_complement, `NativeProof.FrameFootprint.wrong_guard_refused,
      `NativeProof.FrameFootprint.changed_last_is_observable,
      `NativeProof.FrameFootprint.unguarded_previous_refused,
      `NativeProof.Descent.normalize_sound, `NativeProof.Descent.assume_sound,
      `NativeProof.BinderScope.rendered_meaning, `NativeProof.BinderScope.printed_reference, `NativeProof.BinderScope.open_preserves,
      `NativeProof.GuardedSum.unique_value, `NativeProof.GuardedSum.canonical_equation,
      `NativeProof.GuardedSum.normalized_update, `NativeProof.Measure.calls_wellFounded, `NativeProof.GoalInventory.enumerated, `NativeProof.BinderScope.close_preserves, `NativeProof.BinderScope.chosen_fresh,
      `NativeProof.QuantifiedContext.opened_sound, `NativeProof.QuantifiedContext.instance_from_universal,
      `NativeProof.PointwiseIds.realize, `NativeProof.PointwiseIds.step_sound, `NativeProof.PointwiseIds.read_sound,
      `NativeProof.PointwiseIds.keep_values, `NativeProof.PointwiseIds.learn_eq,
      `NativeProof.PointwiseIds.aliases_sound, `NativeProof.PointwiseIds.reached_prefix,
      `NativeProof.PointwiseCopy.copy_sound, `NativeProof.PointwiseCopy.guard_copy, `NativeProof.PointwiseCopy.erase_witness,
      `NativeProof.PointwiseCopy.positional, `NativeProof.PointwiseCopy.applied, `NativeProof.PointwiseCopy.application,
      `NativeProof.PointwiseIds.store, `NativeProof.PointwiseIds.expanded, `NativeProof.PointwiseIds.prefix_expression,
      `NativeProof.PointwiseStore.extends_prefix, `NativeProof.LoopGoal.terminates, `NativeProof.BranchGoal.after_assert, `NativeProof.BranchGoal.taken,
      `NativeProof.BranchGoal.path_facts, `NativeProof.BranchGoal.path_local,
      `NativeProof.RecordCall.congruence, `NativeProof.IntervalRead.literal_read, `NativeProof.IntervalArithmetic.verdict, `NativeProof.IntervalArithmetic.observation_sound, `NativeProof.IntervalArithmetic.bounded_read,
      `NativeProof.IntervalArithmetic.scalar_order, `NativeProof.IntervalArithmetic.infer_contains,
      `NativeProof.IntervalArithmetic.product_contains, `NativeProof.IntervalArithmetic.order_sound,
      `NativeProof.IntervalArithmetic.mod_bounds, `NativeProof.IntervalArithmetic.div_bounds,
      `NativeProof.ContextSubstitution.sequent_transfer, `NativeProof.ContextSubstitution.rewrite_sound,
      `NativeProof.ContextSubstitution.literal_equality, `NativeProof.ContextSubstitution.literal_get,
      `NativeProof.Descent.walk_decreases, `NativeProof.Descent.calls_wellFounded,
      `NativeProof.Descent.Symbols.intern_sound, `NativeProof.Descent.Symbols.distinct_unknowns,
      `NativeProof.Descent.call_decreases, `NativeProof.Descent.bound_sound,
      `NativeProof.Descent.scan_sound, `NativeProof.Descent.ordered_sound, `NativeProof.Descent.strict_move,
      `NativeProof.Descent.moved_positive, `NativeProof.Descent.edge_decreases,
      `NativeProof.Source.fold_equal_slices, `NativeProof.Source.prefix_length, `NativeProof.Source.prefix_update,
      `NativeProof.Source.prefix_read, `NativeProof.Source.update_eq,
      `NativeProof.Source.interval_descent, `NativeProof.Source.positive_quotient_descent,
      `NativeProof.Source.prefix_descent] do
    checkNativeProofAxioms n

run_cmd
  for i in [:77] do
    checkNativeProofAxioms (Lean.Name.str `NativeProof.GroundCases ("observed" ++ toString i))
