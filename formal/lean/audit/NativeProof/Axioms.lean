import Lean
import audit.NativeProof.GuardedSplice
import audit.NativeProof.WideProducts
import audit.NativeProof.ContiguousSplice
import audit.NativeProof.VectorSlice
import audit.NativeProof.VectorSliceBounds
import audit.NativeProof.FieldSlice
import audit.NativeProof.FieldSliceBounds
import audit.NativeProof.FieldSliceReceipt
import audit.NativeProof.SpliceSelection
import audit.NativeProof.SpliceSource
import audit.NativeProof.EchoTrace
import audit.NativeProof.EchoHost
import audit.NativeProof.EchoDelivery
import audit.NativeProof.EchoRound
import audit.NativeProof.EvidencePreparation
import audit.NativeProof.ConstructorEquality
import audit.NativeProof.RecordCases
import audit.NativeProof.RecordSequences
import audit.NativeProof.GuardedData
import audit.NativeProof.RecursiveField
import audit.NativeProof.FiniteCollections
import audit.NativeProof.StructuralWf
import audit.NativeProof.MapCancel
import audit.NativeProof.MapUpdates
import audit.NativeProof.AxiomCheck
import audit.NativeProof.AssumptionLedger
import audit.NativeProof.SourceAssumptions
import audit.NativeProof.LoopCut
import audit.NativeProof.GoalConnectives
import audit.NativeProof.WellFormedDomain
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
import audit.NativeProof.TranslateTerminal
import audit.NativeProof.TranslateGraph
import audit.NativeProof.GroundEncoding
import audit.NativeProof.GroundTerms
import audit.NativeProof.RawGroundTypes
import audit.NativeProof.GroundCases
import audit.NativeProof.SparseValues
import audit.NativeProof.ScalarConstruction
import audit.NativeProof.CoreExec
import audit.NativeProof.RuntimeComparison
import audit.NativeProof.TypeErasure
import audit.NativeProof.RuntimeHeight
import audit.NativeProof.CoreGroups
import audit.NativeProof.CoreMatch
import audit.NativeProof.RuntimeRaw
import audit.NativeProof.EvidenceWire
import audit.NativeProof.ReceiptIdentity
import audit.NativeProof.ServicePrelude
import audit.NativeProof.BoundsReceipt
import audit.NativeProof.RawBoundsCases
import audit.NativeProof.RawBoundFacts
import audit.NativeProof.CountdownDomain
import audit.NativeProof.RecursiveDomains
import audit.NativeProof.EvidenceRead
import audit.NativeProof.ContextualClosed
import audit.NativeProof.StatementPrinter
import audit.NativeProof.StatementFrame
import audit.NativeProof.ScopedWordCore
import audit.NativeProof.CoreTypeDomain
import audit.NativeProof.EvidenceObjectOrder
import audit.NativeProof.CanonicalStrings
import audit.NativeProof.CanonicalCertificate
import audit.NativeProof.SerdeCertificate
import audit.NativeProof.StatementCarriers
import audit.NativeProof.StatementBindings
import audit.NativeProof.EvidenceRoundtrip
import audit.NativeProof.EvidenceEncoded
import audit.NativeProof.LoopExecution
import audit.NativeProof.EvidenceLimits
import audit.NativeProof.EvidenceCollections
import audit.NativeProof.EvidenceNumericToken
import audit.NativeProof.EvidenceStep
import audit.NativeProof.EvidenceFields
import audit.NativeProof.EvidenceString
import audit.NativeProof.EvidenceNumber
import audit.NativeProof.EvidenceDigest
import audit.NativeProof.LengthMinimumReceipt
import audit.NativeProof.LengthBoundCases
import audit.NativeProof.LengthBoundReceipt
import audit.NativeProof.DirectClosureReceipt
import audit.NativeProof.ContextualReceipt
import audit.NativeProof.HostMatrix
import audit.NativeProof.MatrixDriver
import audit.NativeProof.Kernel
import audit.NativeProof.Prelude
import audit.NativeProof.DescentWalk
import audit.NativeProof.CountdownProjection
import audit.NativeProof.CountdownEmitted
import audit.NativeProof.CountdownMeasure
import audit.NativeProof.InitialCase
import audit.NativeProof.SchedulerCases
import audit.NativeProof.SchedulerGoal
import audit.NativeProof.SchedulerStorage
import audit.NativeProof.StructuralIntern
import audit.NativeProof.BooleanTraversal
import audit.NativeProof.StructuralControls
import audit.NativeProof.AffineAtom
import audit.NativeProof.AffineStorage
import audit.NativeProof.BinderRead
import audit.NativeProof.DirectSequence
import audit.NativeProof.DirectEquality
import audit.NativeProof.DirectFormula
import audit.NativeProof.DirectAffineGoal
import audit.NativeProof.DirectAffineCases
import audit.NativeProof.DirectFormulaRaw
import audit.NativeProof.BinderTrace
import audit.NativeProof.RawAffineGoal
import audit.NativeProof.TracedSequenceEquality
import audit.NativeProof.ScopedPremises
import audit.NativeProof.ScopedVisits
import audit.NativeProof.MixedProductSource
import audit.NativeProof.ScopedEqualityCases
import audit.NativeProof.MutableScopedEquality
import audit.NativeProof.ScopedRender
import audit.NativeProof.MixedPartial
import audit.NativeProof.MixedSourceGoal
import audit.NativeProof.MixedSourceCases
import audit.NativeProof.MixedGoalCases
import audit.NativeProof.MixedParserCases
import audit.NativeProof.SparseGoalCases
import audit.NativeProof.MixedReceiptCases
import audit.NativeProof.MixedVisitLimits
import audit.NativeProof.CountdownGuardObserved
import audit.NativeProof.CountdownOccurrenceObserved
import audit.NativeProof.PreparedRenamingCases
import audit.NativeProof.PrunedReceiptCases
import audit.NativeProof.PreparedRenamingObserved
import audit.NativeProof.CountdownArguments
import audit.NativeProof.StorageColumns
import audit.NativeProof.SequenceRoots
import audit.NativeProof.QuantifiedContext
import audit.NativeProof.GuardedSum
import audit.NativeProof.Measure
import audit.NativeProof.RuntimeMeasure
import audit.NativeProof.GoalInventory
import audit.NativeProof.BinderTranslation
import audit.NativeProof.RecordCall
import audit.NativeProof.BranchGoal
import audit.NativeProof.BranchExecution
import audit.NativeProof.LoopGoal
import audit.NativeProof.PointwiseStore
import audit.NativeProof.PointwiseIds
import audit.NativeProof.PointwiseCopy
import audit.NativeProof.IntervalRead
import audit.NativeProof.IntervalVerdict
import audit.NativeProof.FrameFootprint
import audit.NativeProof.Polynomial
import audit.NativeProof.CertificateReader

run_cmd
  checkNativeProofAxioms `NativeProof.AssumptionLedger.ghost_exact
  checkNativeProofAxioms `NativeProof.AssumptionLedger.exec_exact
  checkNativeProofAxioms `NativeProof.AssumptionLedger.drains_exact
  checkNativeProofAxioms `NativeProof.AssumptionLedger.walk_body
  checkNativeProofAxioms `NativeProof.AssumptionLedger.walk_proof
  checkNativeProofAxioms `NativeProof.AssumptionLedger.records_checked
  checkNativeProofAxioms `NativeProof.AssumptionLedger.compiler_admission
  checkNativeProofAxioms `NativeProof.SourceAssumptions.admitted_source
  checkNativeProofAxioms `NativeProof.LoopCut.block_frame
  checkNativeProofAxioms `NativeProof.LoopCut.reach_frame
  checkNativeProofAxioms `NativeProof.LoopCut.cut_simulates
  checkNativeProofAxioms `NativeProof.LoopCut.cut_reaches
  checkNativeProofAxioms `NativeProof.GoalConnectives.conjunction
  checkNativeProofAxioms `NativeProof.GoalConnectives.disjunction
  checkNativeProofAxioms `NativeProof.GoalConnectives.erased_conjunction
  checkNativeProofAxioms `NativeProof.GoalConnectives.implication
  checkNativeProofAxioms `NativeProof.GoalConnectives.guarded
  checkNativeProofAxioms `NativeProof.WellFormedDomain.machine
  checkNativeProofAxioms `NativeProof.WellFormedDomain.domain
  checkNativeProofAxioms `NativeProof.WellFormedDomain.big_integers
  checkNativeProofAxioms `NativeProof.WellFormedDomain.big_slices
  checkNativeProofAxioms `NativeProof.CountdownProjection.projection_exact
  checkNativeProofAxioms `NativeProof.CountdownProjection.whole_input
  checkNativeProofAxioms `NativeProof.CountdownProjection.original_rank
  checkNativeProofAxioms `NativeProof.RuntimeMeasure.interpreted
  checkNativeProofAxioms `NativeProof.CountdownEmitted.complete_declaration
  checkNativeProofAxioms `NativeProof.AffineAtom.scan_exact
  checkNativeProofAxioms `NativeProof.AffineAtom.reduce_exact
  checkNativeProofAxioms `NativeProof.AffineAtom.request_meaning
  checkNativeProofAxioms `NativeProof.AffineAtom.nonnegative_build
  checkNativeProofAxioms `NativeProof.AffineAtom.reduce_built
  checkNativeProofAxioms `NativeProof.AffineAtom.insert_rows
  checkNativeProofAxioms `NativeProof.BinderRead.basis_normalization
  checkNativeProofAxioms `NativeProof.BinderRead.inserted_basis
  checkNativeProofAxioms `NativeProof.BinderRead.local_read
  checkNativeProofAxioms `NativeProof.BinderRead.cached_read
  checkNativeProofAxioms `NativeProof.BinderRead.fresh_read
  checkNativeProofAxioms `NativeProof.BinderRead.missing_refused
  checkNativeProofAxioms `NativeProof.BinderRead.unsupported_refused
  checkNativeProofAxioms `NativeProof.BinderRead.full_refused
  checkNativeProofAxioms `NativeProof.BinderRead.cache_added
  checkNativeProofAxioms `NativeProof.BinderRead.lists
  checkNativeProofAxioms `NativeProof.BinderRead.source_value
  checkNativeProofAxioms `NativeProof.BinderRead.read_sound
  checkNativeProofAxioms `NativeProof.DirectSequence.sequence
  checkNativeProofAxioms `NativeProof.DirectSequence.read_length
  checkNativeProofAxioms `NativeProof.DirectSequence.whole_equality
  checkNativeProofAxioms `NativeProof.DirectSequence.only_whole
  checkNativeProofAxioms `NativeProof.DirectSequence.carriers
  checkNativeProofAxioms `NativeProof.DirectSequence.concat_carrier
  checkNativeProofAxioms `NativeProof.DirectEquality.pair_build
  checkNativeProofAxioms `NativeProof.DirectEquality.rows_meaning
  checkNativeProofAxioms `NativeProof.DirectEquality.sequence_equality
  checkNativeProofAxioms `NativeProof.DirectEquality.from_empty
  checkNativeProofAxioms `NativeProof.DirectFormula.dispatch_exact
  checkNativeProofAxioms `NativeProof.DirectFormula.source_expression
  checkNativeProofAxioms `NativeProof.DirectFormula.semantic_root
  checkNativeProofAxioms `NativeProof.DirectFormula.cached_root
  checkNativeProofAxioms `NativeProof.DirectAffineGoal.read_value
  checkNativeProofAxioms `NativeProof.DirectAffineGoal.visited
  checkNativeProofAxioms `NativeProof.DirectAffineGoal.accepted_refutes
  checkNativeProofAxioms `NativeProof.DirectAffineGoal.checked
  checkNativeProofAxioms `NativeProof.DirectAffineGoal.Cases.positive
  checkNativeProofAxioms `NativeProof.DirectAffineGoal.Cases.negative
  checkNativeProofAxioms `NativeProof.DirectFormula.reified_source
  checkNativeProofAxioms `NativeProof.DirectFormula.raw_root
  checkNativeProofAxioms `NativeProof.BinderTrace.nonlocal_value
  checkNativeProofAxioms `NativeProof.BinderTrace.trace
  checkNativeProofAxioms `NativeProof.BinderTrace.from_empty
  checkNativeProofAxioms `NativeProof.BinderTrace.repeat_read
  checkNativeProofAxioms `NativeProof.BinderTrace.realized
  checkNativeProofAxioms `NativeProof.BinderTrace.retained_list_example
  checkNativeProofAxioms `NativeProof.DirectAffineGoal.raw_checked
  checkNativeProofAxioms `NativeProof.TracedSequenceEquality.cached_environment
  checkNativeProofAxioms `NativeProof.TracedSequenceEquality.equality_after_trace
  checkNativeProofAxioms `NativeProof.TracedSequenceEquality.reversed_columns
  checkNativeProofAxioms `NativeProof.ScopedRender.both_modes
  checkNativeProofAxioms `NativeProof.DirectLet.run_sound
  checkNativeProofAxioms `NativeProof.DirectLet.run_width
  checkNativeProofAxioms `NativeProof.DirectLet.stable_after
  checkNativeProofAxioms `NativeProof.DirectLet.scope_restored
  checkNativeProofAxioms `NativeProof.DirectLet.retained_trace
  checkNativeProofAxioms `NativeProof.ScopedColumns.checked
  checkNativeProofAxioms `NativeProof.ScopedEquality.checked
  checkNativeProofAxioms `NativeProof.ScopedEquality.Cases.source_by_replay
  checkNativeProofAxioms `NativeProof.ScopedEquality.Cases.negative_replay
  checkNativeProofAxioms `NativeProof.ScopedEquality.Cases.negative_weights
  checkNativeProofAxioms `NativeProof.MutableScopedEquality.locals_restored
  checkNativeProofAxioms `NativeProof.MutableScopedEquality.success_iff
  checkNativeProofAxioms `NativeProof.MutableScopedEquality.right_failure
  checkNativeProofAxioms `NativeProof.MutableScopedEquality.wrong_carrier
  checkNativeProofAxioms `NativeProof.ScopedPremises.checked
  checkNativeProofAxioms `NativeProof.ScopedVisits.completes_iff
  checkNativeProofAxioms `NativeProof.ScopedVisits.first_failure
  checkNativeProofAxioms `NativeProof.ScopedVisits.scoped_completed
  checkNativeProofAxioms `NativeProof.ScopedVisits.checked
  checkNativeProofAxioms `NativeProof.MixedProductPremises.product_omitted
  checkNativeProofAxioms `NativeProof.MixedProductPremises.last_four_visits
  checkNativeProofAxioms `NativeProof.MixedProductPremises.scanned
  checkNativeProofAxioms `NativeProof.MixedProductPremises.checked_source
  checkNativeProofAxioms `NativeProof.MixedProductPremises.checked_bytes
  checkNativeProofAxioms `NativeProof.ScopedPremises.Cases.omitted_then_proved
  checkNativeProofAxioms `NativeProof.ScopedPremises.Cases.omitted_without_proof
  checkNativeProofAxioms `NativeProof.ScopedPremises.Cases.invalid_stops

run_cmd
  checkNativeProofAxioms `NativeProof.MixedInteger.binary_ok
  checkNativeProofAxioms `NativeProof.MixedInteger.compile_sound
  checkNativeProofAxioms `NativeProof.MixedInteger.supported
  checkNativeProofAxioms `NativeProof.MixedInteger.compiled_row
  checkNativeProofAxioms `NativeProof.MixedIntegerRaw.parsed
  checkNativeProofAxioms `NativeProof.MixedIntegerRaw.parse_at_depth
  checkNativeProofAxioms `NativeProof.MixedIntegerRaw.parse_complete
  checkNativeProofAxioms `NativeProof.MixedIntegerRaw.original_value
  checkNativeProofAxioms `NativeProof.MixedIntegerRaw.checked_original
  checkNativeProofAxioms `NativeProof.MixedIntegerRaw.qualification_controls
  checkNativeProofAxioms `NativeProof.MixedDeclarations.position
  checkNativeProofAxioms `NativeProof.MixedDeclarations.declarations
  checkNativeProofAxioms `NativeProof.MixedDeclarations.accepted
  checkNativeProofAxioms `NativeProof.MixedCompare.rows_meaning
  checkNativeProofAxioms `NativeProof.MixedCompare.diff_failure
  checkNativeProofAxioms `NativeProof.MixedCompare.negation_failure
  checkNativeProofAxioms `NativeProof.MixedCompare.shape
  checkNativeProofAxioms `NativeProof.MixedCompare.final_value
  checkNativeProofAxioms `NativeProof.MixedGraph.unique_values
  checkNativeProofAxioms `NativeProof.MixedGraph.insert_value
  checkNativeProofAxioms `NativeProof.MixedGraph.project_valid
  checkNativeProofAxioms `NativeProof.MixedLogic.visit_sound
  checkNativeProofAxioms `NativeProof.MixedScalar.comparison
  checkNativeProofAxioms `NativeProof.MixedScalar.run_sound
  checkNativeProofAxioms `NativeProof.ZeroPadding.projected_value
  checkNativeProofAxioms `NativeProof.ZeroPadding.beyond_padding
  checkNativeProofAxioms `NativeProof.Scheduler.checked_padded
  checkNativeProofAxioms `NativeProof.SparseGoal.slot_order
  checkNativeProofAxioms `NativeProof.SparseGoal.graph_rows
  checkNativeProofAxioms `NativeProof.SparseGoal.effects_order
  checkNativeProofAxioms `NativeProof.SparseGoal.invalid_refused
  checkNativeProofAxioms `NativeProof.SparseGoal.checked
  checkNativeProofAxioms `NativeProof.SparseGoal.Cases.retained_length
  checkNativeProofAxioms `NativeProof.SparseGoal.Cases.strong_claim_fails
  checkNativeProofAxioms `NativeProof.SparseGoal.Cases.source_counterexample
  checkNativeProofAxioms `NativeProof.SparseGoal.Cases.malformed_refused
  checkNativeProofAxioms `NativeProof.SparseGoal.Cases.wrongly_bound_root
  checkNativeProofAxioms `NativeProof.SparseGoal.Cases.unallocated_read_refused
  checkNativeProofAxioms `NativeProof.MixedGoal.visited
  checkNativeProofAxioms `NativeProof.MixedGoal.checked
  checkNativeProofAxioms `NativeProof.MixedGoal.certified
  checkNativeProofAxioms `NativeProof.MixedGoal.original_certified
  checkNativeProofAxioms `NativeProof.MixedGoal.source_goal
  checkNativeProofAxioms `NativeProof.MixedGoal.checked_source
  checkNativeProofAxioms `NativeProof.MixedSourceCases.positive_receipt
  checkNativeProofAxioms `NativeProof.MixedSourceCases.source_by_replay
  checkNativeProofAxioms `NativeProof.MixedSourceCases.false_replay
  checkNativeProofAxioms `NativeProof.MixedGoal.Cases.positive
  checkNativeProofAxioms `NativeProof.MixedGoal.Cases.negative
  checkNativeProofAxioms `NativeProof.MixedGoal.Cases.counterexample

run_cmd
  checkNativeProofAxioms `NativeProof.MixedPartial.omitted
  checkNativeProofAxioms `NativeProof.MixedPartial.invalid
  checkNativeProofAxioms `NativeProof.MixedPartial.visit_sound
  checkNativeProofAxioms `NativeProof.MixedPartial.stops
  checkNativeProofAxioms `NativeProof.MixedPartial.resumes
  checkNativeProofAxioms `NativeProof.MixedPartial.scanned
  checkNativeProofAxioms `NativeProof.MixedPartial.certified
  checkNativeProofAxioms `NativeProof.MixedScalarRaw.visit_original
  checkNativeProofAxioms `NativeProof.MixedScalarRaw.original_value
  checkNativeProofAxioms `NativeProof.MixedScalarRaw.original_iff
  checkNativeProofAxioms `NativeProof.MixedScalarRaw.lexical_controls
  checkNativeProofAxioms `NativeProof.MixedScalarRaw.rejection_controls
  checkNativeProofAxioms `NativeProof.MixedParser.Cases.integer_equality
  checkNativeProofAxioms `NativeProof.MixedParser.Cases.boolean_equality
  checkNativeProofAxioms `NativeProof.MixedParser.Cases.unchanged_inputs
  checkNativeProofAxioms `NativeProof.MixedParser.Cases.wrong_sort
  checkNativeProofAxioms `NativeProof.MixedParser.Cases.wrong_builtin
  checkNativeProofAxioms `NativeProof.MixedParser.Cases.duplicate_binder
  checkNativeProofAxioms `NativeProof.MixedParser.Cases.lexical_scope
  checkNativeProofAxioms `NativeProof.MixedParser.Cases.exhausted_depth
  checkNativeProofAxioms `NativeProof.MixedParser.Cases.sparse_goals
  checkNativeProofAxioms `NativeProof.MixedParser.Cases.refused_premise

run_cmd
  checkNativeProofAxioms `NativeProof.MixedReceipt.accepted
  checkNativeProofAxioms `NativeProof.MixedReceipt.checked_source
  checkNativeProofAxioms `NativeProof.MixedReceipt.contents
  checkNativeProofAxioms `NativeProof.MixedReceipt.checked_bytes
  checkNativeProofAxioms `NativeProof.MixedReceipt.Cases.weighted_order
  checkNativeProofAxioms `NativeProof.MixedVisitLimits.hypothesis_root
  checkNativeProofAxioms `NativeProof.MixedVisitLimits.integer_raw
  checkNativeProofAxioms `NativeProof.MixedVisitLimits.scalar_raw
  checkNativeProofAxioms `NativeProof.MixedVisitLimits.parsed_trace
  checkNativeProofAxioms `NativeProof.MixedVisitLimits.all_attempted
  checkNativeProofAxioms `NativeProof.MixedVisitLimits.walk_append
  checkNativeProofAxioms `NativeProof.MixedVisitLimits.walk_iff
  checkNativeProofAxioms `NativeProof.MixedVisitLimits.deepest_le
  checkNativeProofAxioms `NativeProof.MixedVisitLimits.eligible_iff
  checkNativeProofAxioms `NativeProof.MixedVisitLimits.count_boundary
  checkNativeProofAxioms `NativeProof.MixedVisitLimits.depth_boundary
  checkNativeProofAxioms `NativeProof.CountdownGuardKeys.source_guard
  checkNativeProofAxioms `NativeProof.CountdownGuardKeys.scoped_facts
  checkNativeProofAxioms `NativeProof.CountdownGuardKeys.observed_facts
  checkNativeProofAxioms `NativeProof.CountdownGuardKeys.refusal_controls
  checkNativeProofAxioms `NativeProof.CountdownGuardKeys.Observed.compiled_guards
  checkNativeProofAxioms `NativeProof.CountdownOccurrences.occurrence_count
  checkNativeProofAxioms `NativeProof.CountdownOccurrences.active_sound
  checkNativeProofAxioms `NativeProof.CountdownOccurrences.replay_complete
  checkNativeProofAxioms `NativeProof.CountdownOccurrences.replayed_call
  checkNativeProofAxioms `NativeProof.CountdownOccurrences.Observed.complete_example
  checkNativeProofAxioms `NativeProof.CountdownOccurrences.Observed.selected_branches
  checkNativeProofAxioms `NativeProof.CountdownOccurrences.Observed.replay_refusals

run_cmd
  checkNativeProofAxioms `NativeProof.StorageColumns.dense_allocate
  checkNativeProofAxioms `NativeProof.StorageColumns.stored_value
  checkNativeProofAxioms `NativeProof.SequenceRoots.from_allocation
  checkNativeProofAxioms `NativeProof.SequenceRoots.after_append
  checkNativeProofAxioms `NativeProof.SequenceRoots.length_roots
  checkNativeProofAxioms `NativeProof.Scheduler.commit_tick
  checkNativeProofAxioms `NativeProof.Scheduler.drained
  checkNativeProofAxioms `NativeProof.Scheduler.from_roots
  checkNativeProofAxioms `NativeProof.StructuralIntern.empty_good
  checkNativeProofAxioms `NativeProof.StructuralIntern.store_refines
  checkNativeProofAxioms `NativeProof.StructuralIntern.insert_add
  checkNativeProofAxioms `NativeProof.StructuralIntern.insert_meaning
  checkNativeProofAxioms `NativeProof.StructuralIntern.many_indexed
  checkNativeProofAxioms `NativeProof.StructuralIntern.finite_row_add
  checkNativeProofAxioms `NativeProof.BooleanTraversal.lower_sound
  checkNativeProofAxioms `NativeProof.BooleanTraversal.lower_succeeds_iff
  checkNativeProofAxioms `NativeProof.BooleanTraversal.replay_claim
  checkNativeProofAxioms `NativeProof.Scheduler.stored_step
  checkNativeProofAxioms `NativeProof.Scheduler.all_emitted
  checkNativeProofAxioms `NativeProof.Scheduler.terminal_values
  checkNativeProofAxioms `NativeProof.Scheduler.stored_goal
  checkNativeProofAxioms `NativeProof.Scheduler.checked_goal
  checkNativeProofAxioms `NativeProof.Scheduler.local_conflict_discards_only_case
  checkNativeProofAxioms `NativeProof.Scheduler.stale_split_is_removed
  checkNativeProofAxioms `NativeProof.Scheduler.ordered_rows
  checkNativeProofAxioms `NativeProof.Scheduler.compiled_finished
  checkNativeProofAxioms `NativeProof.Scheduler.compiled_selected
  checkNativeProofAxioms `NativeProof.Scheduler.compiled_difference
  checkNativeProofAxioms `NativeProof.InitialCase.survives
  checkNativeProofAxioms `NativeProof.InitialCase.parent_iff
  checkNativeProofAxioms `NativeProof.InitialCase.links_once
  checkNativeProofAxioms `NativeProof.CountdownMeasure.source_rank
  checkNativeProofAxioms `NativeProof.CountdownMeasure.distinct_interval
  checkNativeProofAxioms `NativeProof.CountdownMeasure.selects_value
  checkNativeProofAxioms `NativeProof.CountdownMeasure.carriers
  checkNativeProofAxioms `NativeProof.CountdownMeasure.emitted
  checkNativeProofAxioms `NativeProof.CountdownEmitted.emitted_rank
  checkNativeProofAxioms `NativeProof.CarrierDefaults.instance_term
  checkNativeProofAxioms `NativeProof.CarrierDefaults.vector_default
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
      `NativeProof.SparseValues.replicated, `NativeProof.SparseValues.read, `NativeProof.SparseValues.write,
      `NativeProof.SparseValues.clip, `NativeProof.SparseValues.write_valid, `NativeProof.SparseValues.clip_valid,
      `NativeProof.SparseValues.canonical, `NativeProof.SparseValues.element_guard, `NativeProof.SparseValues.reified,
      `NativeProof.GroundWord.word, `NativeProof.GroundWord.range, `NativeProof.GroundValues.arithmetic,
      `NativeProof.GroundValues.exponent, `NativeProof.GroundValues.big_arithmetic, `NativeProof.GroundValues.big_comparison,
      `NativeProof.GroundValues.read_correct, `NativeProof.GroundValues.update_correct,
      `NativeProof.GroundValues.slice_correct, `NativeProof.GroundValues.repeated_read, `NativeProof.GroundValues.repeated_slice,
      `NativeProof.GroundValues.representation_injective, `NativeProof.GroundValues.enumeration, `NativeProof.GroundValues.element_domain,
      `NativeProof.GroundValues.option_range, `NativeProof.GroundValues.option_witness, `NativeProof.GroundTerms.closed,
      `NativeProof.GroundTerms.big_fold, `NativeProof.GroundTerms.big_claim,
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
      `NativeProof.TranslateRoots.exact_order, `NativeProof.TranslateRoots.incomplete_refused,
      `NativeProof.TranslateRoots.failed_refused, `NativeProof.TranslateRoots.counterexample_roots,
      `NativeProof.TranslateRoots.compact_value, `NativeProof.TranslateRoots.expansion_failure,
      `NativeProof.TranslateRoots.translated_claim, `NativeProof.TranslateRoots.matrix_refutes,
      `NativeProof.TranslateRoots.failed_plan_control,
      `NativeProof.TranslateRoots.shared_ids, `NativeProof.TranslateRoots.scalar_truth,
      `NativeProof.TranslateRoots.positive_list_equality, `NativeProof.TranslateRoots.graph_claim,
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
      `NativeProof.GuardedSum.normalized_update, `NativeProof.Measure.calls_wellFounded, `NativeProof.GoalInventory.enumerated, `NativeProof.GoalInventory.numbered_by_site, `NativeProof.GoalInventory.every_item, `NativeProof.BinderScope.close_preserves, `NativeProof.BinderScope.chosen_fresh,
      `NativeProof.QuantifiedContext.opened_sound, `NativeProof.QuantifiedContext.instance_from_universal,
      `NativeProof.PointwiseIds.realize, `NativeProof.PointwiseIds.step_sound, `NativeProof.PointwiseIds.read_sound,
      `NativeProof.PointwiseIds.keep_values, `NativeProof.PointwiseIds.learn_eq,
      `NativeProof.PointwiseIds.aliases_sound, `NativeProof.PointwiseIds.reached_prefix,
      `NativeProof.PointwiseCopy.copy_sound, `NativeProof.PointwiseCopy.guard_copy, `NativeProof.PointwiseCopy.erase_witness,
      `NativeProof.PointwiseCopy.positional, `NativeProof.PointwiseCopy.applied, `NativeProof.PointwiseCopy.application,
      `NativeProof.PointwiseIds.store, `NativeProof.PointwiseIds.expanded, `NativeProof.PointwiseIds.prefix_expression,
      `NativeProof.PointwiseStore.extends_prefix, `NativeProof.LoopGoal.terminates, `NativeProof.BranchGoal.retained_exactly, `NativeProof.BranchGoal.after_assert_in, `NativeProof.BranchGoal.after_assert, `NativeProof.BranchGoal.taken,
      `NativeProof.BranchGoal.path_facts, `NativeProof.BranchGoal.path_local,
      `NativeProof.BranchGoal.raises_exactly, `NativeProof.BranchGoal.observations_dominate, `NativeProof.BranchGoal.guard_erases,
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
  for i in [:97] do
    checkNativeProofAxioms (Lean.Name.str `NativeProof.GroundCases ("observed" ++ toString i))

run_cmd
  checkNativeProofAxioms `NativeProof.CountdownArguments.argument_decreases
  checkNativeProofAxioms `NativeProof.CountdownArguments.replayed_argument
  checkNativeProofAxioms `NativeProof.MixedLogic.valueAt_bound
  checkNativeProofAxioms `NativeProof.MixedParser.Cases.ssa_spellings
  checkNativeProofAxioms `NativeProof.MixedParser.Cases.ssa_refuses
  checkNativeProofAxioms `NativeProof.PreparedRenaming.typed_assignment
  checkNativeProofAxioms `NativeProof.PreparedRenaming.evaluation
  checkNativeProofAxioms `NativeProof.PreparedRenaming.checked_source
  checkNativeProofAxioms `NativeProof.PreparedRenaming.Cases.reordered
  checkNativeProofAxioms `NativeProof.PreparedRenaming.Cases.refused
  checkNativeProofAxioms `NativeProof.SchedulerPruned.run_agrees
  checkNativeProofAxioms `NativeProof.SchedulerPruned.begin_agrees
  checkNativeProofAxioms `NativeProof.SchedulerPruned.lower_agrees
  checkNativeProofAxioms `NativeProof.PrunedReceipt.prepare_agrees
  checkNativeProofAxioms `NativeProof.PrunedReceipt.contents
  checkNativeProofAxioms `NativeProof.PrunedReceipt.checked_bytes

run_cmd
  checkNativeProofAxioms `NativeProof.CountdownOccurrences.Observed.matched_arguments
  checkNativeProofAxioms `NativeProof.CountdownOccurrences.Observed.refused_arguments
  checkNativeProofAxioms `NativeProof.PrunedReceipt.Cases.checked_matrix
  checkNativeProofAxioms `NativeProof.PrunedReceipt.Cases.inconsistent_roots
  checkNativeProofAxioms `NativeProof.PrunedReceipt.Cases.invalid_ordinals
  checkNativeProofAxioms `NativeProof.PreparedRenaming.Observed.correspondence
  checkNativeProofAxioms `NativeProof.PreparedRenaming.Observed.original_from_receipt
  checkNativeProofAxioms `NativeProof.PreparedRenaming.Observed.changed_claim_refused

run_cmd
  checkNativeProofAxioms `NativeProof.GuardedData.split
  checkNativeProofAxioms `NativeProof.GuardedData.substitute
  checkNativeProofAxioms `NativeProof.GuardedData.missingArm
  checkNativeProofAxioms `NativeProof.RecursiveField.unfold_valid
  checkNativeProofAxioms `NativeProof.RecursiveField.domain
  checkNativeProofAxioms `NativeProof.RecursiveField.refined_domain
  checkNativeProofAxioms `NativeProof.RecursiveField.resolved_domain
  checkNativeProofAxioms `NativeProof.RecursiveField.bad_tail
  checkNativeProofAxioms `NativeProof.RecursiveField.bad_refinement
  checkNativeProofAxioms `NativeProof.FiniteCollections.empty
  checkNativeProofAxioms `NativeProof.FiniteCollections.remove
  checkNativeProofAxioms `NativeProof.FiniteCollections.insert
  checkNativeProofAxioms `NativeProof.FiniteCollections.domain
  checkNativeProofAxioms `NativeProof.FiniteCollections.length
  checkNativeProofAxioms `NativeProof.FiniteCollections.map_guard
  checkNativeProofAxioms `NativeProof.FiniteCollections.set_guard
  checkNativeProofAxioms `NativeProof.FiniteCollections.set_remove
  checkNativeProofAxioms `NativeProof.FiniteCollections.set_insert
  checkNativeProofAxioms `NativeProof.FiniteCollections.set_eq
  checkNativeProofAxioms `NativeProof.FiniteCollections.map_eq
  checkNativeProofAxioms `NativeProof.FiniteCollections.stale
  checkNativeProofAxioms `NativeProof.FiniteCollections.missing

run_cmd
  checkNativeProofAxioms `NativeProof.MapCancel.absent
  checkNativeProofAxioms `NativeProof.MapCancel.readWrite
  checkNativeProofAxioms `NativeProof.MapCancel.cancelIff
  checkNativeProofAxioms `NativeProof.MapCancel.restorePresent
  checkNativeProofAxioms `NativeProof.MapCancel.restoreAbsent
  checkNativeProofAxioms `NativeProof.MapCancel.restoreVector
  checkNativeProofAxioms `NativeProof.MapCancel.changedKey
  checkNativeProofAxioms `NativeProof.MapCancel.changedValue
  checkNativeProofAxioms `NativeProof.MapCancel.changedBase
  checkNativeProofAxioms `NativeProof.MapCancel.wrongGuard
  checkNativeProofAxioms `NativeProof.MapUpdates.commute
  checkNativeProofAxioms `NativeProof.MapUpdates.shadow
  checkNativeProofAxioms `NativeProof.MapUpdates.removeAbsent
  checkNativeProofAxioms `NativeProof.MapUpdates.missingPremise
  checkNativeProofAxioms `NativeProof.StructuralWf.empty
  checkNativeProofAxioms `NativeProof.StructuralWf.insert
  checkNativeProofAxioms `NativeProof.StructuralWf.remove
  checkNativeProofAxioms `NativeProof.StructuralWf.lookup_empty
  checkNativeProofAxioms `NativeProof.StructuralWf.lookup_insert_eq
  checkNativeProofAxioms `NativeProof.StructuralWf.lookup_insert_ne
  checkNativeProofAxioms `NativeProof.StructuralWf.lookup_remove_eq
  checkNativeProofAxioms `NativeProof.StructuralWf.lookup_remove_ne
  checkNativeProofAxioms `NativeProof.StructuralWf.contains_domain
  checkNativeProofAxioms `NativeProof.StructuralWf.empty_has_no_key
  checkNativeProofAxioms `NativeProof.StructuralWf.other_key_stays_absent
  checkNativeProofAxioms `NativeProof.StructuralWf.inserted_key_present
  checkNativeProofAxioms `NativeProof.StructuralWf.conditional
  checkNativeProofAxioms `NativeProof.StructuralWf.option_match
  checkNativeProofAxioms `NativeProof.StructuralWf.field
  checkNativeProofAxioms `NativeProof.StructuralWf.literal_length
  checkNativeProofAxioms `NativeProof.StructuralWf.literal_get
  checkNativeProofAxioms `NativeProof.StructuralWf.literal
  checkNativeProofAxioms `NativeProof.StructuralWf.array
  checkNativeProofAxioms `NativeProof.StructuralWf.vector
  checkNativeProofAxioms `NativeProof.StructuralWf.view
  checkNativeProofAxioms `NativeProof.StructuralWf.get_total
  checkNativeProofAxioms `NativeProof.StructuralWf.empty_sequence
  checkNativeProofAxioms `NativeProof.StructuralWf.empty_array
  checkNativeProofAxioms `NativeProof.StructuralWf.empty_vector
  checkNativeProofAxioms `NativeProof.StructuralWf.empty_option
  checkNativeProofAxioms `NativeProof.StructuralWf.empty_map
  checkNativeProofAxioms `NativeProof.StructuralWf.machine_default
  checkNativeProofAxioms `NativeProof.StructuralWf.restore
  checkNativeProofAxioms `NativeProof.StructuralWf.guarded_fold
  checkNativeProofAxioms `NativeProof.StructuralWf.include_body
  checkNativeProofAxioms `NativeProof.StructuralWf.include_entries
  checkNativeProofAxioms `NativeProof.StructuralWf.replay
  checkNativeProofAxioms `NativeProof.StructuralWf.replay_body
  checkNativeProofAxioms `NativeProof.StructuralWf.bad_key
  checkNativeProofAxioms `NativeProof.StructuralWf.bad_default
  checkNativeProofAxioms `NativeProof.StructuralWf.bad_refinement

run_cmd
  checkNativeProofAxioms `NativeProof.ReceiptIdentity.original_at
  checkNativeProofAxioms `NativeProof.ReceiptIdentity.accepted
  checkNativeProofAxioms `NativeProof.ServiceVector.empty_capacity
  checkNativeProofAxioms `NativeProof.ServicePrelude.slice
  checkNativeProofAxioms `NativeProof.ServicePrelude.splice
  checkNativeProofAxioms `NativeProof.ServicePrelude.set_nonnegative
  checkNativeProofAxioms `NativeProof.ServicePrelude.set_outside
  checkNativeProofAxioms `NativeProof.ServicePrelude.finite_listing
  checkNativeProofAxioms `NativeProof.ServicePrelude.listed_length
  checkNativeProofAxioms `NativeProof.ServicePrelude.empty_length
  checkNativeProofAxioms `NativeProof.ServicePrelude.empty_finite
  checkNativeProofAxioms `NativeProof.ServicePrelude.insert_finite
  checkNativeProofAxioms `NativeProof.ServicePrelude.remove_finite
  checkNativeProofAxioms `NativeProof.ServicePrelude.insert_length
  checkNativeProofAxioms `NativeProof.ServicePrelude.remove_length
  checkNativeProofAxioms `NativeProof.ServicePrelude.insert_domain
  checkNativeProofAxioms `NativeProof.ServicePrelude.remove_domain
  checkNativeProofAxioms `NativeProof.ServicePrelude.empty_domain
  checkNativeProofAxioms `NativeProof.ServicePrelude.map_insert_length
  checkNativeProofAxioms `NativeProof.ServicePrelude.map_remove_length
  checkNativeProofAxioms `NativeProof.ServicePrelude.replace
  checkNativeProofAxioms `NativeProof.ServicePrelude.lookup_insert
  checkNativeProofAxioms `NativeProof.ServicePrelude.lookup_remove
  checkNativeProofAxioms `NativeProof.PrunedReceipt.checked_replay
  checkNativeProofAxioms `NativeProof.PrunedReceipt.Cases.prepared_one_cut
  checkNativeProofAxioms `NativeProof.PrunedReceipt.Cases.observed_receipt
  checkNativeProofAxioms `NativeProof.PreparedRenaming.Observed.original_claim

run_cmd
  checkNativeProofAxioms `NativeProof.BranchExecution.expression
  checkNativeProofAxioms `NativeProof.BranchExecution.assertion
  checkNativeProofAxioms `NativeProof.BranchExecution.range_holds
  checkNativeProofAxioms `NativeProof.BranchExecution.assignment_holds
  checkNativeProofAxioms `NativeProof.BranchExecution.selected_holds
  checkNativeProofAxioms `NativeProof.BranchExecution.asserted_on_path

run_cmd
  checkNativeProofAxioms `NativeProof.RawBounds.source_binding
  checkNativeProofAxioms `NativeProof.RawBounds.established
  checkNativeProofAxioms `NativeProof.BoundsReceipt.checked_bytes

run_cmd
  checkNativeProofAxioms `NativeProof.RawBounds.Cases.accepted_conjunction
  checkNativeProofAxioms `NativeProof.RawBounds.Cases.refused
  checkNativeProofAxioms `NativeProof.RawBounds.Cases.strict_boundary

run_cmd
  checkNativeProofAxioms `NativeProof.RawBoundFacts.established
  checkNativeProofAxioms `NativeProof.RawBoundFacts.checked_bytes
  checkNativeProofAxioms `NativeProof.RawBoundFacts.original_premises

run_cmd
  checkNativeProofAxioms `NativeProof.CountdownDomain.raw_path
  checkNativeProofAxioms `NativeProof.CountdownDomain.recursive_step
  checkNativeProofAxioms `NativeProof.CountdownDomain.unique
  checkNativeProofAxioms `NativeProof.EvidenceRead.selector_inverse
  checkNativeProofAxioms `NativeProof.EvidenceRead.exact_bytes
  checkNativeProofAxioms `NativeProof.EvidenceRead.replay_eq

run_cmd
  checkNativeProofAxioms `NativeProof.ContextualReceipt.learned_guard
  checkNativeProofAxioms `NativeProof.ContextualReceipt.selected
  checkNativeProofAxioms `NativeProof.ContextualReceipt.checked_bytes

run_cmd
  checkNativeProofAxioms `NativeProof.DirectClosureReceipt.project_sound
  checkNativeProofAxioms `NativeProof.DirectClosureReceipt.proves_sound
  checkNativeProofAxioms `NativeProof.DirectClosureReceipt.closes_sound
  checkNativeProofAxioms `NativeProof.DirectClosureReceipt.verified
  checkNativeProofAxioms `NativeProof.DirectClosureReceipt.selected
  checkNativeProofAxioms `NativeProof.DirectClosureReceipt.checked
  checkNativeProofAxioms `NativeProof.DirectClosureReceipt.refused
  checkNativeProofAxioms `NativeProof.DirectClosureReceipt.appended
  checkNativeProofAxioms `NativeProof.LengthBoundReceipt.sound
  checkNativeProofAxioms `NativeProof.LengthBoundReceipt.verified
  checkNativeProofAxioms `NativeProof.LengthBoundReceipt.replay_one
  checkNativeProofAxioms `NativeProof.LengthBoundReceipt.rejected
  checkNativeProofAxioms `NativeProof.LengthBoundReceipt.append_rejected

run_cmd
  checkNativeProofAxioms `NativeProof.LengthBoundCases.exact_index
  checkNativeProofAxioms `NativeProof.LengthBoundCases.bare_upper
  checkNativeProofAxioms `NativeProof.LengthBoundCases.no_wrong_column
  checkNativeProofAxioms `NativeProof.LengthBoundCases.no_past_end
  checkNativeProofAxioms `NativeProof.LengthBoundCases.no_negative_index
  checkNativeProofAxioms `NativeProof.LengthBoundCases.no_mismatched_guard
  checkNativeProofAxioms `NativeProof.LengthBoundCases.exact_function_name
  checkNativeProofAxioms `NativeProof.LengthBoundCases.counterexamples

run_cmd
  checkNativeProofAxioms `NativeProof.RecursiveDomains.unique
  checkNativeProofAxioms `NativeProof.RecursiveDomains.prefix_domain

run_cmd
  checkNativeProofAxioms `NativeProof.EvidenceString.quoted_roundtrip
  checkNativeProofAxioms `NativeProof.EvidenceNumber.read_decimal
  checkNativeProofAxioms `NativeProof.EvidenceDigest.hash_quoted
  checkNativeProofAxioms `NativeProof.EvidenceDigest.digest_roundtrip

run_cmd
  checkNativeProofAxioms `NativeProof.LengthMinimumReceipt.verified
  checkNativeProofAxioms `NativeProof.LengthBoundCases.both_minimum_spellings
  checkNativeProofAxioms `NativeProof.LengthBoundCases.an_upper_bound_is_insufficient
  checkNativeProofAxioms `NativeProof.LengthBoundCases.minimum_endpoint
  checkNativeProofAxioms `NativeProof.LengthBoundCases.minimum_is_attainable

run_cmd
  checkNativeProofAxioms `NativeProof.EvidenceFields.fields_inverse
  checkNativeProofAxioms `NativeProof.EvidenceFields.from_parse

run_cmd
  checkNativeProofAxioms `NativeProof.EvidenceStep.unsigned_inverse
  checkNativeProofAxioms `NativeProof.EvidenceStep.step_inverse

run_cmd
  checkNativeProofAxioms `NativeProof.EvidenceNumericToken.natural_token
  checkNativeProofAxioms `NativeProof.EvidenceNumericToken.integer_token

run_cmd
  checkNativeProofAxioms `NativeProof.EvidenceCollections.collected
  checkNativeProofAxioms `NativeProof.EvidenceCollections.array_eq
  checkNativeProofAxioms `NativeProof.EvidenceCollections.object_eq
  checkNativeProofAxioms `NativeProof.EvidenceCollections.member_token
  checkNativeProofAxioms `NativeProof.EvidenceCollections.string_token

run_cmd
  checkNativeProofAxioms `NativeProof.EvidenceLimits.array_count
  checkNativeProofAxioms `NativeProof.EvidenceLimits.object_count
  checkNativeProofAxioms `NativeProof.EvidenceLimits.array_element
  checkNativeProofAxioms `NativeProof.EvidenceLimits.object_element
  checkNativeProofAxioms `NativeProof.EvidenceLimits.member_value

run_cmd
  checkNativeProofAxioms `NativeProof.LoopExecution.realized
  checkNativeProofAxioms `NativeProof.LoopExecution.all_reached
  checkNativeProofAxioms `NativeProof.LoopExecution.terminates

run_cmd
  checkNativeProofAxioms `NativeProof.EvidenceEncoded.step_valid
  checkNativeProofAxioms `NativeProof.EvidenceEncoded.object_complete

run_cmd
  checkNativeProofAxioms `NativeProof.EvidenceRoundtrip.parsed
  checkNativeProofAxioms `NativeProof.EvidenceRoundtrip.actual_bytes
  checkNativeProofAxioms `NativeProof.EvidenceRoundtrip.read_canonical
  checkNativeProofAxioms `NativeProof.EvidenceRoundtrip.read_iff_canonical
  checkNativeProofAxioms `NativeProof.EvidenceRoundtrip.canonical_unique
  checkNativeProofAxioms `NativeProof.EvidenceRoundtrip.accepted_replay

run_cmd
  checkNativeProofAxioms `NativeProof.StatementPrinter.chosen_fresh
  checkNativeProofAxioms `NativeProof.StatementFrame.run_agrees
  checkNativeProofAxioms `NativeProof.StatementFrame.printed_names_agree
  checkNativeProofAxioms `NativeProof.StatementFrame.strict_run

run_cmd
  checkNativeProofAxioms `NativeProof.ContextualClosed.finite_interval
  checkNativeProofAxioms `NativeProof.ContextualClosed.replayed

run_cmd
  checkNativeProofAxioms `NativeProof.EvidenceRoundtrip.last_byte
  checkNativeProofAxioms `NativeProof.EvidenceRoundtrip.trailing_rejected
  checkNativeProofAxioms `NativeProof.EvidenceObjectOrder.sorted_keys
  checkNativeProofAxioms `NativeProof.EvidenceObjectOrder.object_bytes
  checkNativeProofAxioms `NativeProof.CoreTypeDomain.sequence
  checkNativeProofAxioms `NativeProof.CoreTypeDomain.fixed_array
  checkNativeProofAxioms `NativeProof.CoreTypeDomain.slice
  checkNativeProofAxioms `NativeProof.CoreTypeDomain.option
  checkNativeProofAxioms `NativeProof.CoreTypeDomain.unsigned
  checkNativeProofAxioms `NativeProof.CoreTypeDomain.signed
  checkNativeProofAxioms `NativeProof.CoreTypeDomain.bytes
  checkNativeProofAxioms `NativeProof.ScopedWordCore.quotient_step
  checkNativeProofAxioms `NativeProof.CanonicalCertificate.cut_fits
  checkNativeProofAxioms `NativeProof.CanonicalCertificate.step_fits
  checkNativeProofAxioms `NativeProof.CanonicalCertificate.punctuation
  checkNativeProofAxioms `NativeProof.CanonicalCertificate.canonical_writer
  checkNativeProofAxioms `NativeProof.CanonicalCertificate.decoded
  checkNativeProofAxioms `NativeProof.SerdeValueWriter.writer
  checkNativeProofAxioms `NativeProof.SerdeCertificate.all_orders
  checkNativeProofAxioms `NativeProof.SerdeCertificate.canonical
  checkNativeProofAxioms `NativeProof.SerdeCertificate.decoded
  checkNativeProofAxioms `NativeProof.CanonicalStrings.character
  checkNativeProofAxioms `NativeProof.CanonicalStrings.writer
  checkNativeProofAxioms `NativeProof.CanonicalStrings.recovered
  checkNativeProofAxioms `NativeProof.ScopedWordCore.scoped_argument
  checkNativeProofAxioms `NativeProof.ScopedWordCore.alias_step
  checkNativeProofAxioms `NativeProof.EvidenceRoundtrip.prefix_free
  checkNativeProofAxioms `NativeProof.EvidenceRoundtrip.extended_rejected
  checkNativeProofAxioms `NativeProof.ContextualClosed.decoded_candidate
  checkNativeProofAxioms `NativeProof.ContextualClosed.decoded_success

run_cmd
  checkNativeProofAxioms `NativeProof.StatementCarriers.carrier_agrees
  checkNativeProofAxioms `NativeProof.StatementCarriers.operator_agrees
  checkNativeProofAxioms `NativeProof.StatementCarriers.limited_text
  checkNativeProofAxioms `NativeProof.StatementCarriers.limited_total
  checkNativeProofAxioms `NativeProof.StatementBindings.fresh_total
  checkNativeProofAxioms `NativeProof.StatementBindings.fresh_first
  checkNativeProofAxioms `NativeProof.StatementBindings.choose_first
  checkNativeProofAxioms `NativeProof.StatementBindings.choose_capture_free
  checkNativeProofAxioms `NativeProof.StatementBindings.withBinder_run
  checkNativeProofAxioms `NativeProof.ConstructorEquality.allFields
  checkNativeProofAxioms `NativeProof.ConstructorEquality.reconstruct
  checkNativeProofAxioms `NativeProof.ConstructorEquality.squareEq
  checkNativeProofAxioms `NativeProof.ConstructorEquality.emptyEq
  checkNativeProofAxioms `NativeProof.ConstructorEquality.okEq
  checkNativeProofAxioms `NativeProof.ConstructorEquality.counterexamples
  checkNativeProofAxioms `NativeProof.RecordCases.specializeGuard
  checkNativeProofAxioms `NativeProof.RecordCases.rewriteFact
  checkNativeProofAxioms `NativeProof.RecordCases.refuteCases
  checkNativeProofAxioms `NativeProof.RecordCases.binaryTag
  checkNativeProofAxioms `NativeProof.RecordCases.lastIndex
  checkNativeProofAxioms `NativeProof.RecordCases.rangeCases
  checkNativeProofAxioms `NativeProof.RecordCases.observePush
  checkNativeProofAxioms `NativeProof.RecordSequences.mapLen
  checkNativeProofAxioms `NativeProof.RecordSequences.mapSubrange
  checkNativeProofAxioms `NativeProof.RecordSequences.mapConcat
  checkNativeProofAxioms `NativeProof.RecordSequences.mapUpdate
  checkNativeProofAxioms `NativeProof.RecordSequences.mapGet
  checkNativeProofAxioms `NativeProof.RecordSequences.separate
  checkNativeProofAxioms `NativeProof.RecordSequences.elementEq
  checkNativeProofAxioms `NativeProof.RecordSequences.listEq
  checkNativeProofAxioms `NativeProof.RecordSequences.evalObserve
  checkNativeProofAxioms `NativeProof.RecordSequences.transport
  checkNativeProofAxioms `NativeProof.EvidencePreparation.selected
  checkNativeProofAxioms `NativeProof.EvidencePreparation.routed
  checkNativeProofAxioms `NativeProof.EchoTrace.through_last
  checkNativeProofAxioms `NativeProof.EchoTrace.sent_prefix
  checkNativeProofAxioms `NativeProof.EchoTrace.exact_echo
  checkNativeProofAxioms `NativeProof.EchoTrace.segmentation
  checkNativeProofAxioms `NativeProof.EchoTrace.counts_miss_reordering
  checkNativeProofAxioms `NativeProof.EchoTrace.Host.replay_prefix
  checkNativeProofAxioms `NativeProof.EchoTrace.Host.exact
  checkNativeProofAxioms `NativeProof.EchoTrace.Delivery.correct
  checkNativeProofAxioms `NativeProof.EchoTrace.Delivery.loop_iff_valid
  checkNativeProofAxioms `NativeProof.EchoTrace.Delivery.Run.attempt_bound
  checkNativeProofAxioms `NativeProof.EchoTrace.Delivery.waiting
  checkNativeProofAxioms `NativeProof.EchoTrace.Delivery.terminates
  checkNativeProofAxioms `NativeProof.EchoTrace.Delivery.drains
  checkNativeProofAxioms `NativeProof.EchoTrace.Delivery.replay
  checkNativeProofAxioms `NativeProof.EchoTrace.Delivery.frame_ready
  checkNativeProofAxioms `NativeProof.EchoTrace.Delivery.replay_frame
  checkNativeProofAxioms `NativeProof.EchoTrace.Delivery.stopped_rejected
  checkNativeProofAxioms `NativeProof.EchoTrace.Delivery.exact_iff
  checkNativeProofAxioms `NativeProof.EchoTrace.Delivery.Round.schedule
  checkNativeProofAxioms `NativeProof.EchoTrace.Delivery.Round.ordered
  checkNativeProofAxioms `NativeProof.EchoTrace.Delivery.Connection.ordered
  checkNativeProofAxioms `NativeProof.EchoTrace.Delivery.Connection.segmentation
  checkNativeProofAxioms `NativeProof.EchoTrace.Delivery.Connection.byte_bound
  checkNativeProofAxioms `NativeProof.SpliceSelection.conjuncts_sound
  checkNativeProofAxioms `NativeProof.SpliceSelection.selected_sound
  checkNativeProofAxioms `NativeProof.SpliceSelection.production_eq
  checkNativeProofAxioms `NativeProof.WideProducts.split_literal
  checkNativeProofAxioms `NativeProof.WideProducts.widened_product
  checkNativeProofAxioms `NativeProof.WideProducts.planes
  checkNativeProofAxioms `NativeProof.WideProducts.corners
  checkNativeProofAxioms `NativeProof.VectorSlice.width
  checkNativeProofAxioms `NativeProof.VectorSlice.nonempty
  checkNativeProofAxioms `NativeProof.VectorSlice.strengthen
  checkNativeProofAxioms `NativeProof.VectorSlice.controls
  checkNativeProofAxioms `NativeProof.VectorSlice.Bounds.fromPremises
  checkNativeProofAxioms `NativeProof.VectorSlice.Bounds.inferred
  checkNativeProofAxioms `NativeProof.VectorSlice.Bounds.lower
  checkNativeProofAxioms `NativeProof.VectorSlice.Bounds.strict
  checkNativeProofAxioms `NativeProof.VectorSlice.Bounds.upper
  checkNativeProofAxioms `NativeProof.VectorSlice.Bounds.sufficient
  checkNativeProofAxioms `NativeProof.VectorSlice.Bounds.missing_or_empty
  checkNativeProofAxioms `NativeProof.VectorSlice.Bounds.checked
  checkNativeProofAxioms `NativeProof.FieldSlice.found
  checkNativeProofAxioms `NativeProof.FieldSlice.width
  checkNativeProofAxioms `NativeProof.FieldSlice.nonempty
  checkNativeProofAxioms `NativeProof.FieldSlice.strengthen
  checkNativeProofAxioms `NativeProof.FieldSlice.controls
  checkNativeProofAxioms `NativeProof.FieldSlice.Bounds.selected
  checkNativeProofAxioms `NativeProof.FieldSlice.Bounds.premiseRows
  checkNativeProofAxioms `NativeProof.FieldSlice.Bounds.lower
  checkNativeProofAxioms `NativeProof.FieldSlice.Bounds.emptyPass
  checkNativeProofAxioms `NativeProof.FieldSlice.Bounds.longPass
  checkNativeProofAxioms `NativeProof.FieldSlice.Bounds.fromRefutation
  checkNativeProofAxioms `NativeProof.FieldSlice.Bounds.checked
  checkNativeProofAxioms `NativeProof.FieldSlice.Bounds.controls
  checkNativeProofAxioms `NativeProof.FieldSlice.Receipt.profile
  checkNativeProofAxioms `NativeProof.FieldSlice.Receipt.chosen
  checkNativeProofAxioms `NativeProof.FieldSlice.Receipt.checked
  checkNativeProofAxioms `NativeProof.FieldSlice.Receipt.wrongRoute
  checkNativeProofAxioms `NativeProof.GuardedSplice.contiguous
  checkNativeProofAxioms `NativeProof.GuardedSplice.subrange_slice
  checkNativeProofAxioms `NativeProof.GuardedSplice.h3
  checkNativeProofAxioms `NativeProof.GuardedSplice.outside
  checkNativeProofAxioms `NativeProof.WriterText.quoted_bytes
  checkNativeProofAxioms `NativeProof.WriterNumber.number_eq
  checkNativeProofAxioms `NativeProof.CertificateWriter.quoted_eq
  checkNativeProofAxioms `NativeProof.CertificateWriter.numbers_eq
  checkNativeProofAxioms `NativeProof.CertificateWriter.translation_eq
  checkNativeProofAxioms `NativeProof.CertificateWriter.step_eq
  checkNativeProofAxioms `NativeProof.CertificateWriter.encode_eq
  checkNativeProofAxioms `NativeProof.CertificateWriter.canonical_bytes
  checkNativeProofAxioms `NativeProof.CertificateReader.decoded
  checkNativeProofAxioms `NativeProof.CertificateReader.accepted
