"""Check the rules-2 control proofs and reobserve the checked Core release."""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import production


HERE = Path(__file__).resolve().parent
AUDIT = production.flow_fixture("Modules")
LEAN = HERE.parents[1]
SUPPORT = {
    "Makoto.Prelude": LEAN / "Makoto/Prelude.lean",
    "Makoto.V2": LEAN / "Makoto/V2.lean",
    "CoreJson": HERE.parent / "NativeProof/CoreJson.lean",
    "CoreBytes": LEAN.parent / "native/windows/CoreBytes.lean",
    "AxiomCheck": HERE.parent / "NativeProof/AxiomCheck.lean",
}
MODULES = """Control Rules Soundness Generator Join Cuts Examples Refinement Defined Expressions Ghost Words Values
Instructions Switch Heap Allocations Environment Loans Tasks Stacks Locks Sync
Effects Host Package Production Addition
Interpreted Table Scheduled Spawn SchemaSyntax Schema Binders Masks Scalar ScalarTable
HostBuffers HostSignatures HostSignatureCases HostDispatch GateBounds GateControls GateRandom GateLoop GateReleased
FlowCore FlowTerms FlowTuple FlowGen FlowDecode FlowExec FlowFamily FlowWP FlowShape
FlowSound FlowComplete FlowPath FlowJoin FlowCut FlowFrame FlowCall FlowLoop
FlowTrace FlowScope FlowRelease FlowLink
FlowTriple FlowModel FlowStatic FlowSteps FlowIteration FlowEntry FlowCompose FlowGeneral
FlowRecursion FlowEdges FlowBranches FlowExits FlowJumps FlowRounds FlowCompile FlowExtended
Owned OwnedTransfer MutOrder MutCore MutDecode MutPath MutStore MutBindings MutLinks
MutCall MutScope MutLeaf MutEdges MutJumps MutBranch MutLoop MutCompile MutRelease
ProjectedFields ProjectedRanges ProjectionDecode ProjectionTerms ProjectionPrint
ProjectionGoals ProjectionProof ProjectionRows ProjectionRangeProof ProjectionExec
ProjectionControls ProjectionRelease LinearSlots LinearFlow LinearFrame LinearDecode
LinearRelease DynamicLoans DynamicRanges DynamicPairs DynamicStep DynamicFootprint DynamicFrame
DynamicSyntax DynamicDecode DynamicGoals DynamicAccess DynamicRows DynamicRules DynamicLocal
DynamicRun DynamicTotal DynamicRelease
WindowLoans WindowFrame WindowLists WindowControls MixedArgs MixedAdapter MixedTrace
ArraySyntax ArrayDecode ArrayPlan ArrayGoals ArraySteps ArrayRows ArrayPairs ArrayExecute
ArrayBody ArrayBind ArrayGate MixedPaths ArrayRelease
CrossSyntax CrossDecode CrossSafe CrossGoals CrossFacts CrossAccess CrossSufficient
CrossWitness CrossNecessary CrossLocal CrossCall CrossBody CrossStep CrossRun
CrossCells CrossControl CrossTotal CrossAlignment CrossRelease
MultiSyntax MultiDecode MultiGoals MultiFacts MultiLayout MultiProbe MultiOuter
MultiModels MultiSufficient MultiNecessary MultiCall MultiHelper MultiRec MultiRun
MultiReplay MultiEffects MultiSites MultiControl MultiTotal MultiOrder MultiRelease
ChainSyntax ChainDecode ChainGoals ChainOuter ChainFacts ChainChecks ChainGuards
ChainSufficient ChainProbe ChainReach ChainModels ChainNecessary ChainOrder
ChainLocal ChainBody ChainRanges ChainBorrow ChainRestore ChainInvoke ChainStep
ChainAllocator ChainHelper ChainAlignment ChainRec ChainRun ChainReplay ChainSchedule
ChainEffects ChainExamples ChainSites ChainControl ChainTotal ChainRelease
ForestSyntax ForestDecodePlans ForestDecode ForestInterval ForestGoals ForestFlow
ForestLengths ForestChecks ForestProbe ForestSkip ForestReach ForestOuter
ForestSufficient ForestModels ForestNecessary ForestPostModels ForestPosts ForestOrder
ForestRunFrame ForestRunRanges ForestRunBorrow ForestRunPut ForestRunStep
ForestRunCode ForestRunSchedule ForestRunBlock ForestRunRec ForestRunCountdown
ForestRunOrigin ForestRun ForestReplay ForestRunExamples ForestRelease
GridSyntax GridDecodePlans GridDecode GridInterval GridFlow GridGoals GridDecodeOrder
GridChecks GridProbe GridCuts GridSufficient GridModels GridReach GridNecessary
GridRunCode GridDecodeReplay GridRunRanges GridRunStep GridRunSchedule GridRunGuard
GridRunBranch GridRunCountdown GridRun GridRunExamples GridRelease
NestSyntax NestDecodePlans NestDecode NestInterval NestGoals NestDecodeOrder
NestCuts NestSufficient NestModels NestReach NestProbe NestLogic NestNecessary
NestRunCode NestDecodeReplay NestRunSchedule NestRunGuard NestRunShort NestRunBranch NestRunLevels
NestRun NestRunExamples NestRelease
WeightedSyntax WeightedDecodePlans WeightedDecode WeightedPaths WeightedInterval WeightedGoals
WeightedDecodeOrder
WeightedBytes WeightedCuts WeightedGuard WeightedSufficient WeightedModels WeightedReach
WeightedProbe WeightedNecessary WeightedRunCode WeightedDecodeReplay WeightedRunGuard
WeightedRunBranch WeightedRunSchedule WeightedRunArithmetic WeightedRunLevels
WeightedRun WeightedRunExamples WeightedRelease
SignedScaleSyntax SignedScaleDecode SignedScaleGoals SignedScaleRows SignedScaleValid
SignedScaleRun SignedScaleRelease
InterleaveSyntax InterleaveDecodePlans InterleaveDecode InterleaveGoals InterleaveDecodeOrder
InterleaveSufficient InterleaveReach InterleaveNecessary InterleaveRunCode InterleaveDecodeReplay
InterleaveRunSchedule InterleaveRunCountdown InterleaveRunBlock InterleaveRun
InterleaveRunExamples InterleaveRelease
SignedSliceSyntax SignedSliceDecode SignedSliceGoals SignedSliceRows SignedSliceValid
SignedSliceRun SignedSliceRelease
DispatchSyntax DispatchDecodePlans DispatchDecode DispatchGoals DispatchDecodeOrder
DispatchSufficient DispatchPaint DispatchSkip DispatchReach DispatchNecessary DispatchRunCode
DispatchDecodeReplay DispatchRunSchedule DispatchRunCountdown DispatchRunGuard DispatchRunBlock
DispatchRun DispatchRunExamples DispatchRelease
BlendSyntax BlendFeasible BlendDecodePlans BlendDecode BlendGoals BlendDecodeOrder
BlendFacts BlendPath BlendCells BlendReadProof BlendJoin BlendIndex BlendSufficient BlendBounds BlendEndpoints BlendRunCode
BlendDecodeReplay BlendRunIndex BlendRunSchedule BlendLive BlendRunCountdown BlendRunBlock BlendRun
BlendRunExamples BlendRelease
BlendNestedPaint BlendNestedSkip BlendNestedFork BlendNestedReach BlendNestedCut
BlendNestedLimits BlendNested
BlendContext BlendActualCall BlendReply BlendActualFork BlendActualCut BlendDerive BlendActualRelease
DualSliceSyntax DualSliceCorners DualSliceDecode DualSliceGoals DualSliceRows DualSliceValid
DualSliceRun DualSliceRelease
DualMixSyntax DualMixDecode DualMixGoals DualMixRows DualMixValid DualMixRanges DualMixRun
DualMixReplay DualMixRelease
SplitMixSyntax SplitMixDecode SplitMixGoals SplitMixRows SplitMixSafe SplitMixValid
SplitMixRanges SplitMixStep SplitMixRun SplitMixReplay SplitMixRelease SplitMixControls
FrameLoopSyntax FrameLoopDecode FrameLoopGoals FrameLoopRows FrameLoopSufficient FrameLoopProbe
FrameLoopRestore FrameLoopValid FrameLoopRun FrameLoopReplay FrameLoopRelease FrameLoopControls
MultiFrameSyntax MultiFrameDecode MultiFrameGoals MultiFrameRows MultiFrameCells
MultiFrameSufficient MultiFrameProbe MultiFrameRestore MultiFrameValid MultiFrameStep
MultiFrameRun MultiFrameReplay MultiFrameRelease MultiFrameControls
SignedTreeSyntax SignedTreeDivision SignedTreeEval SignedTreeDecode SignedTreeFlow SignedTreeGoals SignedTreeRows SignedTreeArithmetic
SignedTreeCuts SignedTreeValid SignedTreeFinite SignedTreeRunRanges SignedTreeRunStep
SignedTreeRunSchedule SignedTreeRun SignedTreeOrder SignedTreeReplay SignedTreeRelease SignedTreeDivisionControls
SignedTreeIntervals
LoopCells SignedTreeRunControls
WideMixSyntax WideMixDecode WideMixGoals WideMixValid WideMixRanges WideMixBorrow WideMixBody
WideMixHelper WideMixRestore WideMixRun WideMixReplay WideMixRelease
ScatterMixLayout ScatterMixBorrow ScatterMixRestore ScatterMixRun
ScatterMixSyntax ScatterMixDecode ScatterMixGoals ScatterMixValid ScatterMixOrigin
ScatterMixReplay ScatterMixRelease
WovenSyntax WovenDecode WovenGoals WovenRows WovenCuts WovenSufficient WovenProbe WovenValid
WovenAttempt WovenPrepare WovenGuard WovenStep WovenLoop WovenSchedule WovenRun WovenOrder
WovenReplay WovenFlow WovenRelease""".split()
MODULES += AUDIT["drop_modules"] + AUDIT["heap_modules"]
CHECKED = """run_safe terminates Terminates.completes sound Forward.exact_wp Forward.exact
Forward.sound Join.join Join.distinct Join.continuation
Cuts.intersection Cuts.history Cuts.allocated Cuts.increasing Cuts.distinct Cuts.entry
Cuts.backedge Cuts.cut Cuts.wp_cut Cuts.forward Cuts.Controls.countdown Cuts.Controls.stationary
Examples.recursion Examples.decreasing Examples.prefix_rejected
Refinement.valid_iff Refinement.call Refinement.transfer Refinement.lift Refinement.inherited
Refinement.stronger_rejected Refinement.weaker_rejected Refinement.body_alone_insufficient
Defined.emit_iff Defined.prefix_wd Defined.valid_iff Defined.on_return
Defined.false_self Defined.false_premise Defined.measure_rejected Defined.arbitrary_final
Defined.arbitrary_result Defined.ordered_valid
Expressions.exact Expressions.prefix_eval Expressions.existential_control Ghost.sound Ghost.forward Ghost.ledger
Ty.wrap_fits binary_domain Value.same_iff readView_allowed drop_frame drop_root drop_field
move_consumes assign_frame splice_frame wp_instruction
Switch.consumes Switch.unbound Switch.bound Switch.first_iff Switch.binding
Switch.wp_switch Switch.forward_switch Switch.move_route Switch.malformed_rejected
Heap.run_spec Heap.wp_sound Heap.framed Heap.tryAppend_spec Allocations.append_correct
Environment.scan_encode Environment.roundtrip Environment.short Environment.refused
Environment.independent Environment.same_result Environment.fill_spec Environment.capture_spec
Environment.lookup_spec Environment.run_spec Environment.wp_sound Environment.run_ok
Effects.run Effects.confined Effects.correct Effects.completes Effects.Trace.audit
Effects.exhausted Effects.Console.checked Effects.Console.functional Effects.Console.suspended
Effects.Console.hidden_read Effects.Console.missing_call Effects.Console.missing_grant
Effects.Console.widened_loan Effects.Console.forged_resume
Host.permitted Host.frame Host.generates Host.exact_window Host.wp_host Host.same_inputs
HostObserved.agrees HostObserved.route HostSignatures.exactSignature HostDispatch.declared
HostDispatch.acceptsMetadata HostDispatch.exactInvocation HostDispatch.distinct HostDispatch.sameIndex
HostDispatch.shapeRecord HostDispatch.effectCheck HostBuffers.exactBuffer HostBuffers.exactOutcome
GateBounds.site6 GateBounds.site13 GateBounds.fromReply GateLoop.draw GateLoop.waitingIff GateLoop.append
GateLoop.zeros GateLoop.zeroThenSuccess GateRandom.exactReply
Host.effect_check Host.agreement Host.stat_replies Host.signal_status Schema.host_roundtrip
Loans.snapshot_reads Loans.restore_frame Loans.call_sound Loans.disjoint Loans.two_ranges
Tasks.sound Tasks.no_fault Tasks.progress Tasks.stalled Tasks.Atomic.fetchAddWrap_step
Sync.detached_reaped Sync.wake_spec Sync.returns_spec Sync.frame Sync.consumes Sync.allowed
Sync.simulate Sync.forward Sync.workers_rejected Sync.linear_rejected Sync.fresh
Sync.park_can_fail Sync.cancellation Sync.cases_of_run Sync.scheduled
LockCall.sound Stacks.scheduler_goals Stacks.sound Stacks.exit Stacks.local_compatible
Stacks.checked_step Production.scheduled_execution Production.scheduled_iff
Spawn.goals Spawn.compatible Spawn.unrefined_rejected Spawn.refused Spawn.joined Spawn.outcomes
Spawn.refusal_matters Production.decoded_shape Production.valid_iff Production.forward_iff
Production.generator_correct Production.interprets Production.evaluated_iff
Production.interpreted_correct Package.inventory Package.sound Production.package_iff
Production.certify Production.observed_correct
Production.observed_run Production.observed_scheduled Production.typed
Schema.decoded Schema.roundtrip Schema.pinned Schema.projected Schema.observe Schema.tables
Schema.parameter Schema.function_table Schema.local_table Schema.statement Schema.signature Schema.clause
Schema.type_pinned Schema.spec_pinned Schema.stmt_pinned Schema.func_pinned
Binders.ordered Binders.normalized Binders.resolve Binders.missing Binders.located
Binders.distinct Binders.accepted Binders.exact_layout Binders.collected Binders.prefix_position
Binders.clash Binders.unbound Binders.occurrence Binders.version Binders.shared_version
Binders.plan_exact Binders.dense_read Binders.translate_iff Binders.arrival Binders.join
Binders.sparse Binders.rejected Binders.sparse_join
Masks.Bit.chain Masks.Bit.intersection Masks.Bit.distribute Masks.compact Masks.pre_iff
Masks.idempotent Masks.fixed Masks.covers Masks.live_iff Masks.fresh_iff Masks.backedge
Masks.Controls.killed Masks.Controls.accepted Masks.Controls.normal_only_rejected
Masks.Controls.break_exit Masks.Controls.earlier_iteration
eval_binary_copies Straight.Expr.stable Straight.Fact.stable Straight.previous
Straight.step Straight.advance Straight.block Straight.establishes Straight.covered
Straight.Expr.closed Straight.Fact.closed Straight.generated Straight.sound Straight.released
Straight.from_bytes Straight.observed_valid Straight.observed_table
Bridge.valid_cons Bridge.Inventory.rendered Bridge.coverage Bridge.item_at Bridge.procedure Bridge.externals
Bridge.entry Bridge.call_bound Bridge.projected Bridge.Controls.stopped_head
Bridge.Controls.forward_call Bridge.Controls.cyclic_calls
Bridge.lookup Bridge.total Bridge.pre_one Bridge.pre_two Bridge.next_iff
Bridge.wp_skip Bridge.wp_cont Bridge.wp_brk Bridge.wp_put Bridge.wp_binary
Bridge.wp_branch Bridge.wp_call Bridge.wp_loop Bridge.wp_check
Bridge.wp_seq Bridge.wp_ret Bridge.inv_reg_le Bridge.missing_read Bridge.overflow
Bridge.prev_wp Bridge.drain_wp Bridge.obligations_wp Bridge.obligations_forward
Bridge.obligations_correct Bridge.obligations_of_wp Bridge.obligations_iff
Bridge.drain_total Bridge.drain_iff Bridge.bad_step
Bridge.FitsAt.stable Bridge.Fits.stable Bridge.FitsAt.append Bridge.Fits.appendInt
Bridge.Emit.Within.stable Bridge.Emit.Within.mono Bridge.Emit.Realizes.stable
Bridge.Emit.shift_val Bridge.Emit.Within.shifted Bridge.Emit.merge_sound Bridge.Emit.merge_scoped
Bridge.Emit.merge_prefix Bridge.Emit.merge_raised Bridge.Emit.merge_collision_control
Bridge.Emit.prior_raise Bridge.Emit.write_raised Bridge.Emit.cut_raised Bridge.Emit.prior_back
Bridge.Emit.order_mem Bridge.Emit.cut_sound Bridge.Emit.Frame.refl Bridge.Emit.Frame.trans
Bridge.Emit.return_word Bridge.Emit.run_frame Bridge.Emit.round_frame
Bridge.Emit.Rounds.frame Bridge.Emit.cut_reached Bridge.Emit.loop_last
Bridge.Emit.expr_sound Bridge.Emit.expr_scoped Bridge.Emit.expr_list Bridge.Emit.expr_list_scoped
Bridge.Emit.bundle_holds Bridge.Emit.bundle_prior Bridge.Emit.argument_value
Bridge.Emit.argument_scoped Bridge.Emit.arguments_scoped Bridge.Emit.arguments_sound Bridge.Emit.invoke_prior
Bridge.Emit.invoke_scoped Bridge.Emit.invoke_sound Bridge.Emit.invoke_wp Bridge.Emit.invoke_typed
Bridge.Emit.CallControls.ordered Bridge.Emit.CallControls.swapped Bridge.Emit.Typed.actual
Bridge.Emit.loop_entry Bridge.Emit.loop_head Bridge.Emit.loop_back
Bridge.Emit.procedure_goals Bridge.Emit.run_prior Bridge.Emit.seq_parts Bridge.Emit.branch_parts
Bridge.Emit.loop_parts Bridge.Emit.branch_goals Bridge.Emit.loop_goals Bridge.Emit.checked_input
Bridge.Emit.call_goals Bridge.Emit.write_scope Bridge.Emit.cut_scope Bridge.Emit.guard_scoped
Bridge.Emit.learn_scoped Bridge.Emit.run_scoped Bridge.Matches.procedure
Bridge.Emit.reached_join Bridge.Emit.reached_head
Bridge.shape Bridge.sufficient Bridge.complete Bridge.Matches.unique Bridge.generated_iff
Bridge.from_bytes Bridge.Checked.exact Bridge.Checked.returns Bridge.observed_valid
Bridge.observed_checked Bridge.observed_general Bridge.observed_table Bridge.observed_result
Bridge.Emit.refresh Bridge.Total.Triple.mono Bridge.Total.Triple.mono_run
Bridge.Total.seq Bridge.Total.choose Bridge.Total.brk Bridge.Total.cont Bridge.Total.loop
Bridge.Total.static_spec Bridge.Total.snapshot
Bridge.Total.simple Bridge.Total.call Bridge.Total.Same.set Bridge.Total.tested Bridge.Total.guarded
Bridge.Total.allowed_proc Bridge.Total.default_allowed Bridge.Total.local_rejected
Bridge.Total.overwrite_rejected Bridge.Total.write_value Bridge.Total.models_skip
Bridge.Total.models_put Bridge.Total.models_binary Bridge.Total.models_check Bridge.Total.models_ret
Bridge.Total.models_loop Bridge.Total.initialize_path Bridge.Total.models_call
Bridge.Total.models_seq Bridge.Total.models_branch Bridge.Total.models Bridge.Total.verified
Bridge.Total.correct Bridge.Total.released Bridge.Total.decoded
Bridge.descent_iff Bridge.below_wf Bridge.self_below Bridge.Emit.back_valid
Bridge.Tuple.wellFounded Bridge.Tuple.descent_spec Bridge.Tuple.malformed Bridge.Tuple.reset
Bridge.Emit.rank_sound Bridge.Emit.rank_stable Bridge.Extended.rank_snapshot
Bridge.Total.of_verified Bridge.Total.argument_snapshot
Bridge.observed_extended Bridge.Accumulator.extended
Bridge.Inventory.unique Bridge.Extended.selected Bridge.Controls.tuple_ranks""".split()
CHECKED += AUDIT["accumulator"]
CHECKED_FAMILIES = len(CHECKED)
CHECKED += ["Grid.check_at", "Dispatch.compare_byte"]
CHECKED += ["Woven." + name for name in """
Shape.room Room.small Room.word checked projected Site.rows_iff Site.prior_iff Site.nonempty
Site.sufficient Site.lengths entry_iff cut_iff body_iff inside calls_valid Shape.sufficient
head_length step_length step_ok table_ok realize Shape.small Model.probed Model.room
Shape.necessary Shape.valid_iff Room.bound ranges_ok attempt_ok Room.fits64 prepare_ok test_ok
Ready.transfer Shape.order body_ok effect_append countdown_ok start_ok tour_bounds schedule_bounds
tour_all within change_at origin nested_ok Shape.correct site_order Connected.order Matches.count
decoded_caller replay_eq parsed matches_iff decoded_execution released refused""".split()]
CHECKED += ["Loans." + name for name in """
snapshot_bindings Window.Independent.symm Window.apart_iff Window.pairs_iff
Window.Valid.root_eq Window.indices_stable Window.read_atIndex Window.read_slice
Window.Valid.ready Window.snapshot_all Window.snapshot_perm Window.returned_slice
Window.restore_slice Window.restore_contents Window.Contents.unique Window.restore_perm
Window.Contents.shared Window.Contents.readback Window.restore_all Window.Controls.mixed
Window.Controls.replacement Window.Controls.checked Window.Controls.empty""".split()]
CHECKED += ["Mixed." + name for name in """
decoded split_loan split_value Ready.prepare prepared consumed checked_destination
move_loan copy_loan move_unique Bound.transfer writes_iff finish_iff finished
finish_consumed finish_frame preserved run_site wp_site site_sound
Controls.mixed_site Controls.rejected Paths.first_iff Paths.pair_iff Paths.collect_iff
Paths.pairs_iff Paths.Aligned.caller Paths.numbered_pairs Paths.ready Paths.prepared
Paths.array_aligned Paths.array_terms Paths.Controls.inventory Paths.Controls.static_paths""".split()]
CHECKED += ["ArrayCall." + name for name in """
bounded projected Controls.operands Controls.provenance Controls.stores Controls.limits Controls.ownership
Shape.root_unchanged Shape.prepared Shape.connected_iff valid_append Step.preserves Step.established
run_steps Shape.first numbered_holds Shape.established Linked.valid Aligned.value
pair_iff pairwise_iff pairwise Shape.initial_models Models.next step_ok executed
Shape.body_ok Shape.Effect.all_moved uses_linked saved_sizes value_live moved_boxes needs_entry
connected refused Shape.execute
Shape.initial_trace released""".split()]
CHECKED += ["Cross." + name for name in """
bounded projected connected Controls.allocator Controls.paths Controls.transfers Controls.countdown
Controls.limits holds_one helper_iff array_ok length_iff asNum_iff inputs_iff init_iff cut_iff loop_iff
branch_iff rec_iff recur_iff join_iff bounds_iff required_iff apart_iff Block.necessary Block.sufficient
restored_length Block.length branch_post recur_post Shape.sufficient
Block.probe_array Block.probe_slots Block.probe_reply Block.reach Shape.necessary Shape.iff_safe
Shape.changed_copyable Shape.changed_length Shape.changed_live initial_free prepare_rec finish_rec
copy_x invoke_ok allocate_ok bounds_ok Shape.step_ok Cells.changed Cells.sweep Cells.output
Shape.Free.localSlot Shape.Free.rootSlot Stable.trans Shape.changed_off Shape.sweep_exact Shape.output_exact
Shape.atIndex_ok Shape.guarded_ok Shape.rounds_ok Shape.descent_ok Shape.complete Shape.correct
Shape.Correct.initial_result Shape.Correct.origin Shape.Correct.byte_result
Controls.guarded Controls.propagate Controls.allocation
Block.terms Block.aligned Block.disjointRows Block.pairs Block.alloc_facts Block.heap_ok
Block.start_success Block.bound_pairs
matches_iff decoded_execution released refused""".split()]
CHECKED += ["Multi." + name for name in """
bounded put_body projected connected Connected.site Connected.recursive
Controls.roles Controls.paths Controls.joins Controls.temporaries Controls.countdown Controls.limits
Same.lengths join_iff join_lengths check_iff index_iff single_iff set_length single_lengths
Code.lengths single_valid Code.sufficient full fills_cons fills_append Fills.zero Zero.lengths
zeros_set Code.layout sample_ok Code.probe_ok inputs_iff init_iff cut_iff loop_iff rec_iff
recur_iff branch_iff posts_iff Input.lengths resumed_lengths fit array_zero Shape.reach
branch_facts loop_facts rec_facts sample_input sample_init exit_sizes loop_cut
Shape.sufficient Shape.necessary Shape.iff_safe changed_cells restore_commutes step_ok step_iff
run_put run_site_of run_site initial_free prepare_rec finish_rec
Stable.trans Stable.widen Stable.slot State.slot replay_eq
changed_off Code.effect_off Code.sweep_off Shape.output_off Origin.refl Origin.trans
changed_origin Code.effect_origin Code.sweep_origin Shape.output_origin choose Code.run_ok
Shape.guarded_ok Shape.rounds_ok Shape.descent_ok Shape.complete Shape.correct
Shape.Correct.initial_result Bytes.cells Shape.Correct.byte_result Controls.guarded Controls.propagate
bounds_append Code.cursor Code.order Shape.order Connected.order
matches_iff decoded_execution Execution.completed released refused""".split()]
CHECKED += ["Chain." + name for name in """
mark_index bounds_zero load_zero store unpack check_ok read_part move_box restore_one
bounded covered put_body projected connected Connected.site ordinary_binding Connected.recursive
Controls.paths Controls.grants Controls.roles Controls.temporaries Controls.countdown Controls.limits
helper_valid edges_iff choose_iff after_iff restored_lengths after_lengths trace_lengths
tests_iff tests_valid nonempty rows_valid emit_valid inputs_iff init_iff cut_iff loop_iff rec_iff
recur_iff branch_iff lengths_iff posts_iff Input.lengths resumed_lengths joined_iff joined_lengths
Shape.sufficient Zero.lengths slots granted skipped range_probe need_probe rows_fit probes
Shape.reach branch_facts loop_facts rec_facts sample_input sample_init exit_sizes loop_cut
last_base zero_iff Shape.necessary Shape.iff_safe access_append Cursor.order emit_order
last_site Shape.order Connected.order
put_ok State.agree allocate_ok Ends.agree Call.bounds_ok part_size part_live part_first
saved saved_state saved_ranges prepare_ok restore_commutes allowed_set finish_ok invoke_ok
Call.step_with_locals run_allocator_of allocator_ok run_put run_site_of
Cursor.alloc_facts Cursor.heap_ok initial_free initial_roots prepare_rec finish_rec
State.restore restore_preserves Vacant.keep Vacant.slot initial_vacant Stable.trans Stable.widen
Stable.slot ScalarTemps.trans ScalarTemps.slot State.slot replay_eq replay_fn
Call.changed_off effect_off sweep_off Shape.output_off Origin.refl Origin.trans Call.changed_origin
effect_origin sweep_origin Shape.output_origin Controls.assignments Controls.transfer
Shape.sizes_small Shape.limit_small sequence_ok Shape.atIndex_ok Shape.guarded_ok Shape.rounds_ok
Shape.descent_ok Shape.complete Shape.correct Shape.Correct.byte_result
Shape.schedule_length Shape.schedule_eq Controls.schedule Execution.scheduled
matches_iff decoded_execution Execution.completed released refused""".split()]
CHECKED += ["Forest." + name for name in """
mem_cuts cuts_nodup Connected.site ordinary_binding Connected.recursive
bounded posts_bound put_body projected connected Controls.endpoints Controls.paths Controls.branches
Controls.temporaries Controls.sparse Controls.countdown
Controls.postconditions Arg.fits_mono Call.fits_mono Code.interval_iff Shape.safe_iff Shape.interval_iff
Controls.intervals Controls.cut_limits
after_iff restore_lengths after_lengths choices_iff guarded_iff join_iff join_lengths Code.lengths
array_size_bound arg_iff arg_rows required_ok Ready.arg rows_valid Code.sufficient
Zero.lengths Arg.realize Arg.necessary granted rows_necessary
blanks_at CanSkip.seq single_skip join_skip Code.skip Reach.after Reach.arm Code.necessary
arrays_iff entry_iff init_iff cut_arrays_iff cut_iff loop_iff rec_iff recur_iff Entry.lengths Cut.lengths
roots_length roots_at Zero.arrays roots_zero model input_ok straight_reach before_length before_facts
loop_reach rec_reach Shape.sufficient Shape.necessary Shape.iff_safe
straight_exit loop_exit rec_join_iff rec_exit posts_iff loop_exit_lengths reply_lengths
rec_exit_lengths Shape.exit_iff
Cursor.order Code.next_site Code.order Shape.core_order Shape.exit_order Shape.order Connected.order
Code.writes_eq Connected.cuts_eq
Bytes.live Bytes.set State.agree State.slot Delta.refl Delta.trans Delta.widen Delta.slot size_small
fits copied compute copied_range allocate
Arg.check_ok Call.ranges_ok saved State.saved Checked.saved Arg.view_live Arg.view_size prepare_ok
finish_ok invoke_at invoke_ok Call.step_ok effect_append Vacant.of_empty Vacant.keep Vacant.slot
read_flag Code.run_ok initial_free initial_count initial_arg State.initial State.resumed
prepare_rec finish_rec Code.loop_ok Code.recur_ok Code.within Code.countdown_within Shape.within
trace_off previous_get trace_get trace_box trace_cell Shape.untouched
Shape.complete Shape.correct Shape.Correct.initial Controls.traces Controls.paths_run Controls.fail_closed
run_put run_site_of replay_eq replay_fn matches_iff matches_interval decoded_execution
Execution.initial Execution.postconditions Execution.untouched released refused""".split()]
CHECKED += ["Grid." + name for name in """
decrement
Shape.post_roots Shape.mem_cuts Shape.cuts_nodup Connected.site Connected.helper index_source
bounded put_body
projected connected Controls.endpoints Controls.ownership Controls.guard_paths Controls.countdowns
Controls.temporaries Controls.sparse Arg.interior Call.interior Shape.interior Shape.safe_iff
Shape.interval_iff Controls.corners Shape.core_order Shape.exit_order Shape.order Connected.order
Connected.cuts_eq Index.eval_term Arg.facts_iff RowReady.arg Arg.required_ok Call.rows_valid
Arg.realize Arg.necessary Call.rows_necessary cutFacts_iff CutAt.lengths counter_iff down_iff
dec_word decrease setup_iff outer_decrease inner_decrease inner_start outside_setup body_ready
Shape.control_valid positive_guard Shape.sufficient paint_get paint_ok painted palette_ok
first_width first_model
counter_model outer_width outer_model reset_width down_model reset_model body_width body_model
guard_valid guard_model probe_arm entry_limits branch_checks both_arms
Shape.necessary Shape.iff_safe Shape.exit_iff
run_put run_site_of replay_fn Counters.keep Index.compute_ok Arg.specialize Call.specialize
Arg.check_ok Call.ranges_ok Call.step_ok Shape.schedule_length Shape.within Shape.untouched
Shape.takeYes_positive Shape.test_ok Ready.transfer Shape.branch_ok start_ok Shape.complete Shape.correct
check_index load_byte tour_all tour_length
Controls.zero_threshold
Shape.Correct.initial Controls.reread Controls.mixed_results Controls.checks
matches_iff matches_interval decoded_execution Execution.postconditions Execution.untouched
Execution.initial released refused""".split()]
CHECKED += ["Nest." + name for name in """
Shape.mem_cuts Shape.cuts_nodup Shape.post_roots source_slots Connected.site Connected.helper
load_source bounded put_body projected connected Controls.layers Controls.loads Controls.guards
Controls.topology Controls.short_decode Controls.short_layout load_inside arg_inside call_inside
extra_inside Shape.interior Shape.scan_iff Shape.safe_iff
Shape.interval_iff Scope.steps_order Shape.core_order Shape.exit_order Shape.order Connected.order
Connected.cuts_eq initial_iff first_prepared init_prefix cut_lengths after_prefix descend
Prepared.plus Prepared.push Prepared.control Load.valid_rows first_prefix arm_prefix Prepared.more
Prepared.leaf Prepared.steps
Shape.sufficient Paints.lengths Paints.arrays painted first_reach Fixed.seed cut_width Fixed.cut
control_ok Reach.entry next_width Fixed.next Reach.advance Shape.exit_iff Load.realize Shape.color_byte
Load.rebind mark_small compare_ok first_model extra_ok Reach.extra rhs_model join_model guard_width
arm_model probe_arm Reach.leaf Reach.steps Shape.necessary Shape.iff_safe
run_put run_site_of replay_fn Layer.seed_le Shape.schedule_length Shape.within Shape.untouched
Load.read_ok pairCode_ok Extra.short_ok Shape.test_ok Shape.branch_ok budget_le accumulate_ok
Shape.levels_ok Shape.complete Controls.short_circuit Controls.joined_results
Shape.correct Shape.Correct.initial Controls.reread Controls.mixed_results Controls.checks
matches_iff matches_interval decoded_execution Execution.postconditions Execution.untouched
Execution.initial released refused""".split()]
CHECKED += ["Weighted." + name for name in """
Cmp.fact_iff Cmp.checked Controls.comparisons Controls.compare_reads
Shape.mem_cuts Shape.cuts_nodup Shape.post_roots source_slots Connected.site Connected.helper
load_source bounded put_body projected connected Controls.coefficients Controls.nested
Controls.traversal Controls.temporaries History.extend pair_ok Guard.checked arg_inside call_inside
Shape.checkedLeaf Shape.scan_sound Shape.interval_sound Guard.rows_order Scope.steps_order
Shape.core_order Shape.exit_order Shape.order Connected.order Connected.control_order
Connected.cuts_eq Arrays.array Arrays.zero live_ok live_reflects Reflects.lengths Reflects.get
initial_iff first_prepared init_prefix cut_lengths after_prefix descend cut_arrays Prepared.key
Prepared.plus shift_prefix Prepared.push Prepared.control load_value Guard.skipped Guard.taken
Guard.out_neg Guard.out_join Guard.facts_eval Guard.valid_rows Prepared.arm Prepared.leaf
Prepared.steps Shape.sufficient Reflects.arrays painted first_reach Fixed.seed cut_width
Fixed.cut control_ok Reach.entry next_width Fixed.next Reach.advance Shape.exit_iff sample_fit
sample_facts Guard.width Guard.realize Guard.necessary probe_arm Reach.leaf Reach.steps
Shape.necessary Shape.iff_safe run_put run_site_of replay_fn Guard.run_ok Shape.test_ok
Shape.branch_ok Layer.seed_le Shape.schedule_length Shape.within Shape.untouched multiply
accumulate_ok budget_le Shape.levels_ok Shape.complete Shape.correct Shape.Correct.initial
Controls.reread Controls.mixed_results Controls.impossible_arm Controls.skipped_reads
Controls.overflow matches_iff sufficient_release decoded_execution Execution.postconditions
Execution.untouched Execution.initial released refused""".split()]
CHECKED += ["Interleave." + name for name in """
index_mono product_le Controls.sum_source Cut.extra_iff Cut.body_scaled Cut.key_eq
PairReach.left PairReach.scale index_bound add_ok Controls.checked_sum Controls.sum_run
mem_cuts cuts_nodup Shape.post_roots fits_mono Connected.site Connected.helper bounded put_body
projected connected Controls.indices Controls.traversal Controls.shadows Code.next_site
Code.order Shape.exit_order Shape.order Connected.order Code.writes_eq Connected.cuts_eq
entry_iff Cut.lengths Code.lengths Cut.sub_ok Cut.product_ok Code.sufficient first_ready
first_reach Reach.after Inputs.seed_eq seed_small Cut.init_ok Reach.cut Reach.sub product_eq
Reach.body entry_bound product_bound Code.necessary Code.exit_reach Shape.exit_iff
Shape.iff_safe run_put run_site_of replay_fn Code.Free.of_empty Code.Free.keep mem_rounds
rounds_length Code.attempts_length Shape.schedule_length seed_mono Code.within Shape.within
Code.attempted Shape.untouched countdown_ok start_ok Params.keep scale_ok Code.run_ok
Shape.correct Shape.Correct.initial Controls.indices_and_draws Controls.nested_run
Controls.checked_scale matches_iff decoded_execution Execution.postconditions
Execution.untouched Execution.initial released refused""".split()]
CHECKED += ["SignedScale." + name for name in """
Shape.input_bounds Shape.corners_safe projected signed_literals matches_unique append cons one
checks_iff valid_append conditions word_iff bind_iff inv_iff exit_iff entry_iff cut_iff
scaled_iff added_iff body_iff Shape.at_cut Shape.sufficient probe_cut Shape.necessary
Shape.valid_iff body_ok countdown_ok Shape.correct matches_iff checked released refused
Controls.results Controls.overflow""".split()]
CHECKED += ["Dispatch." + name for name in """
mem_cuts cuts_nodup Shape.post_roots fits_mono Connected.site Connected.helper bounded put_body
independent projected connected Controls.guard_scopes Controls.guarded_load Code.next_site
Code.order Shape.exit_order Shape.order Connected.order Code.writes_eq Connected.cuts_eq
entry_iff Cut.lengths Code.lengths Cut.sub_ok load_valid Code.sufficient first_ready dye_small
dye_cmp Painted.lengths cells_at Skip.seq single_skip sample_ok fork_skip Inputs.seed_eq
seed_small Cut.init_ok Cut.width Cut.model skip_assoc Code.skip first_reach Flexible.one
Flexible.after Flexible.body Flexible.arm guard_bound entry_bound Code.necessary Shape.exit_iff
Shape.sufficient Shape.iff_safe run_put run_site_of replay_fn Code.Free.of_empty Code.Free.keep
seed_mono Code.within Shape.within Code.attempted Shape.untouched countdown_ok start_ok test_ok
Params.keep Code.run_ok Shape.correct Shape.Correct.initial Controls.branch_paths
Controls.nested_run Controls.checked_load matches_iff decoded_execution Execution.postconditions
Execution.untouched Execution.initial released refused""".split()]
CHECKED += ["SignedSlice." + name for name in """
span Shape.corners_safe projected literals matches_unique eval_literal signed_iff entry_iff
bind_iff cast_iff scaled_iff low_iff high_iff first_iff both_iff ready_iff write_iff conditions
helper_iff Shape.necessary splice_first Shape.checked_ends Shape.writeback Shape.sufficient
Shape.valid_iff cast_ok prepare_ok call_ok Shape.correct matches_iff checked released refused
Controls.contents Controls.faults""".split()]
CHECKED += ["Blend." + name for name in """
mem_cuts cuts_nodup Shape.post_roots fits_mono Band.eval allows_of Seen.after allows_ok
allows_iff Controls.thresholds Connected.site Connected.helper step_iff bounded put_body
projected connected Controls.checked_index Controls.correlated_load Code.next_site Code.order
Shape.exit_order Shape.order Connected.order Code.writes_eq Connected.cuts_eq entry_info
Code.lengths known_nil Known.after step_root Code.stable observe
Band.mem_points Covers.retain_both Covers.branch Code.Accept.path Shape.Safe.guarded
ReadPath.disjoint ReadPath.sound Controls.read_nested Controls.read_rejected Code.keeps_of_off
Code.off_high Cells.join Code.preserves Code.kept Seen.shared Stable.visit Stable.seen
single_has Code.Path.live Code.run_live
splice_get joined_get Cells.after outside_iff Cells.call Cells.observe Cut.limits Cut.product_eq
Cut.sum_eq Cut.total_eq Cut.descend first_ready Cut.decrement Cut.valid Code.sufficient
Shape.Guarded.sufficient Shape.sufficient Band.of_limits Band.fits_iff Cut.checked_probe Cut.fits_of_rows
Shape.first_probe Shape.factor_ordered Shape.leading_fits run_put run_site_of replay_fn
toSigned multiply add prepare_ok Code.Free.of_empty Code.Free.keep seed_mono Seen.empty
Seen.extend Code.attempted Seen.after_call Seen.after_loop Seen.after_branch Code.within
absolute Seen.across Seen.visit tour_preserved Shape.Guarded.within Shape.Guarded.correct
Shape.within Shape.untouched countdown_ok start_ok Params.keep Code.run_ok Shape.correct
Shape.Correct.initial Controls.correlated Controls.signed_paths Controls.signed_run
Controls.cast_faults checked leading_step decoded_execution Execution.postconditions
Execution.untouched Execution.initial released invalid refused
guarded_checked guarded_execution guarded_released
keep_roots pin_roots Code.apart_of_separate Code.necessary Shape.exit_iff Shape.iff_apart
Shape.guarded_iff_apart Shape.iff_safe execution_of_apart execution_of_valid released_of_valid
Controls.nested_valid Controls.nested_rejected Controls.separation Controls.separate_addresses
Controls.address_converse Controls.address_paths
Shape.correct_of_valid Shape.posts_of_valid""".split()]
CHECKED += ["Blend.Actual." + name for name in """
Space.empty Space.map Space.fill Space.pad arrays_at bytes_ok recorded_array Recorded.lengths
Plan.seq Reach.after grant Reach.call arg_ok splice_set reply_ok pair_length pair_ok changed_legal
restored reply_facts Plan.call Reach.guard_bound sample Reach.arm Plan.fork Plan.assoc init_ok
Reach.entry_bound arrive Plan.exit Reach.step Reach.fits Reach.descend within_append visits derive
entry_ok first full""".split()]
CHECKED += ["Blend.Nested." + name for name in """
image_get image_ok Painted.lengths cells_at Agree.keep Agree.observe Agree.set coeff_ok start_ok
entry Skip.seq single_skip Inputs.seed_eq seed_small init_ok width model exit_skip sample_ok grows
pad fork_skip skip_assoc skip first Flexible.one Reach.after Flexible.after Flexible.arm guard_bound
Reach.cut Flexible.recolor Flexible.exit entry_bound Arrive.step Flexible.probe Both.fits Extended.finish
choose_lt extremum ordered point_mem Both.descend""".split()]
CHECKED += ["DualSlice." + name for name in """
enclosed Shape.corners_safe endpoints attained_extrema Shape.corners_iff projected Shape.single_bounded
entry_iff scaled_iff low_iff extended_iff high_iff first_iff both_iff ready_iff write_iff conditions
Shape.necessary Shape.ends Shape.checked_ends Shape.writeback Shape.sufficient Shape.valid_iff
calculate_ok Shape.correct matches_iff matches_corners checked released refused
Controls.contents Controls.faults""".split()]
CHECKED += ["DualMix." + name for name in """
helper_body projected entry_iff scaled_iff low_iff extended_iff high_iff first_iff both_iff arithmetic_iff
arithmetic_ok arg_iff bind_arg Shape.necessary Shape.room arg_valid precondition Shape.sufficient
Shape.valid_iff Shape.corners_iff checkRange_ok ranges_ok attempt_ok Shape.correct run_put replay_eq
matches_iff matches_safe Connected.order decoded_execution Execution.initial released refused
Controls.contents Controls.faults""".split()]
CHECKED += ["SplitMix." + name for name in """
helper_body projected endpoint_flow entry_iff casts_iff conversions_iff realize_casts outer_info
inner_info middle_at conversions_at Shape.control_valid arg_iff windows cast_words
Shape.conversions_valid Window.base_word Shape.sum_ok Window.room Shape.room arg_valid
precondition Shape.sufficient probe_casts probe_body bind_arg arg_necessary max_rows
Shape.necessary Shape.valid_iff Offsets.keep add_ok checkRange_ok ranges_ok values_fit
attempt_ok body_ok schedule_length within converted nested_ok Shape.correct run_put replay_eq
matches_iff Connected.order decoded_execution Execution.initial released refused
Controls.contents Controls.origins Controls.faults Controls.unreachable""".split()]
CHECKED += ["FrameLoop." + name for name in """
Shape.root_lt helper_body projected snapshot_flow entry_iff input_iff cut_iff head_iff from_init
cut_lengths checked_read old_read active frame_cell preserved checks_valid call_valid exit_valid
Shape.sufficient replicate_get uniform probe_entry old_bytes load_old probe_init probe_head probe_body
args_lay probe_fits reply_ok hit trial_ranges trial_restore trial_back trial_off Shape.necessary
Shape.valid_iff schedule_eq within untouched provenance stable_prefix complete Shape.correct
run_put replay_eq matches_iff Connected.order decoded_execution Execution.initial released refused
Controls.changes Controls.boundaries Controls.vacuous""".split()]
CHECKED += ["MultiFrame." + name for name in """
helper_body projected snapshot_flow entry_iff input_iff cut_iff head_iff state from_init
from_reset from_down down_lengths body_iff sum_bounds checked_read old_snap frame_cell preserved
max_bound sums_valid call_valid declarations_valid cut_valid frames_valid outside_valid
inside_valid exit_valid Shape.sufficient zero probe_entry old_left old_right probe_init
probe_outer probe_reset probe_down probe_body args_lay probe_fits trial_ranges trial_restore
trial_back trial_off apart_of_all room_of_valid posts_of_valid Shape.necessary Shape.valid_iff
schedule_length reached step_ok nested_ok positions within untouched provenance stable_prefix
post_of_eq Shape.correct run_put replay_eq matches_iff Connected.order decoded_execution
Execution.initial released refused Controls.changes Controls.boundaries Controls.cuts""".split()]
CHECKED += ["SignedTree." + name for name in """
quotient_word remainder_word Typed.next divide remainder claim_iff Division.domain_fault_iff
Division.truncation Division.faults Division.contents Division.single_fault Division.compute_iff
Division.prepare_iff quotient_bounds remainder_bounds
subtract single slot_before compute_ok indices_ok run_ok helper_body parsed projected ref_slot
operation_source conversion_source endpoint_flow fits_iff ranges_iff
require pair_valid ranges_valid granted arg_bound arg_room ranges_necessary value_eq Known.next
Indices.next casts_valid ops_valid casts_necessary ops_necessary entry_iff initial_lengths next_lengths
cut_valid next_count nest_valid Shape.sufficient initial step Prefix.extend nest_necessary
Shape.necessary Shape.valid_iff choice_mem choice_cover mem_interval computed_eq Shape.point_congr
Shape.finite_iff Shape.layout_bounds Slots.keep checkRange_ok ranges_ok Shape.owners attempt_ok body_ok
Context.begin Context.endCounts seed_le Context.descend visits_length schedule_length visits_source
within Inputs.keep ActiveCounters.push execute_ok Shape.correct cast_order op_order nest_order
Connected.order run_put replay_eq matches_iff matches_finite decoded_execution Execution.initial
released refused stable_cells Controls.valid Controls.contents Controls.origins Controls.stable
Controls.faults""".split()]
CHECKED += """LoopCells.unwritten LoopCells.stable Blend.Code.framed Blend.stable_of_valid
LoopCells.Controls.nested_frames""".split()
CHECKED += ["WideMix." + name for name in """
Shape.room Shape.stop_small checked decoded_ranges projected helper_valid valid_iff prefix_iff
alias_iff Shape.sufficient Shape.index Shape.length Shape.alias_values Shape.begin_probe Shape.probed
Shape.necessary Shape.valid_iff ranges_ok saved saved_state CheckedAt.saved separated plan_ok
stable_plan view_read prepare_ok copies_ok run_put restore_all finish_ok Shape.views_ok donor_ok
invoke_ok checked_slot origin Shape.correct matches_iff Connected.order Matches.count
decoded_execution released refused""".split()]
CHECKED += ["ScatterMix." + name for name in """
saved Layout.saved_state CheckedAt.saved separated plan_ok stable_plan view_read prepare_ok
Layout.view_preserved restore_all finish_ok distinct_effect Layout.views_ok Layout.donor_ok
invoke_ok checked_slot pair_iff Shape.bound Shape.layout checked decoded_ranges projected
entry_iff prefix_iff alias_iff sep_iff valid_iff Shape.within Shape.sufficient Shape.index
Shape.length Shape.alias_values Shape.begin_probe Shape.probed Shape.necessary Shape.valid_iff
effect_off effect_hit origin ranges_ok Shape.correct matches_iff Connected.order Matches.count
decoded_execution released refused""".split()]
CHECKED += ["Loans." + name for name in """
Focus.here Focus.field Focus.deref Focus.element Focus.view_at Focus.read_at Focus.write_at
Focus.fork Focus.elements Fork.symm Fork.field Fork.element Fork.deref Fork.read_pair
Fork.restore_left Fork.restore_pair Fork.readback two_fields restore_pair snapshot_two
snapshot_pair snapshot_fields Focus.variant Focus.vector Range.slice_length Range.apart_iff
allowed_all_iff read_range snapshot_ranges restore_firsts
index_ne_array index_preserved snapshot_one read_element snapshot_element restore_element
element_readback elements_apart snapshot_elements restore_elements Range.read_slice
snapshot_range restore_range Range.inside Range.outside Range.slice_one snapshot_singleton
restore_singleton Range.put_first restore_first Range.slice_eq range_readback ranges_readback
element_range_apart snapshot_mixed restore_append Range.put_set restore_mixed
DynamicControls.separation DynamicControls.replacement
runLoan_ok putElement_ok putFirst_ok
elementStep_ok windowStep_ok""".split()]
CHECKED += ["Loans.Dynamic." + name for name in """
assign_preserves restore_preserves resume_preserves sited_site Trail.run Free.split
Trail.preserves run_iff run_frame Example.growing""".split()]
CHECKED += ["Dynamic." + name for name in """
bounded projected Controls.provenance Controls.countdown Controls.limits
valid_append helper_iff Site.slots Site.part_length Site.sufficient Site.necessary
input_iff entry_iff init_iff root_iff cut_iff loop_iff test_iff recur_iff loop_checks rec_checks
Mode.Covers.access branch_ok loop_ok recur_ok branch_needed loop_needed recur_needed
Shape.iff_safe cmp_lt cmp_gt decrement init_copy update_copy painted_exact Live.written
Stable.trans flagAt_ok applyAt_ok pass_ok resume_ok guarded_ok rounds_ok descent_ok
Shape.execute matches_iff released refused""".split()]
CHECKED += ["Projection." + name for name in """
bounded projected Controls.siblings Controls.provenance Controls.limits Inventory.printed
bad_binders valid_cons valid_nil holds_cons holds_nil word_iff Fields.iff_safe
elements_iff slice_iff array_iff holds_ends holds_append Ranges.iff_checks
Endpoints.length splice_size Ranges.Final.length Ranges.sufficient zero_bytes
Ranges.example_init Ranges.example_final singleton_byte Ranges.necessary Ranges.iff_safe Shape.iff_safe
Fields.execute Ranges.put_ok Ranges.windows_ok Ranges.execute
Controls.reverse_windows Controls.nested Matches.unique matches_iff released refused""".split()]
CHECKED += """Bridge.Emit.cutBy_sound Bridge.Emit.cutBy_scope Bridge.Emit.cutBy_raised
Bridge.Local.of_entries Bridge.Local.Triple.mono Bridge.Local.Triple.mono_run
Bridge.Local.seq Bridge.Local.branch Bridge.Local.guarded Bridge.Local.choose Bridge.Local.brk
Bridge.Local.cont Bridge.Local.loop Bridge.Local.primitive""".split()
CHECKED += ["Owned." + name for name in """
modes length_eq edit_iff edit_ok edit_exists exclusive unique restored preserved result
writeback_edit unchanged_edit writeback unchanged decode_mut decode_shared disjoint
suspended available prepare_iff transfer""".split()]
CHECKED += ["Mutable." + name for name in """
Frame.write Frame.resume coverage item_at entry externals procedure call_bound acyclic projected
earlier_call recursive_call Controls.forward Controls.branches Controls.loops Controls.recursion
Controls.names Controls.returns Controls.jumps Edge.forward Edge.widen
Controls.loans Controls.snapshots Controls.stores comparison_sound
Vars.stable Bound.mono Vars.paired Bound.paired Context.vars Context.advance Context.word enabled_wp
put_sound binary_sound assertion_sound StoreControls.illegal StoreControls.overflow StoreControls.current
Fresh.trans expose_sound renew_all outputs_ready link_value targets_live targets_frame
current_vars current_bound effects_sound each_of_map equations_sound
targets_mem target_slots call_order call_effect summarize_sound after_sound call_sound
CallControls.changed CallControls.lost_snapshot CallControls.malformed
emit_sound total leaf_sound arm_shape arm_real arm_controls branch_sound
left_frame right_frame guard_context touched_controls loop_sound stop_sound resume_sound
single_sound sequence_sound run_sound
finish_sound block_sound Matches.unique procedure_goals verified all_entries
correct released decoded loan_return""".split()]
CHECKED += ["Bridge.Extended." + name for name in """
self_prior self_scoped self_descent self_triple Descent.transport forward lift_output
combine_info combine_ready combine_real branch_sound
exit_raised exit_scope exit_sound checked_back fall_prior fall_descent
stop_sound resume_sound local_mem outer_mem round_sound iteration_sound compile_sound
call_chain acyclic allowed_proc Matches.unique procedure_goals verified correct released decoded
RecursionControls.second_formal RecursionControls.unchanged RecursionControls.bad_precondition
RecursionControls.negative_last_step RecursionControls.reject_negative_start
RecursionControls.reject_bad_ranks BranchControls.one_sided BranchControls.no_survivors
exit_collision_control CompileControls.both_return CompileControls.reject_bad_calls
CompileControls.stopped_head CompileControls.reject_bad_flow""".split()]
CONTROLS = """Production.commuted_correct Production.repeated_wrong Production.weakened_wrong
Straight.changed_refused Straight.changed_false""".split() + AUDIT["flow_controls"] + AUDIT["accumulator_controls"]
CONTROLS_FAMILIES = len(CONTROLS)
GENERATED = []
GENERATED_FAMILIES = len(GENERATED)


def replay(directory, name):
    sys.stdout.write(f"Checking {name}\n")
    sys.stdout.flush()
    env = dict(os.environ, LEAN_PATH=str(directory))
    file = name.replace(".", "/")
    flags = ["-DwarningAsError=true", "-s", "131072", "-j", "2"]
    if name not in SUPPORT:
        flags.append("-DautoImplicit=false")
    subprocess.run(["lean", *flags, "-o", file + ".olean", file + ".lean"],
                   cwd=directory, env=env, check=True)
    subprocess.run(["leanchecker", name], cwd=directory, env=env, check=True)


def corpus(directory):
    """Run the schema on the eight digest-pinned compiler goldens in the Lean VM."""
    root = production.ROOT / "crates/makoto-core/tests/golden"
    pins = [line.split() for line in (root / "digests.txt").read_text(encoding="utf-8").splitlines()]
    if [name for name, _ in pins] != "codec divrem fill ledger mask norito search transfer".split():
        raise ValueError("unexpected Core golden inventory")
    paths = []
    for name, digest in pins:
        path = name + ".core.json"
        raw = (root / path).read_bytes().rstrip(b"\r\n")
        if production.tagged("core", raw) != digest or production.canonical(json.loads(raw)) != raw:
            raise ValueError(f"unexpected Core golden bytes for {name}")
        (directory / path).write_bytes(raw)
        paths.append(path)
    shutil.copyfile(HERE / "SchemaCorpus.lean", directory / "SchemaCorpus.lean")
    subprocess.run(["lean", "-DautoImplicit=false", "-DwarningAsError=true", "-s", "131072",
                    "--run", "SchemaCorpus.lean", *paths],
                   cwd=directory, env=dict(os.environ, LEAN_PATH=str(directory)), check=True)


def replay_group(directory, modules, jobs):
    """Schedule only imports in this batch. Lean resolves and checks every import."""
    if jobs == 1:
        for name in modules:
            replay(directory, name)
        return
    graph = TopologicalSorter()
    names = set(modules)
    if len(names) != len(modules):
        raise ValueError("duplicate S1 module")
    for name in modules:
        path = directory / (name.replace(".", "/") + ".lean")
        imports = re.findall(r"^import (\S+)", path.read_text(encoding="utf-8"), re.M)
        graph.add(name, *(dep for dep in imports if dep in names))
    graph.prepare()
    running = {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        try:
            while graph.is_active():
                for name in graph.get_ready():
                    running[pool.submit(replay, directory, name)] = name
                done, _ = wait(running, return_when=FIRST_COMPLETED)
                for future in done:
                    future.result()
                    graph.done(running.pop(future))
        finally:
            # A refused module must not wait for the queued ones.
            for future in running:
                future.cancel()


def prepare(directory, support, modules, jobs):
    for name in support:
        destination = directory / (name.replace(".", "/") + ".lean")
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(SUPPORT[name], destination)
    for name in modules:
        shutil.copyfile(HERE / f"{name}.lean", directory / f"{name}.lean")
    replay_group(directory, [*support, *modules], jobs)


def audit(directory, imports, names):
    # Start in a fresh elaboration context. Follow the transitive closure of
    # every conclusion into the observation and the imported definitions.
    source = "".join(f"import {module}\n" for module in imports)
    source += "".join(f"run_cmd checkNativeProofAxioms ``Makoto.S1.{name}\n" for name in names)
    (directory / "Audit.lean").write_text(source, encoding="utf-8")
    replay(directory, "Audit")
    print(f"Replayed all modules and audited the assumptions of {len(names)} conclusions.")


def with_families(items, position, key, kamotsu=None):
    # Interleave the independent audits at their original positions.
    plans = production.plans(kamotsu)
    extra = []
    for family in ("Extended", "Tuple", "Mutable", "Control", "Projection", "Linear", "Dynamic"):
        extra.extend(production.render_plan(family, kamotsu)[key])
    for family, plan in plans.items():
        if family == "Interleave":
            extra.extend(production.render_plan("SignedScale", kamotsu)[key])
        if family == "Dispatch":
            extra.extend(production.render_plan("SignedSlice", kamotsu)[key])
        if family == "DualMix":
            extra.extend(production.render_plan("DualSlice", kamotsu)[key])
        if family == "FrameLoop":
            if key == "NAMES":
                extra.extend(AUDIT["drop_names"])
            if key in ("NAMES", "CONTROLS"):
                extra.extend(AUDIT["heap_" + key.lower()])
        extra.extend(plan[key])
    return items[:position] + extra + items[position:]


def reserve_storage(directory, args):
    request = dict(model=AUDIT, reservation=production.flow_fixture("Reservation"),
                   support=list(SUPPORT))
    steps = production.render_run(directory, args.kamotsu, "--reserve-plan", production.canonical(request))
    plan = {k: [] for k in ("support", "modules", "owners", "imports", "claims")}
    for line in steps.decode().splitlines():
        key, name = line.split()
        plan[key].append(name)
    # Use qualified support names for this proof closure only.
    added = {}
    for name in plan["support"]:
        if name not in SUPPORT:
            added[name] = HERE.parent / "NativeProof" / (name.removeprefix("audit.NativeProof.") + ".lean")
    SUPPORT.update(added)
    try:
        prepare(directory, plan["support"], plan["modules"], args.jobs)
        production.standalone_heap(directory, args.release, args.kamotsu)
        calls = directory / "HeapCalls.lean"
        extended = production.render_run(directory, args.kamotsu, "--reserve-site",
                                         calls.read_bytes(), (HERE / "ReserveSite.lean.inc").read_bytes())
        calls.write_bytes(extended)
        replay(directory, "HeapCalls")
        prepare(directory, [], plan["owners"], 1)
        audit(directory, plan["imports"], plan["claims"])
    finally:
        for name in added:
            del SUPPORT[name]


def check(directory, args):
    if args.task_rights:
        plan, files = production.worker_inputs(directory, args.release, args.kamotsu)
        prepare(directory, plan["support"], plan["modules"], args.jobs)
        for module, text in files:
            (directory / f"{module}.lean").write_bytes(text)
            replay(directory, module)
        audit(directory, ["AxiomCheck", "TaskControls", "TaskVariants"], plan["targets"])
        return
    if args.reserve_storage:
        reserve_storage(directory, args)
        return
    if args.heap_only:
        deps = ["Control", "Rules", "Soundness", "Heap", "Allocations", "SchemaSyntax", "Schema"]
        prepare(directory, SUPPORT, deps + AUDIT["heap_modules"], args.jobs)
        production.standalone_heap(directory, args.release, args.kamotsu)
        replay(directory, "HeapCalls")
        audit(directory, ["AxiomCheck", "HeapCalls"], AUDIT["heap_names"] + AUDIT["heap_controls"])
        return
    if args.drops_only:
        deps = ["Control", "Rules", "Soundness", "Words", "Values", "Loans", "ProjectedFields"]
        prepare(directory, ["Makoto.Prelude", "AxiomCheck"], deps + AUDIT["drop_modules"], args.jobs)
        production.drop_cases(directory, args.release, args.kamotsu)
        replay(directory, "DropMatrix")
        audit(directory, ["AxiomCheck", "DropRounds", "DropFrames", "DropLinear"], AUDIT["drop_names"])
        return
    names = with_families(CHECKED, CHECKED_FAMILIES, "NAMES", args.kamotsu)
    if args.controls:
        names += with_families(CONTROLS, CONTROLS_FAMILIES, "CONTROLS", args.kamotsu)
    generated = with_families(GENERATED, GENERATED_FAMILIES, "MODULES", args.kamotsu)
    modules = [*SUPPORT, *MODULES, *generated]
    if len(modules) != len(set(modules)) or len(names) != len(set(names)):
        raise ValueError("duplicate S1 module or conclusion")
    prepare(directory, SUPPORT, MODULES, args.jobs)
    corpus(directory)
    if args.controls:
        production.loan_cases(directory, args.kamotsu)
        replay(directory, "LoanMatrix")
        production.drop_cases(directory, args.release, args.kamotsu)
        replay(directory, "DropMatrix")
    production.generate(directory, args.release, args.controls, kamotsu=args.kamotsu)
    replay(directory, "HostTable")
    replay(directory, "HostObserved")
    replay(directory, "HeapCalls")
    replay(directory, "Observed")
    replay(directory, "ScalarObserved")
    replay(directory, "FlowObserved")
    replay(directory, "Accumulator")
    replay_group(directory, generated, args.jobs)
    if args.controls:
        replay(directory, "FlowControls")
    for name in (["Release", "Mutations"] if args.controls else ["Release"]):
        shutil.copyfile(HERE / f"{name}.lean", directory / f"{name}.lean")
        replay(directory, name)

    imports = ["AxiomCheck", "Examples", "Cuts", "Expressions", "Ghost", "Switch", "Spawn",
               "Allocations", "Loans", "Locks", "Environment", "HostTable", "HeapCalls", "Sync",
               "HostObserved", "HostSignatureCases", "GateReleased", "GateControls", "GateLoop",
               "Binders", "Masks", "ScalarObserved", "Accumulator",
               "ProjectionControls", "DynamicPairs", "DynamicFrame",
               "WindowControls", "MixedTrace", "BlendActualRelease", "BlendReadProof", "SplitMixControls",
               "FrameLoopControls", "MultiFrameControls", "SignedTreeRunControls",
               "SignedTreeDivisionControls", "SignedTreeIntervals", "WideMixRelease", "ScatterMixRelease",
               "WovenRelease", "DropRounds", "DropFrames", "DropLinear", *generated,
               "FlowControls" if args.controls else "FlowObserved",
               "Mutations" if args.controls else "Release"]
    audit(directory, imports, names)


def inventory(controls, kamotsu):
    env = os.environ.copy()
    if kamotsu is not None:
        env["KAMOTSU"] = str(kamotsu)
    subprocess.run([HERE / "inventory.sh", *(["--controls"] if controls else [])], check=True, env=env)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--release", action="store_true", help="build the Rust observer in release mode")
    parser.add_argument("--controls", action="store_true", help="check changed programs and inventories")
    parser.add_argument("--jobs", type=int,
                        help="maximum concurrent Lean and leanchecker pairs for independent modules "
                             "(default 2, or 1 for tasks and storage)")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--drops-only", action="store_true", help="run the field drop proofs and Core validator matrix only")
    mode.add_argument("--task-rights", action="store_true",
                      help="check ownership, progress, bounded worker termination and source controls")
    mode.add_argument("--reserve-storage", action="store_true",
                      help="reobserve vector reservation and replay storage and owner proofs")
    mode.add_argument("--heap-only", action="store_true", help="run heap contract proofs and their production controls")
    parser.add_argument("--kamotsu", type=Path, help="also verify and reproduce a native release")
    args = parser.parse_args()
    if args.jobs is None:
        args.jobs = 1 if args.reserve_storage or args.task_rights else 2
    if args.jobs < 1 or (not args.task_rights and args.jobs > 5):
        parser.error("jobs must be positive" if args.task_rights else "jobs must be in 1..5")
    if (args.reserve_storage or args.task_rights) and args.controls:
        parser.error("storage and task checks include their own controls")
    if args.drops_only and (args.kamotsu or args.controls):
        parser.error("--drops-only runs its own validator controls and does not produce releases")
    if args.kamotsu:
        args.kamotsu = args.kamotsu.resolve(strict=True)
        os.environ.setdefault("KAMOTSU", str(args.kamotsu))
    version = (LEAN / "lean-toolchain").read_text().strip().split(":v")[-1]
    actual = subprocess.check_output(["lean", "--version"], text=True)
    if not actual.startswith(f"Lean (version {version},"):
        raise SystemExit(f"expected Lean {version}, found {actual.strip()}")
    if not args.drops_only and not args.task_rights:
        inventory(args.controls or args.heap_only or args.reserve_storage, args.kamotsu)
    with tempfile.TemporaryDirectory(prefix="s1-replay-") as directory:
        check(Path(directory), args)


if __name__ == "__main__":
    main()
