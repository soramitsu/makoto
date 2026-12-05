import audit.NativeProof.Scheduler

namespace NativeProof.Scheduler
open Prefix Worklist SchedulerSource
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private def quiet : Hints := ⟨fun _ => false,fun _ _ => false,fun _ => false⟩
private def rowX : Row := Prefix.rowOf [0,1,0]
private def rowY : Row := Prefix.rowOf [0,0,1]
private def disjunction : Graph := [.atom rowX,.atom rowY,.binary .disj 0 1]
private def inputs := [(2,true)]
private def shapes : Answer → Option (List Nat)
  | .complete bs => some (bs.map List.length)
  | _ => none

/-- Normal forking records x first; its opposite case must also establish y. -/
theorem two_branches : shapes (beginRun disjunction inputs .disabled quiet 2 100) =
    some [1,2] := by decide

theorem ordered_rows : (match beginRun disjunction inputs .disabled quiet 2 100 with
    | .complete rows => rows.map (List.map (fun r => [r 0,r 1,r 2]))
    | _ => []) = [[[0,1,0]],[[-1,-1,0],[0,0,1]]] := by decide

theorem selected_emits_empty_prefix :
    shapes (beginRun disjunction inputs (.replay [1]) quiet 2 100) = some [0] := by decide

theorem initial_conflict_keeps_no_branch :
    shapes (beginRun [.literal false] [(0,true)] .disabled quiet 0 20) = some [] := by decide

theorem local_conflict_discards_only_case :
    shapes (beginRun [.atom rowX,.neg 0] [(1,true),(0,true)] .disabled quiet 2 40) =
      some [] := by decide

theorem stale_split_is_removed :
    (match choose disjunction quiet 2 {} {splits := [2]} []
      ⟨fun i => if i = 0 then some true else none,[]⟩ 0 with
     | .go .admin x => (x.cursors.map Cursor.splits, x.splitIndex)
     | _ => ([[2]],2)) = ([[]],0) := by decide

private def errorOf : Command g → Option Error
  | .reject why => some why | _ => none

private def emptyState : CaseState Nat := ⟨fun _ => none,[]⟩

theorem exact_step_boundary :
    errorOf (choose [.literal true] quiet 0 {steps := maxSteps} { gates := [0] } [] emptyState 0) =
    some .stepLimit := by decide

theorem exact_row_boundary :
    errorOf (choose [.atom rowX] quiet 2 {} {changed := [0]} []
      ⟨fun _ => some true,List.replicate maxRows (rowX,true)⟩ 0) = some .rowLimit := by decide

theorem exact_stack_boundary :
    errorOf (choose disjunction quiet 2 {} {splits := [2]} (List.replicate maxBranches {})
      emptyState 0) = some .stackLimit := by decide

theorem exact_output_boundary :
    errorOf (choose disjunction quiet 2 {} {ending := some .finished} [] emptyState maxBranches) =
    some .branchLimit := by decide

theorem signed_overflow_propagates :
    errorOf (choose [] quiet 1 {} {ending := some .difference} []
      ⟨fun _ => none,[(Prefix.rowOf [0,-(2^127)],false)]⟩ 0) = some .overflow := by decide

theorem wrong_split_kind_refuses :
    errorOf (choose [.atom rowX] quiet 2 {} {splits := [0]} [] emptyState 0) = some .invalid := by decide

private def observed (width : Nat) : Answer → Option (List (List (List Int)))
  | .complete bs => some (bs.map (List.map (fun r => (List.range (width+1)).map r)))
  | _ => none

/-- Compare against the actual Rust traversal matrices already regenerated
by prefix_source.py, including row order and a negative signed atom. -/
theorem compiled_finished :
    observed 2 (beginRun [.atom (rowOf [3,2,-3]),.atom (rowOf [-4,1,2])] [(0,false),(1,true)]
      .disabled quiet 2 60) = some finishedRows := by decide

theorem compiled_selected :
    observed 2 (beginRun (disjunction ++ [.atom (rowOf [2,0,1])]) [(2,true),(3,true)]
      (.replay [1]) quiet 2 60) = some selectedRows := by decide

theorem compiled_empty_selection :
    observed 2 (beginRun disjunction inputs (.replay [1]) quiet 2 60) = some emptyCutRows := by decide

theorem compiled_opposite :
    observed 1 (beginRun [.atom (rowOf [0,1]),.atom (rowOf [-1,-1])] [(0,true),(1,true)]
      .disabled {quiet with opposite := fun ms => ms.length == 2} 1 60) = some oppositeRows := by decide

theorem compiled_difference :
    let graph : Graph := [.atom (rowOf [0,1,-1,0,0,0]),.atom (rowOf [0,0,1,-1,0,0]),
      .atom (rowOf [-1,-1,0,1,0,0]),.atom (rowOf [0,0,0,0,1,0]),
      .atom (rowOf [0,0,0,0,0,1]),.binary .disj 3 4]
    observed 5 (beginRun graph [(5,true),(0,true),(1,true),(2,true)] .disabled
      {quiet with difference := fun index _ => index == 1} 5 100) = some differenceRows := by decide

end NativeProof.Scheduler
