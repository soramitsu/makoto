import PayloadCleanup
import PayloadReplay

/-!
The recorded payload serials come from the C harness. Replay the
original byte-level calls and show that stopping after any prefix
and closing the returned table yields exactly that prefix's list.
-/
namespace NativeProof.PayloadObserved
open PayloadCleanup (start close cleared)
open PayloadHistory (run Steps Replies releases replies)
open PayloadRead (inventory)
open PayloadPool (names)
open PayloadCall (State)
open PayloadFixture (bank supply)
open PayloadInput (pending Ready)
open PayloadReplay (recorded observe cleanup)
open TableReplay (inputs reports Input)
open GrowHeap (Heap)

def empty : Heap := fun _ => none

private theorem keys : ∀ x ∈ inputs, HistoryTable.keyOK x.key := by
  unfold HistoryTable.keyOK
  decide +kernel

private theorem clear_all : cleared bank (pending supply 0 inputs) = empty := by
  funext p
  unfold cleared empty
  split
  · rfl
  · exact PayloadFixture.outside p (by assumption)

theorem full :
    ∃ last steps,
      run supply 0 (start empty bank) inputs = some (last, steps, replies reports) ∧
      observe steps = recorded ∧
      close last = some (empty, empty, inventory last.blocks) ∧
      (names (releases steps ++ inventory last.blocks)).Perm (names (pending supply 0 inputs)) ∧
      (names (releases steps ++ inventory last.blocks)).Nodup ∧
      last.pool = cleared bank (releases steps) := by
  obtain ⟨last, steps, rs, ran, replay, predicted, closed, perm, unique⟩ :=
    PayloadCleanup.from_empty bank supply inputs keys 0 empty (fun _ _ => rfl)
      PayloadFixture.ready PayloadFixture.unique
  have eq : rs = reports := Option.some.inj (replay.symm.trans TableReplay.confirmed)
  subst rs
  rw [clear_all] at closed
  refine ⟨last, steps, ran, ?_, closed, perm, unique⟩
  have exactLog := PayloadReplay.confirmed
  rw [predicted, Option.map_some, Option.some.injEq] at exactLog
  exact exactLog

private theorem take_ready {xs : List Input} {n : Nat} (ok : Ready bank supply n xs) (k : Nat) :
    Ready bank supply n (xs.take k) ∧
    ∃ rest, pending supply n xs = pending supply n (xs.take k) ++ rest := by
  induction xs generalizing n k with
  | nil => rw [List.take_nil]; exact ⟨ok, [], rfl⟩
  | cons x xs ih =>
    cases k with
    | zero => exact ⟨trivial, _, rfl⟩
    | succ k =>
      obtain ⟨tail, rest, split⟩ := ih ok.2.2 k
      refine ⟨⟨ok.1, ok.2.1, tail⟩, rest, ?_⟩
      rw [List.take_succ_cons, pending, pending, split, List.append_assoc]

private theorem at_cut {xs : List Input} {n : Nat} {s last mid : State}
    {steps pre : Steps} {out ans : Replies}
    (ran : run supply n s xs = some (last, steps, out)) (k : Nat) (h : k ≤ xs.length)
    (part : run supply n s (xs.take k) = some (mid, pre, ans)) :
    (names (inventory s.blocks) :: steps.map (fun step => cleanup step.1))[k]? =
      some (names (inventory mid.blocks)) := by
  induction k generalizing n s xs steps pre out ans with
  | zero =>
    rw [List.take_zero, run] at part
    cases Option.some.inj part
    rfl
  | succ k ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ran
      obtain ⟨⟨next, log, old⟩, first, ⟨endState, tail, rest⟩, fullRun, eq⟩ := ran
      simp only [Prod.mk.injEq] at eq
      obtain ⟨rfl, rfl, rfl⟩ := eq
      rw [List.take_succ_cons] at part
      simp only [run, first, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at part
      obtain ⟨⟨target, short, vals⟩, cut, eq⟩ := part
      simp only [Prod.mk.injEq] at eq
      obtain ⟨rfl, rfl, rfl⟩ := eq
      exact ih fullRun (Nat.le_of_succ_le_succ h) cut

theorem every (k : Nat) (h : k ≤ inputs.length) :
    ∃ mid pre rs,
      run supply 0 (start empty bank) (inputs.take k) = some (mid, pre, replies rs) ∧
      TableReplay.replay HistoryTable.initial (inputs.take k) = some rs ∧
      close mid = some (empty, cleared bank (pending supply 0 (inputs.take k)), inventory mid.blocks) ∧
      recorded.payload_cleanup[k]? = some (names (inventory mid.blocks)) ∧
      (names (releases pre ++ inventory mid.blocks)).Perm (names (pending supply 0 (inputs.take k))) ∧
      (names (releases pre ++ inventory mid.blocks)).Nodup := by
  obtain ⟨ok, rest, split⟩ := take_ready PayloadFixture.ready k
  have distinct := PayloadFixture.unique
  rw [split, names, List.filterMap_append, List.nodup_append] at distinct
  obtain ⟨mid, pre, rs, part, replay, _, closed, perm, unique, _⟩ :=
    PayloadCleanup.from_empty bank supply (inputs.take k)
      (fun x hx => keys x (List.mem_of_mem_take hx)) 0 empty (fun _ _ => rfl) ok distinct.1
  obtain ⟨last, steps, ran, seen, _⟩ := full
  refine ⟨mid, pre, rs, part, replay, closed, ?_, perm, unique⟩
  rw [← seen]
  have cut := at_cut ran k h part
  have initial : names (inventory (start empty bank).blocks) = [] := by decide +kernel
  rw [initial] at cut
  exact cut

theorem totals :
    recorded.calls.length = 35 ∧
    (recorded.calls.flatMap (fun c => c.inside)).length = 21 ∧
    (recorded.calls.flatMap (fun c => c.caller)).length = 22 ∧
    (recorded.calls.filterMap (fun c => c.previous)).length = 16 ∧
    (recorded.calls.filter (fun c => c.previous == some 0)).length = 6 ∧
    recorded.payload_cleanup.length = 36 ∧
    recorded.payload_cleanup.flatten.length = 229 ∧
    recorded.payload_cleanup[35]? = some [] := by decide +kernel

-- There is nothing left for a last field callback to release. The
-- table itself still has four bucket allocations before destruction.
theorem exhausted :
    ∃ last steps,
      run supply 0 (start empty bank) inputs = some (last, steps, replies reports) ∧
      observe steps = recorded ∧ last.pool = empty ∧
      (names (releases steps)).Perm (names (pending supply 0 inputs)) ∧
      (names (releases steps)).Nodup := by
  obtain ⟨last, steps, ran, seen, _, perm, distinct, pool⟩ := full
  have part := ran
  rw [← List.take_length (l := inputs)] at part
  have atEnd := at_cut ran inputs.length (Nat.le_refl _) part
  have initial : names (inventory (start empty bank).blocks) = [] := by decide +kernel
  rw [initial] at atEnd
  change (observe steps).payload_cleanup[inputs.length]? = some (names (inventory last.blocks)) at atEnd
  rw [seen, show inputs.length = 35 by decide +kernel, totals.2.2.2.2.2.2.2] at atEnd
  have gone := (Option.some.inj atEnd).symm
  have only : names (releases steps ++ inventory last.blocks) = names (releases steps) := by
    unfold names at gone ⊢
    rw [List.filterMap_append, gone, List.append_nil]
  rw [only] at perm distinct
  refine ⟨last, steps, ran, seen, ?_, perm, distinct⟩
  rw [pool, ← clear_all]
  funext p
  by_cases hit : p ∈ names (releases steps)
  · rw [cleared, if_pos hit, cleared, if_pos (perm.mem_iff.mp hit)]
  · rw [cleared, if_neg hit, cleared, if_neg (fun hp => hit (perm.mem_iff.mpr hp))]

run_cmd do
  checkNativeProofAxioms ``full
  checkNativeProofAxioms ``every
  checkNativeProofAxioms ``totals
  checkNativeProofAxioms ``exhausted

end NativeProof.PayloadObserved
