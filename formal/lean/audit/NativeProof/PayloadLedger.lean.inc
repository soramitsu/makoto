import PayloadReplay

/-!
Both bucket and payload allocations use the same serial counter in
the C observer. Reconstruct every mixed cleanup from bucket IDs and
live descriptor pairs. Count all frees up to each stopping point plus
its own cleanup, without counting the cleanups of earlier runs.
-/
namespace NativeProof.PayloadLedger
open ObservedHistory (Four index)
open PayloadFixture (arguments Arguments)
open PayloadReplay (recorded Call)

structure Buffers where
  grant : Nat
  retired : List Nat
  storage : Four Nat

def buffers : List Buffers := [
  @buffers@]

def captured : List (List Nat) := [
  @mixed@]

def nonzero (ids : List Nat) := ids.filter (fun i => i != 0)

def mixed (c : Call) (b : Buffers) : List Nat :=
  (DropC.indices DropC.program).flatMap fun i =>
    let fields := (index c.buckets i).flatMap (fun e => [e.1, e.2])
    nonzero (fields ++ [index b.storage i])

def issued (a : Arguments) (b : Buffers) : List Nat :=
  nonzero [a.1.1, (a.2.getD (0, 0)).1, b.grant]

def released (c : Call) (b : Buffers) : List Nat :=
  b.retired ++ c.inside ++ c.caller

def grants := List.zipWith issued arguments buffers
def drops := List.zipWith released recorded.calls buffers

def owners (k : Nat) := (grants.take k).flatten
def frees (k : Nat) := (drops.take k).flatten ++ captured[k]?.getD []

theorem interleaving :
    arguments.length = 35 ∧ buffers.length = 35 ∧ recorded.calls.length = 35 ∧
    captured = [] :: List.zipWith mixed recorded.calls buffers ∧
    captured.length = 36 ∧ captured.flatten.length = 351 ∧
    captured[35]? = some [2, 28, 6, 8] := by decide +kernel

-- Each call may retire an older bucket or release discarded inputs.
-- The two effects never coincide on this schedule.
theorem phases :
    ∀ step ∈ recorded.calls.zip buffers,
      step.2.retired = [] ∨ step.1.inside = [] := by decide +kernel

theorem serials :
    grants.flatten = (List.range 50).map Nat.succ ∧
    (buffers.flatMap (fun b => b.retired)).length = 3 := by decide +kernel

private theorem checked :
    ∀ k ∈ List.range 36, (frees k).Perm (owners k) ∧ (owners k).Nodup := by decide +kernel

theorem every (k : Nat) (le : k ≤ 35) :
    ∃ cleanup, captured[k]? = some cleanup ∧
      ((drops.take k).flatten ++ cleanup).Perm (owners k) ∧
      ((drops.take k).flatten ++ cleanup).Nodup := by
  have valid : k < captured.length := by rw [interleaving.2.2.2.2.1]; omega
  obtain ⟨same, distinct⟩ := checked k (List.mem_range.mpr (by omega))
  rw [frees, List.getElem?_eq_getElem valid, Option.getD_some] at same
  exact ⟨_, List.getElem?_eq_getElem valid, same, same.symm.nodup distinct⟩

run_cmd do
  checkNativeProofAxioms ``interleaving
  checkNativeProofAxioms ``phases
  checkNativeProofAxioms ``serials
  checkNativeProofAxioms ``every

end NativeProof.PayloadLedger
