import LocalCDirectRow
import LocalCDirectCleanupCases
import LocalCSnapshotInitial

/-!
Instantiate the row theorem on a concrete zero-initialized harness.
Exercise both continuations. In the last-row case the second-command
parameters are arbitrary because no second conversion is consumed.
-/
namespace NativeProof.LocalCRow.Cases
open LocalCFrame (Byte Memory)
open LocalCEvaluation (Policy)
open LocalCEnter.Cases (order unequal)
open LocalCAppend.Cases (pub initialState free)
open LocalCLookup.Example (diff)
open LocalCSnapshot (initialized initializedState initializedCounts untouched Output)
open LocalStdioEffects (initial)
open LocalCTest (word)

def runs (p : Policy) (rev test : Bool) (rows : Nat) (key val : List Byte) (ins r : Nat) :=
  Resumed pub p initialized initial initial [0,1,2,3] order rev test ⟨rows,1,1,key,val⟩ diff ins r

theorem inputs (p : Policy) (rev test : Bool) (rows : Nat) (key val : List Byte) (ins r : Nat)
    (lo : 1 ≤ rows) (hi : rows ≤ 35) (bk : key.length ≤ 8) (bv : val.length ≤ 8)
    (ok : 2 ≤ rows → ins ≤ 1 ∧ r ≤ 2) : runs p rev test rows key val ins r :=
  afterRefusal p order rev test (fun _ _ => rfl) rfl unequal (initializedState initialState)
    initializedCounts (LocalCAppend.keepGrant free untouched) (.refl _)
    ⟨lo,hi,Nat.le_refl 1,show 1 ≤ 2 by decide,bk,bv,by intro h;cases h⟩ ok

theorem examples (p : Policy) (rev test : Bool) :
    ∀ pair ∈ LocalCCleanup.Cases.casesToCheck,
      (∀ ins r, runs p rev test 1 pair.1 pair.2 ins r) ∧
      runs p rev test 2 pair.1 pair.2 0 0 ∧ runs p rev test 35 pair.1 pair.2 1 2 := by
  intro pair member
  have bounds : pair.1.length ≤ 8 ∧ pair.2.length ≤ 8 := by
    simp only [LocalCCleanup.Cases.casesToCheck,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl <;> decide
  exact ⟨fun ins r => inputs p rev test _ _ _ ins r (by decide) (by decide) bounds.1 bounds.2
    (by intro h;omega),inputs p rev test _ _ _ _ _ (by decide) (by decide) bounds.1 bounds.2
    (by decide),inputs p rev test _ _ _ _ _ (by decide) (by decide) bounds.1 bounds.2 (by decide)⟩

theorem second (p : Policy) (rev test : Bool) :
    ∃ z h w, Carried pub z [0] [0] ∧ word pub z 6960 8 = some 2 ∧
      word pub z 6968 8 = some 2 ∧ word pub z 872 8 = some 2 ∧
      word pub z 216 8 = some 0 ∧ word pub z 6976 8 = some 0 ∧
      LocalCTableInit.Zero z 6992 16 ∧ Output initial h [0] [0] ∧ Output initial w [0] [0] := by
  have run := inputs p rev test 2 [0] [0] 0 0 (by decide) (by decide) (by decide) (by decide)
    (by decide)
  obtain ⟨z,h,w,_,state,_,_,_,out,err⟩ := run.2.2.2.2
  obtain ⟨_,_,step⟩ := state.earlier
  obtain ⟨insert,refused,zero⟩ := step.next (by decide)
  exact ⟨z,h,w,state.carried,step.index,step.total,state.carried.serial,insert,refused,zero,out,err⟩

run_cmd do
  checkNativeProofAxioms ``inputs
  checkNativeProofAxioms ``examples
  checkNativeProofAxioms ``second

end NativeProof.LocalCRow.Cases
