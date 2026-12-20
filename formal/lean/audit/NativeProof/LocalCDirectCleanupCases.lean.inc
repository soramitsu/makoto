import LocalCDirectCleanup
import LocalCDirectAppendCases

/-!
Realize all four combinations of empty and nonempty input allocations.
For equal nonempty inputs, check that the two public payloads were
released in order, at different addresses and with different IDs.
The value pointer is stale after that release and is not dereferenced.
-/
namespace NativeProof.LocalCCleanup.Cases
open LocalCFrame (Byte Memory evaluate)
open LocalCEvaluation (Policy Eval)
open LocalCAppend.Cases (pub initialState free)
open LocalCPrepare (Command count startup)
open LocalCEnter.Cases (order unequal)
open LocalCLookup.Example (diff)
open LocalStdioEffects (initial)
open LocalCTest (word)

def runs (p : Policy) (rev : Bool) (key val : List Byte) :=
  Recovered pub p startup initial initial [0,1,2,3] order rev ⟨1,1,1,key,val⟩ diff

theorem allPairs (p : Policy) (rev : Bool) (key val : List Byte)
    (left : key.length ≤ 8) (right : val.length ≤ 8) : runs p rev key val :=
  firstRefusal p order rev (fun _ _ => rfl) rfl unequal initialState free (.refl _)
    ⟨Nat.le_refl 1,show 1 ≤ 35 by decide,Nat.le_refl 1,show 1 ≤ 2 by decide,
      left,right,by intro h;cases h⟩

def casesToCheck : List (List Byte × List Byte) :=
  [([],[]),([0],[]),([],[255]),([0],[0]),
   ([0,255,1,2,3,4,5,6],[0,1,2,3,4,5,6,255])]

theorem examples (p : Policy) (rev : Bool) :
    ∀ pair ∈ casesToCheck, runs p rev pair.1 pair.2 := by
  intro pair member
  simp only [casesToCheck,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  all_goals exact allPairs p rev _ _ (by decide) (by decide)

theorem both (p : Policy) (rev : Bool) :
    let c : Command := ⟨1,1,1,[0],[0]⟩
    ∃ z h es, Eval p (measured pub [0,1,2,3] order rev c diff)
        startup initial () z h es ∧
      word pub z 864 8 = some 0 ∧ word pub z 6984 8 = some 2 ∧
      word pub z 888 8 = some 4 ∧ Logged z 8192 1 0 2 ∧ Logged z 8200 1 1 3 ∧
      evaluate z (.load 8192 1) = none ∧ evaluate z (.release 8192 1) = none ∧
      evaluate z (.load 8200 1) = none ∧ evaluate z (.release 8200 1) = none := by
  have proof := allPairs p rev [0] [0] (by decide) (by decide)
  obtain ⟨z,_,h,es,⟨done,_⟩,_,_,ran⟩ := proof.2.2.complete
  have first := done.keyGone (by decide)
  have second := done.valGone (by decide)
  have blocked := Gone.inaccessible first (j := 0) (by decide)
  have final := Gone.inaccessible second (j := 0) (by decide)
  exact ⟨z,h,es,ran,done.live,done.drops,done.tick,first.1,second.1,blocked.1,blocked.2,final⟩

theorem noBlocks (p : Policy) (rev : Bool) :
    let c : Command := ⟨1,1,1,[],[]⟩
    ∃ z h es, Eval p (measured pub [0,1,2,3] order rev c diff)
        startup initial () z h es ∧ word pub z 864 8 = some 0 ∧
      word pub z 6984 8 = some 0 ∧ word pub z 888 8 = some 0 := by
  have proof := allPairs p rev [] [] (by decide) (by decide)
  obtain ⟨z,_,h,es,⟨done,_⟩,_,_,ran⟩ := proof.2.2.complete
  exact ⟨z,h,es,ran,done.live,done.drops,done.tick⟩

run_cmd do
  checkNativeProofAxioms ``allPairs
  checkNativeProofAxioms ``examples
  checkNativeProofAxioms ``both
  checkNativeProofAxioms ``noBlocks

end NativeProof.LocalCCleanup.Cases
