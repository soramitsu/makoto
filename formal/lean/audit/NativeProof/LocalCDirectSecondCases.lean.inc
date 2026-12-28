import LocalCDirectSecond
import LocalCDirectReuseCases

/-!
The fifteen second commands from second_replay/cases.json following
each first refusal. The supported load orders are independent of
the inputs and buffering policy.
-/
namespace NativeProof.LocalCSecond.Cases
open LocalCFrame (Byte)
open LocalCEvaluation (Policy)
open LocalCEnter.Cases (order unequal)
open LocalCAppend.Cases (pub initialState free)
open LocalCLookup.Example (diff)
open LocalCSnapshot (initialized initializedState initializedCounts untouched)
open LocalStdioEffects (initial)
open LocalCPrepare (Command Valid used address)
open LocalCReuse (Plan)
open LocalCReuse.Cases (layout)

def runs (p : Policy) (rev test arg report : Bool) (k l : List Byte) (c : Command) (a b : Nat) :=
  Established pub p initialized initial initial [0,1,2,3] order order rev test arg report
    k l c a b diff

theorem inputs (p : Policy) (rev test arg report : Bool) {k l : List Byte} {c : Command} {a b : Nat}
    (bk : k.length ≤ 8) (bl : l.length ≤ 8) (more : 2 ≤ c.rows)
    (good : Valid c) (plan : Plan a b c.key c.val) : runs p rev test arg report k l c a b :=
  secondCall p order order rev test arg report (fun _ _ => rfl) rfl unequal
    (initializedState initialState)
    initializedCounts (LocalCAppend.keepGrant free untouched) (.refl _)
    ⟨good.start,good.limit,Nat.le_refl 1,show 1 ≤ 2 by decide,bk,bl,by intro h;cases h⟩
    more good plan

def commands : List Command :=
  [⟨2,1,0,[],[]⟩,⟨2,1,0,[1],[]⟩,⟨2,1,0,[],[255]⟩,
   ⟨2,1,0,[3],[1,2]⟩,⟨2,1,2,[],[]⟩,⟨2,1,2,[2],[]⟩,
   ⟨2,1,2,[],[0]⟩,⟨2,1,2,[0,255,1,2,3,4,5,6],[0,1,2,3,4,5,6,255]⟩,⟨2,1,1,[],[]⟩,
   ⟨2,1,1,[1],[]⟩,⟨2,1,1,[],[255]⟩,⟨2,1,1,[3],[1,2]⟩,
   ⟨2,0,0,[],[]⟩,⟨2,0,1,[3],[]⟩,⟨2,0,2,[0,255,1,2,3,4,5,6],[]⟩]

theorem valid {c : Command} (h : c ∈ commands) : 2 ≤ c.rows ∧ Valid c := by
  simp only [commands,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨by decide,by constructor <;> decide⟩

theorem examples (p : Policy) (rev test arg report : Bool) :
    ∀ old ∈ LocalCCleanup.Cases.casesToCheck, ∀ c ∈ commands,
      runs p rev test arg report old.1 old.2 c (address 0 c.key) (address (used 0 c.key) c.val) := by
  intro old member c h
  have bounds : old.1.length ≤ 8 ∧ old.2.length ≤ 8 := by
    simp only [LocalCCleanup.Cases.casesToCheck,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨more,good⟩ := valid h
  exact inputs p rev test arg report bounds.1 bounds.2 more good (layout _ _ good.keyLimit good.valLimit)

run_cmd do
  checkNativeProofAxioms ``inputs
  checkNativeProofAxioms ``valid
  checkNativeProofAxioms ``examples

end NativeProof.LocalCSecond.Cases
