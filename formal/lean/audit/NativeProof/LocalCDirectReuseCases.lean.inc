import LocalCDirectReuseIff
import LocalCDirectRowCases

/-!
Instantiate the five first refusals against the eight following commands.
Also exercise a swap of the two retired addresses with a longer key and
a shorter value. A one-byte intersection of live objects blocks both
executions even when each address individually fits.
-/
namespace NativeProof.LocalCReuse.Cases
open LocalCFrame (Byte)
open LocalCEvaluation (Policy)
open LocalCEnter.Cases (order unequal)
open LocalCAppend.Cases (pub initialState free)
open LocalCLookup.Example (diff)
open LocalCSnapshot (initialized initializedState initializedCounts untouched)
open LocalStdioEffects (initial)
open LocalCPrepare (Command Valid used address heap)
open LocalCTest (word)

def runs (p : Policy) (rev test : Bool) (k l : List Byte) (c : Command) (a b : Nat) :=
  Established pub p initialized initial initial [0,1,2,3] order order rev test k l c a b diff

theorem inputs (p : Policy) (rev test : Bool) {k l : List Byte} {c : Command} {a b : Nat}
    (bk : k.length ≤ 8) (bl : l.length ≤ 8) (more : 2 ≤ c.rows)
    (good : Valid c) (plan : Plan a b c.key c.val) : runs p rev test k l c a b :=
  secondRow p order order rev test (fun _ _ => rfl) rfl unequal (initializedState initialState)
    initializedCounts (LocalCAppend.keepGrant free untouched) (.refl _)
    ⟨good.start,good.limit,Nat.le_refl 1,show 1 ≤ 2 by decide,bk,bl,by intro h;cases h⟩
    more good plan

def following : List Command :=
  [⟨2,0,0,[],[]⟩,⟨2,0,2,[0,255,1,2,3,4,5,6],[]⟩,
   ⟨2,1,1,[1],[]⟩,⟨2,1,1,[],[255]⟩,⟨2,1,1,[0,255],[0,1]⟩,
   ⟨2,1,1,[],[]⟩,⟨2,1,1,[0],[0]⟩,⟨2,1,1,[1],[2]⟩]

theorem layout (key val : List Byte) (kl : key.length ≤ 8) (vl : val.length ≤ 8) :
    Plan (address 0 key) (address (used 0 key) val) key val := by
  have atSlot (i : Nat) (xs : List Byte) (idx : i ≤ 1) (len : xs.length ≤ 8) :
      Place (address i xs) xs := by
    refine ⟨fun nil => if_pos nil,fun ne => ?_⟩
    rw [address,if_neg ne]
    unfold heap
    omega
  refine ⟨atSlot _ _ (by decide) kl,atSlot _ _ (by unfold used;split <;> decide) vl,?_⟩
  by_cases empty : key = []
  · subst key
    exact .inl (Nat.zero_le _)
  by_cases nil : val = []
  · subst val
    exact .inr (Nat.zero_le _)
  simp only [address,used,if_neg empty,if_neg nil,heap]
  omega

theorem examples (p : Policy) (rev test : Bool) :
    ∀ old ∈ LocalCCleanup.Cases.casesToCheck, ∀ c ∈ following,
      runs p rev test old.1 old.2 c (address 0 c.key) (address (used 0 c.key) c.val) := by
  intro old member c h
  have bounds : old.1.length ≤ 8 ∧ old.2.length ≤ 8 := by
    simp only [LocalCCleanup.Cases.casesToCheck,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl <;> decide
  have ok : 2 ≤ c.rows ∧ Valid c := by
    simp only [following,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨by decide,by constructor <;> decide⟩
  exact inputs p rev test bounds.1 bounds.2 ok.1 ok.2 (layout _ _ ok.2.keyLimit ok.2.valLimit)

def swap : Command := ⟨35,1,2,[11,12,13],[14]⟩

theorem swapped (p : Policy) (rev test : Bool) :
    ∃ z t, LocalCCleanup.Gone z 2 0 2 ∧ LocalCCleanup.Gone z 2 1 1 ∧
      LiveSlot pub t 0 8200 3 3 ∧ LiveSlot pub t 1 8192 1 4 ∧
      word pub t 6992 8 = some 3 ∧ word pub t 7000 8 = some 4 ∧
      t (8192+1) = .freed ∧ LocalCDecision.data t 24 = [11,12,13] ∧
      LocalCDecision.data t 7008 = [14] := by
  have result : runs p rev test [0,1] [255] swap 8200 8192 :=
    inputs p rev test (by decide) (by decide) (by decide) (by constructor <;> decide)
      ⟨⟨by decide,by decide⟩,⟨by decide,by decide⟩,by decide⟩
  obtain ⟨_,_,_,checked,_⟩ := result
  obtain ⟨t,_,_,_,post,_⟩ := checked.complete
  obtain ⟨_,input,_⟩ := post.earlier
  obtain ⟨z,_,_,_,entered,_⟩ := input.path
  have r := post.ready.registry
  refine ⟨z,t,entered.carried.keyGone (by decide),entered.carried.valGone (by decide),
    (r.ids.exactSlot ..).mpr ?_,(r.ids.exactSlot ..).mpr ?_,r.left.identity,r.right.identity,
    (post.vacant _ (by decide) (by decide)).mpr (by decide),r.left.value,r.right.value⟩
  · exact ⟨⟨swap.key,6992,.inl ⟨by decide,rfl,rfl,rfl,rfl⟩,rfl⟩,rfl⟩
  · exact ⟨⟨swap.val,7000,.inr ⟨by decide,rfl,rfl,rfl,rfl⟩,rfl⟩,rfl⟩

theorem partialOverlap (p : Policy) (rev test : Bool) :
    ¬ Finishes p initialized initial
      (plain pub [0,1,2,3] order order rev test [0,1] [255] swap 8200 8202) ∧
    ¬ Finishes p initialized initial
      (observed pub [0,1,2,3] order order rev test [0,1] [255] swap 8200 8202 diff) := by
  have both := finishesIff p order order rev test (f := initial) (g := initial)
    (k := [0,1]) (l := [255]) (c := swap) (a := 8200) (b := 8202) (order := [0,1,2,3])
    (fun _ _ => rfl) rfl unequal (initializedState initialState) initializedCounts
    (LocalCAppend.keepGrant free untouched) (.refl _) (by constructor <;> decide)
    (by decide) (by constructor <;> decide) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
  exact ⟨fun done => (by decide : ¬ (8200+swap.key.length ≤ 8202 ∨
    8202+swap.val.length ≤ 8200)) (both.1.mp done),fun done =>
    (by decide : ¬ (8200+swap.key.length ≤ 8202 ∨ 8202+swap.val.length ≤ 8200)) (both.2.mp done)⟩

run_cmd do
  checkNativeProofAxioms ``inputs
  checkNativeProofAxioms ``layout
  checkNativeProofAxioms ``examples
  checkNativeProofAxioms ``swapped
  checkNativeProofAxioms ``partialOverlap

end NativeProof.LocalCReuse.Cases
