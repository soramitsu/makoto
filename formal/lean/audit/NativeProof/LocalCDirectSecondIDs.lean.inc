import LocalCDirectSecondCases
import LocalCDirectSecondIff

/-!
Reassign a former one-byte value address to a three-byte key, and
a former two-byte key address to the new value. The three outcomes
distinguish a fifth grant, two generated drops and one caller drop.
-/
namespace NativeProof.LocalCSecond.Cases
open LocalCFrame (Byte evaluate)
open LocalCEvaluation (Policy)
open LocalCEnter.Cases (order unequal)
open LocalCAppend.Cases (pub initialState free)
open LocalCAppend (parent setup)
open LocalCLookup.Example (diff)
open LocalCSnapshot (initialized initializedState initializedCounts untouched)
open LocalStdioEffects (initial)
open LocalCPrepare (Command)
open LocalCReuse (Finishes plain observed)
open LocalCLookupIO (seq)
open LocalCTest (word)

def pairAt (r : Nat) : Command := ⟨2,1,r,[11,12,13],[14]⟩
def query : Command := ⟨2,0,1,[11,12,13],[]⟩

theorem swapped (p : Policy) (rev test arg report : Bool) :
    ∃ z, word pub z 864 8 = some 3 ∧ word pub z 872 8 = some 5 ∧
      word pub z 7040 8 = some 5 ∧ word pub z (parent [11,12,13]+24) 8 = some 3 ∧
      word pub z (parent [11,12,13]+32) 8 = some 4 ∧
      LocalCDecision.data z 8208 = [11,12,13] ∧ LocalCDecision.data z 8232 = [14] ∧
      LocalCLookup.Entry pub z LocalCEntry.x ∧
      (∀ id, (∃ i ptr n, LocalCReuse.LiveSlot pub z i ptr n id) ↔ 2 < id ∧ id ≤ 5) := by
  have ran : runs p rev test arg report [0,1] [255] (pairAt 2) 8200 8192 :=
    inputs p rev test arg report (by decide) (by decide) (by decide) (by constructor <;> decide)
      ⟨⟨by decide,by decide⟩,⟨by decide,by decide⟩,by decide⟩
  obtain ⟨_,_,_,_,checked,_⟩ := ran
  obtain ⟨z,_,_,_,⟨_,_,_,_,call,post,_⟩,_⟩ := checked.complete
  change Post pub z 2 8200 8192 (pairAt 2) at post
  have facts := post.settled
  exact ⟨z,facts.counts.live,facts.counts.serial,facts.id,facts.keyID,facts.valID,
    post.ownership.keyBytes,post.ownership.valBytes,(post.admitted call.spare.exposed).1,
    post.ownership.interval⟩

theorem repeated (p : Policy) (rev test arg report : Bool) :
    ∃ z, word pub z 864 8 = some 0 ∧ word pub z 872 8 = some 4 ∧
      word pub z 7040 8 = some 0 ∧ word pub z 6984 8 = some 2 ∧
      Logged z 8200 3 0 2 2 1 ∧ Logged z 8192 1 1 3 3 1 ∧
      evaluate z (.release 8200 3) = none ∧ evaluate z (.release 8192 1) = none := by
  have ran : runs p rev test arg report [0,1] [255] (pairAt 1) 8200 8192 :=
    inputs p rev test arg report (by decide) (by decide) (by decide) (by constructor <;> decide)
      ⟨⟨by decide,by decide⟩,⟨by decide,by decide⟩,by decide⟩
  obtain ⟨_,_,_,_,checked,_⟩ := ran
  obtain ⟨z,_,_,_,⟨_,_,_,_,_,post,_⟩,_⟩ := checked.complete
  change Failed pub z 2 8200 8192 (pairAt 1) at post
  have key := (post.keyGone (by decide)).2
  have val := (post.valGone (by decide)).2
  exact ⟨z,post.live,post.serial,post.bucket,post.drops,key.1,val.1,
    (key.inaccessible (j := 0) (by decide)).2,(val.inaccessible (j := 0) (by decide)).2⟩

theorem missed (p : Policy) (rev test arg report : Bool) :
    ∃ z, word pub z 864 8 = some 0 ∧ word pub z 872 8 = some 3 ∧
      word pub z 7032 8 = some 0 ∧ word pub z 6984 8 = some 1 ∧
      Logged z 8200 3 0 1 2 0 ∧ evaluate z (.release 8200 3) = none := by
  have ran : runs p rev test arg report [0,1] [255] query 8200 0 :=
    inputs p rev test arg report (by decide) (by decide) (by decide) (by constructor <;> decide)
      ⟨⟨by decide,by decide⟩,⟨by decide,by decide⟩,by decide⟩
  obtain ⟨_,_,_,_,checked,_⟩ := ran
  obtain ⟨z,_,_,_,⟨u,_,_,_,_,post,_⟩,_⟩ := checked.complete
  change Remove.Result pub u z 2 8200 [11,12,13] at post
  have gone := post.gone (by decide)
  exact ⟨z,post.live,post.serial,post.req,post.drops,gone.1,gone.2.2⟩

theorem partialOverlap (p : Policy) (rev test arg report : Bool) :
    let c := pairAt 2
    let left := plain pub [0,1,2,3] order order rev test [0,1] [255] c 8200 8202
    let right := observed pub [0,1,2,3] order order rev test [0,1] [255] c 8200 8202 diff
    ¬ Finishes p initialized initial (seq (seq left (setup pub)) (branch pub arg report false 8200 8202 c)) ∧
    ¬ Finishes p initialized initial (seq (seq right (setup pub)) (branch pub arg report true 8200 8202 c)) := by
  have both := finishesIff p order order rev test arg report (f := initial) (g := initial)
    (k := [0,1]) (l := [255]) (c := pairAt 2) (a := 8200) (b := 8202) (order := [0,1,2,3])
    (fun _ _ => rfl) rfl unequal (initializedState initialState) initializedCounts
    (LocalCAppend.keepGrant free untouched) (.refl _) (by constructor <;> decide)
    (by decide) (by constructor <;> decide) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
  have conflict : ¬ (8200+(pairAt 2).key.length ≤ 8202 ∨ 8202+(pairAt 2).val.length ≤ 8200) :=
    by decide
  exact ⟨fun done => conflict (both.1.mp done),fun done => conflict (both.2.mp done)⟩

run_cmd do
  checkNativeProofAxioms ``swapped
  checkNativeProofAxioms ``repeated
  checkNativeProofAxioms ``missed
  checkNativeProofAxioms ``partialOverlap

end NativeProof.LocalCSecond.Cases
