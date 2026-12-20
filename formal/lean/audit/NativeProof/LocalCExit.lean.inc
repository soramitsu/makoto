import LocalCExitScan
import LocalCDirectExact

/-!
Recover the lookup frame for an arbitrary completed retained evaluation.
The plain program is independent of the observer arguments. We use the
prefix and search existence lemmas with one admissible choice and then
apply determinism to the actual evaluation on the same schedule.
-/
namespace NativeProof.LocalCExit
open LocalCFrame (Memory Visible)
open LocalCEvaluation (Policy Files Event Eval)
open LocalCPrepare (Mapped)
open LocalCEntry (x)
open LocalCLookup (Entry Tail Room program Schedule config unique)
open LocalCHash (joinEval)

variable {v : Visible} {m t : Memory} {insert : Nat} {p : Policy}
  {o : Schedule} {f r : Files} {es : List Event}

attribute [local irreducible] LocalCImages.scalar LocalCHash.selected LocalCDecision.data

theorem frame (entry : Entry v m x) (tail : Tail v m x insert) (room : Room m x insert)
    (run : Eval p (program v x o) m f () t r es) : Frame m t := by
  let c : LocalCTransferLog.Clock := ⟨2,0,false,false⟩
  let delta : LocalCGuardLog.Difference := fun a b => if a = b then 0 else if a < b then -1 else 1
  have ok : LocalCGuardLog.Lookup c true :=
    ⟨⟨rfl,by decide,by decide,by decide⟩,by decide,rfl,rfl⟩
  obtain ⟨u,_,start,done,mapped⟩ :=
    hash p f o.initial ok (fun h => by cases h) entry
  let g : Files := fun i => LocalStdioEffects.flush (f i)
  have io : LocalCEvaluation.matchesFiles f g := fun _ _ => rfl
  have good : LocalCSearch.Good (config o c delta) := by
    refine ⟨ok,?_⟩
    intro a b ne
    change (if a = b then (0 : Int) else if a < b then -1 else 1) ≠ 0
    rw [if_neg ne]
    split <;> decide
  obtain ⟨_,_,_,j,w,_,_,first,stop,_,scan,_⟩ :=
    LocalCSearch.checkedSearch p io good (entry.start done)
  have result := LocalCLookup.resultOfSearch entry done first
  have cap : (x.result m insert j).cap ≤ 8 := tail.bound
  have limit := (LocalCBucketEnd.accepted cap).mpr (LocalCLookup.space room result)
  have final := LocalCBucketEnd.segmentEval (p := p) (f := f) o.final
    (tail.after entry done stop) limit (k := .done ()) .done
  have raw := joinEval start (joinEval scan final)
  rw [← LocalCLookup.projection v m x o c delta, LocalCLookup.original,
    ← LocalCHash.programProjection v c] at run
  obtain ⟨_,rfl,_,_⟩ := unique raw run
  exact (initialFrame done mapped).trans ((scanFrame stop).trans (exitFrame m w _))

theorem preserved (entry : Entry v m x) (tail : Tail v m x insert) (room : Room m x insert)
    (run : Eval p (program v x o) m f () t r es) :
    (∀ i, (24 ≤ i ∧ i < 48) ∨ (64 ≤ i ∧ i < 160) ∨ (216 ≤ i ∧ i < 224) ∨
      240 ≤ i → t i = m i) ∧ Mapped m t := by
  have h := frame entry tail room run
  refine ⟨?_,h.mapped⟩
  intro i hi
  exact h.same i (by unfold Spared; omega)

run_cmd do
  checkNativeProofAxioms ``frame
  checkNativeProofAxioms ``preserved

end NativeProof.LocalCExit
