import HostTypedMeaningIndex

/-! Workspace total on any sequence, including updates to the byte read
    before the next call. Off the declared domain the released guard
    yields zero. The unrestricted Core equation can force another result. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

open WorkspaceModel

open Classical in
noncomputable def guardedTotal (xs : List Int) (i : Int) : Int :=
  if _ok : Inside xs i then
    if _zero : i = 0 then add8 (Makoto.Seq.get xs 0) 1
    else add8 (add8 (Makoto.Seq.get xs i) (guardedTotal (slot xs i) (i-1))) (add8 i 1)
  else 0
termination_by (i+1).toNat
decreasing_by unfold Inside at *; omega

theorem outsideTotal (xs : List Int) (i : Int) (bad : ¬ Inside xs i) : guardedTotal xs i = 0 := by
  rw [guardedTotal,dif_neg bad]

variable {p : Program} [m : Meaning]

theorem totalValue (ok : workspace p = true) (law : Follows p m)
    (xs : List Int) (i : Int) (valid : Inside xs i) :
    Meaning.value 1 [row xs,.int i] = .int (guardedTotal xs i) := by
  have eqs := Body.equations (Bool.and_eq_true_iff.mp ok).1 law
  rw [guardedTotal,dif_pos valid]
  by_cases zero : i = 0
  · rw [dif_pos zero,zero,eqs.base,readRow,Image.numInt]
  have ne : Image.int i ≠ .int 0 := by simp [Image.int,zero]
  rw [dif_neg zero,eqs.step _ _ ne,Image.numInt,eqs.add,eqs.add,writeRow,readRow,
    totalValue ok law _ _ (withinSlot valid zero)]
  rfl
termination_by (i+1).toNat
decreasing_by unfold Inside at *; omega

/-- Even a fixed interpretation cannot satisfy both equations on all
    integer lists. This witness uses the base clause, with no recursion. -/
theorem different (ok : workspace p = true) (law : Follows p m) :
    Meaning.value 1 [row [],.int 0] = .int 1 ∧ guardedTotal [] 0 = 0 ∧
      Meaning.value 1 [row [],.int 0] ≠ .int (guardedTotal [] 0) := by
  have a : Meaning.value 1 [row [],.int 0] = .int 1 := by
    rw [(Body.equations (Bool.and_eq_true_iff.mp ok).1 law).base]
    rfl
  have b := outsideTotal [] 0 (by simp [Inside,Makoto.Seq.len])
  exact ⟨a,b,by rw [a,b]; simp [Image.int]⟩

#print axioms outsideTotal
#print axioms totalValue
#print axioms different
end Makoto.S1.Raw.Full.Goal.WindowsMeaning
