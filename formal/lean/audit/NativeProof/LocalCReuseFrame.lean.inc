import LocalCReuseObject

/-!
The first input may use either side of the arena. The second still
has room and cannot overwrite any part of the first live object.
-/
namespace NativeProof.LocalCReuse
open LocalCFrame (Memory Visible Byte inside)
open LocalCPrepare (Same used Untouched event block)
open LocalCRegrant (Far)

def Fixed (j : Nat) :=
  (48 ≤ j ∧ j < 864) ∨ (880 ≤ j ∧ j < 888) ∨ (976 ≤ j ∧ j < 4400) ∨
  (4464 ≤ j ∧ j < 6992) ∨ (7032 ≤ j ∧ j < 8192) ∨ 8208 ≤ j

variable {v : Visible} {m u : Memory} {a b base : Nat} {key val : List Byte}

theorem keyFrame (first : Returned v m u 0 base a 6992 24 key) {j : Nat}
    (ok : Fixed j ∨ (7000 ≤ j ∧ j < 7008)) : u j = m j := by
  apply first.frame
  unfold Fixed at ok
  refine ⟨fun ne => ?_,by simp only [inside];omega,by simp only [inside];omega⟩
  have range := first.obj.place.range ne
  unfold Far Untouched block event
  omega

theorem valueFrame (last : Returned v m u (used 0 key) (used base key) b 7000 7008 val)
    {j : Nat} (ok : Fixed j) : u j = m j := by
  apply last.frame
  unfold Fixed at ok
  refine ⟨fun ne => ?_,by simp only [inside];omega,by simp only [inside];omega⟩
  have range := last.obj.place.range ne
  have bound : used 0 key ≤ 1 := by unfold used;split <;> decide
  unfold Far Untouched block event
  omega

theorem valRoom (free : ∀ j, 8192 ≤ j → j < 8208 → m j = .freed)
    (plan : Plan a b key val) (first : Returned v m u 0 base a 6992 24 key) :
    Room u b val := by
  intro j hj
  have ne : val ≠ [] := by intro nil; simp [nil] at hj
  have range := plan.valAt.range ne
  have apart := plan.apart
  rw [first.frame,free _ (by omega) (by omega)]
  unfold Spared Far Untouched block event
  simp only [inside]
  omega

theorem keepKey (plan : Plan a b key val) (left : Object v m 0 base a 6992 24 key)
    (last : Returned v m u (used 0 key) (used base key) b 7000 7008 val) :
    Object v u 0 base a 6992 24 key := by
  have low (j : Nat) (lo : j < 864 ∨ (6992 ≤ j ∧ j < 7000)) : u j = m j := by
    apply last.frame
    refine ⟨fun ne => ?_,by simp only [inside];omega,by simp only [inside];omega⟩
    have range := plan.valAt.range ne
    have bound : used 0 key ≤ 1 := by unfold used;split <;> decide
    unfold Far Untouched event block
    omega
  refine left.keep (fun _ _ => low _ (by omega)) (fun _ _ => low _ (by omega)) ?_ ?_
  · intro j hj
    have ne : key ≠ [] := by intro nil; simp [nil] at hj
    have range := plan.keyAt.range ne
    have apart := plan.apart
    apply last.frame
    rw [used,if_neg ne]
    unfold Spared Far Untouched block event
    simp only [inside]
    omega
  · intro ne
    constructor <;> intro j hj <;> apply last.frame
    all_goals
      rw [used,if_neg ne]
      refine ⟨fun nonempty => ?_,by simp only [inside,block,event];omega,
        by simp only [inside,block,event];omega⟩
      have range := plan.valAt.range nonempty
      simp only [Far,Untouched,event,block]
      omega

run_cmd do
  checkNativeProofAxioms ``keyFrame
  checkNativeProofAxioms ``valueFrame
  checkNativeProofAxioms ``valRoom
  checkNativeProofAxioms ``keepKey

end NativeProof.LocalCReuse
