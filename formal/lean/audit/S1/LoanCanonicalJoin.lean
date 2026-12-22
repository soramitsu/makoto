import LoanCanonicalSyntax

/-! Thread fresh temporary indices through both sides of every branch,
including paths which end in a jump to the outer loop. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical
open Control Steps
open Sequence.Certificates.NestedReceipt
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

def extent (n : Nat) : Layout :=
  ⟨locals.slots ++ List.replicate n .Bool, .Int .U16⟩

theorem fresh {n i : Nat} (lo : 7 ≤ i) (hi : i < 7 + n) :
    (extent n).slots[i]? = some .Bool := by
  change (locals.slots ++ List.replicate n Schema.Ty.Bool)[i]? = _
  rw [List.getElem?_append_right (show locals.slots.length ≤ i from lo)]
  change (List.replicate n Schema.Ty.Bool)[i-7]? = _
  exact List.getElem?_replicate_of_lt (by omega)

def Preserves (n : Nat) (code : Code) :=
  ∀ {q : Goal} {x k y : Int} {r : Steps.Input} {s : Frame}, Pass x k y →
    Ready x (k-1) (y+1) r.write s →
    (∀ t, Advance x k y → Ready x (k-1) (y+1) r.write t → q .normal t) →
    (∀ t, Advance x k y → Ready x (k-1) (y+1) r.write t → q (.jump false 0) t) →
    vc (extent n) code q s

theorem original (code : Code) : Preserves 2 code ↔ Join code := .rfl

theorem inner_loop {i n : Nat} (lo : 7 ≤ i) (hi : i + 2 ≤ 7 + n) :
    Preserves n (loopAt i) := by
  intro q x k y r s pass ready leave resume
  refine ⟨fun _ => Ready x (k-1) (y+1) r.write,⟨0,ready⟩,?_⟩
  rintro _ t ⟨arg,arr,left,total⟩
  have frame (z : Frame) (b : Bool) {j : Nat} (ok : 7 ≤ j) {w : Nat} (small : w < 7) :
      setSlot z j (some (.scalar (.flag b))) w = z w := slot_frame _ _ (by omega)
  have first : (extent n).slots[i]? = some .Bool := fresh lo (by omega)
  have second : (extent n).slots[i+1]? = some .Bool := fresh (by omega) (by omega)
  refine ⟨x,arg,⟨.Int .U8,rfl,rfl,pass.after.input⟩,⟨by omega,.Bool,first,rfl⟩,
    decide (x > 0),⟨first,?_⟩,?_⟩
  · simp [setSlot]
  rw [pass.inner_test]
  refine ⟨k-1,?_,⟨.Int .U8,rfl,rfl,pass.after.output⟩,⟨by omega,.Bool,second,rfl⟩,
    decide (k-1 > 0),⟨second,?_⟩,?_⟩
  · rw [frame _ _ lo (by decide),left]
  · simp [setSlot]
  have extend : 7 ≤ i+1 := by omega
  split
  next took =>
    refine ⟨r.write.a,r.write.b,r.write.c,r.write.d,⟨rfl,?_⟩,?_⟩
    · rw [frame _ _ extend (by decide),frame _ _ lo (by decide),arr]
      rfl
    apply leave _ (pass.leave took)
    refine ⟨?_,rfl,?_,?_⟩ <;>
      simp only [bindArray,slot_frame _ _ (show 0 ≠ 1 by decide),
        slot_frame _ _ (show 2 ≠ 1 by decide),slot_frame _ _ (show 3 ≠ 1 by decide)] <;>
      rw [frame _ _ extend (by decide),frame _ _ lo (by decide)] <;> assumption
  next took =>
    apply resume _ (pass.resume (Bool.eq_false_iff.mpr took))
    refine ⟨?_,?_,?_,?_⟩ <;>
      rw [frame _ _ extend (by decide),frame _ _ lo (by decide)] <;> assumption

theorem sequence_ok {n : Nat} {a b : Code} (first : Preserves n a) (second : Preserves n b) :
    Preserves n (.seq a b) := by
  intro q x k y r s pass ready leave resume
  apply first (r := r) pass ready
  · exact fun _ _ h => second (r := r) pass h leave resume
  · exact resume

theorem choice_ok {n i : Nat} {a b : Code} (lo : 7 ≤ i) (hi : i < 7 + n)
    (yes : Preserves n a) (no : Preserves n b) :
    Preserves n (.seq (.run [.positive i 2]) (.branch i a b)) := by
  intro q x k y r s pass ready leave resume
  obtain ⟨arg,arr,left,total⟩ := ready
  have flagSlot := fresh lo hi
  refine ⟨k-1,left,⟨.Int .U8,rfl,rfl,pass.after.output⟩,⟨by omega,.Bool,flagSlot,rfl⟩,
    decide (k-1 > 0),⟨flagSlot,by simp [setSlot]⟩,?_⟩
  have still (b : Bool) :
      Ready x (k-1) (y+1) r.write (setSlot s i (some (.scalar (.flag b)))) := by
    refine ⟨?_,?_,?_,?_⟩ <;> rw [slot_frame _ _ (by omega)] <;> assumption
  split
  · exact yes (r := r) pass (still _) leave resume
  · exact no (r := r) pass (still _) leave resume

theorem family (f : Fragment) {n i : Nat} (lo : 7 ≤ i) (hi : i + width f ≤ 7 + n) :
    Preserves n (treeAt f i) := by
  induction f generalizing i with
  | skip => exact fun pass ready leave _ => leave _ pass.down ready
  | resume => exact fun pass ready _ resume => resume _ pass.down ready
  | dispatch =>
    intro q x k y r s pass ready leave _
    obtain ⟨arg,arr,left,total⟩ := ready
    refine ⟨r.write.a,r.write.b,r.write.c,r.write.d,⟨rfl,arr⟩,?_⟩
    exact leave _ pass.down ⟨arg,rfl,left,total⟩
  | innerLoop => exact inner_loop lo hi
  | seq a b ha hb =>
    rw [width] at hi
    exact sequence_ok (ha lo (by omega)) (hb (by omega) (by omega))
  | choose a b ha hb =>
    rw [width] at hi
    exact choice_ok lo (by omega) (ha (by omega) (by omega)) (hb (by omega) (by omega))

#print axioms inner_loop
#print axioms family
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical
