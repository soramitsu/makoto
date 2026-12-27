import MakotoPkg.Defs

/- Facts about the released decimal definition and one cell of the shift buffer. -/
namespace Makoto.S1.WindowsValues
set_option autoImplicit false
open MakotoPkg.m_echo

def returned (s : List Int) (o : Option Int) : Prop :=
  match o with
  | some n => sf_valid_port s ∧ n = sf_decimal s (Makoto.Seq.len s)
  | none => ¬sf_valid_port s

theorem updated (xs : List Int) (i j v : Int)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (inBounds : i < Makoto.Seq.len xs) :
    Makoto.Seq.get (Makoto.Seq.update xs i v) j =
      if i = j then v else Makoto.Seq.get xs j := by
  unfold Makoto.Seq.len at inBounds
  have inside : i.toNat < xs.length := by omega
  by_cases eq : i = j
  · subst j
    simp [Makoto.Seq.get, Makoto.Seq.update, hi, List.getD, inside]
  · have h : i.toNat ≠ j.toNat := by omega
    simp [Makoto.Seq.get, Makoto.Seq.update, hi, hj, List.getD, eq, h]

theorem usedBytes : ∀ w : Int, 0 ≤ w → w < Makoto.Seq.len [(55:Int),48,48,55] →
    0 ≤ Makoto.Seq.get [(55:Int),48,48,55] w ∧ Makoto.Seq.get [(55:Int),48,48,55] w ≤ 255 := by
  intro w h lo
  have cases : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by simp [Makoto.Seq.len] at lo; omega
  rcases cases with rfl | rfl | rfl | rfl <;> decide

theorem portValue : sf_decimal [55,48,48,55] (Makoto.Seq.len [(55:Int),48,48,55]) = 7007 := by
  change sf_decimal [55,48,48,55] 4 = 7007
  rw [sf_decimal,dif_pos usedBytes]
  simp [Makoto.Seq.len]
  repeat' first | rw [sf_decimal,dif_pos usedBytes] <;> simp [Makoto.Seq.len]
  decide

theorem portCorrect : sf_valid_port [55,48,48,55] := by
  unfold sf_valid_port
  rw [portValue]
  refine ⟨⟨⟨by decide,?_⟩,by decide⟩,by decide⟩
  intro w h
  have cases : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by simp [Makoto.Seq.len] at h; omega
  rcases cases with rfl | rfl | rfl | rfl <;> decide

end Makoto.S1.WindowsValues
