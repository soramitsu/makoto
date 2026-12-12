import CorePrograms
import OctetAll

open Windows

theorem octet_core (input : List (Fin 256)) :
    Source.Agrees octetSource program input (fromStream input) 1 := by
  match input with
  | [] => exact ⟨77, rfl, octet_all {} .eof []⟩
  | b :: tail =>
    refine ⟨(b.val + 1) % 256, ?_, octet_all {} (.byte b) (fromStream tail).input⟩
    by_cases e : b.val = 255
    · have h : b = ⟨255, by decide⟩ := Fin.ext e
      subst b
      cbv
    · have h : b.val + 1 < 256 := by omega
      cbv
      simp only [e, decide_false, Bool.false_eq_true, if_false]
      cbv
      rw [if_pos h, Nat.mod_eq_of_lt h]
      cbv

#print axioms octet_core
