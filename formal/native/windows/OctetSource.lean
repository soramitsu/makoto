import CorePrograms
import OctetAll

open Windows

private theorem octet_prefix (first : ReadEvent) (tail : List Input)
    (clean : (octetObservation {} first).err = []) :
    Source.ExactPrefix program {input := first.input :: tail} 1 (octetObservation {} first) := by
  refine Source.ExactPrefix.last [] first.input (.error 5) tail
    (octet_all {} first []) (octet_all {} (.error 5) []) ?_
  intro same
  have diagnostic : [] ≠ (octetObservation {} (.error 5)).err := by decide +kernel
  exact diagnostic (clean.symm.trans (congrArg Observation.err same))

theorem octet_core (input : List (Fin 256)) :
    Source.Agrees octetSource program input (fromStream input) 1 := by
  match input with
  | [] => exact ⟨77, rfl, octet_prefix .eof [] rfl⟩
  | b :: tail =>
    refine ⟨(b.val + 1) % 256, ?_, octet_prefix (.byte b) (fromStream tail).input rfl⟩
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
