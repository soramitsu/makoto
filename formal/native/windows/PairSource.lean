import CorePrograms
import PairAll

open Windows

theorem pair_core (input : List (Fin 256)) :
    Source.Agrees pairSource program input (pairStream input) 2 := by
  match input with
  | [] => exact ⟨16, by cbv, pair_all {} .eof .eof []⟩
  | [x] =>
    exact ⟨(x.val + 256 - 7) % 256, by cbv, pair_all {} (.byte x) .eof [.eof]⟩
  | x :: y :: tail =>
    exact ⟨(x.val + 256 - y.val) % 256, by cbv,
      pair_all {} (.byte x) (.byte y) (pairStream tail).input⟩

#print axioms pair_core
