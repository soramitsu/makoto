import CorePrograms
import PairAll

open Windows

private theorem pair_prefix (a b : ReadEvent) (tail : List Input)
    (clean : (pairObservation {} a b).err = []) :
    Source.ExactPrefix program {input := a.input :: b.input :: tail} 2 (pairObservation {} a b) := by
  refine Source.ExactPrefix.last [a.input] b.input (.error 5) tail
    (pair_all {} a b []) (pair_all {} a (.error 5) []) ?_
  intro same
  have diagnostic : [] ≠ (failedRead {}).err := by decide +kernel
  have failed : pairObservation {} a (.error 5) = failedRead {} := by
    unfold pairObservation
    cases a.value 23 <;> rfl
  exact diagnostic (clean.symm.trans (congrArg Observation.err (same.trans failed)))

set_option maxRecDepth 20000 in
theorem pair_core (input : List (Fin 256)) :
    Source.Agrees pairSource program input (pairStream input) 2 := by
  match input with
  | [] => exact ⟨16, by cbv, pair_prefix .eof .eof [] rfl⟩
  | [x] =>
    exact ⟨(x.val + 256 - 7) % 256, by cbv, pair_prefix (.byte x) .eof [.eof] rfl⟩
  | x :: y :: tail =>
    exact ⟨(x.val + 256 - y.val) % 256, by cbv,
      pair_prefix (.byte x) (.byte y) (pairStream tail).input rfl⟩

#print axioms pair_core
