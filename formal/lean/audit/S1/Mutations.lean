import Release

namespace Makoto.S1.Production
open Windows

theorem commuted_correct : Certified Commuted.raw Commuted.inventory := by
  obtain ⟨p,h⟩ := Commuted.admitted
  exact certify h (Commuted.observed_obligations p h).1 Commuted.observed_valid

theorem repeated_wrong (p : Program) (h : CoreBytes.Projected Repeated.raw decode p) :
    ¬ Correct (program p) :=
  fun good => Repeated.invalid p h ((exact_goals p).mpr good)

theorem weakened_wrong (p : Program) (h : CoreBytes.Projected Weakened.raw decode p) :
    ¬ Correct (program p) :=
  fun good => Weakened.invalid p h ((exact_goals p).mpr good)

end Makoto.S1.Production
