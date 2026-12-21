import ForestModels
import ForestSufficient

/-! Check every admissible counter, including the upper endpoint of the
entry condition. The interval decision uses no iteration over input words. -/
namespace Makoto.S1.Forest
open Projection

theorem Shape.necessary {q : Shape} (bound : q.Bounded) (valid : Valid q.core) : q.Safe := by
  obtain ⟨_,limit,_,inv,code⟩ := bound
  have rows := (ArrayCall.valid_append.mp valid).2
  unfold Shape.caller at rows
  unfold Shape.Safe
  cases f : q.form with
  | straight l =>
    rw [f] at rows limit
    refine ⟨True.intro,fun k hk => Code.necessary code rows (straight_reach ?_ limit)⟩
    exact Nat.le_of_lt_succ hk
  | loop l v =>
    rw [f] at rows limit inv
    obtain ⟨control,calls⟩ := ArrayCall.valid_append.mp rows
    refine ⟨?_,fun k hk => Code.necessary code calls (loop_reach hk inv limit)⟩
    have val := Multi.full (before q.sizes l)
    obtain ⟨_,eq,init⟩ := before_facts val (Nat.le_refl l) limit
    have le := (valid_cons.mp control).1 _ (init_iff.mpr (init 0))
    change (Multi.envOf (before q.sizes l)).ints (q.sizes.length+2) ≤ ↑v at le
    rw [eq] at le
    exact Int.ofNat_le.mp le
  | recur l =>
    rw [f] at rows limit
    have calls := (ArrayCall.valid_append.mp (ArrayCall.valid_append.mp rows).1).2
    exact ⟨True.intro,fun _ hk => Code.necessary code calls (rec_reach hk limit)⟩

theorem Shape.iff_safe {q : Shape} (bound : q.Bounded) : Valid q.core ↔ q.Safe :=
  ⟨Shape.necessary bound,Shape.sufficient bound⟩

end Makoto.S1.Forest
