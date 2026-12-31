import HostTypedStreamLimit

/-! Changing cursors preserves the two alternatives, the cutoff
    and the final task stacks up to cursor erasure. -/
namespace Makoto.S1.Cooperative.Network.Typed.Charge.Stream
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Schema.Program}
    {c : Codes V} {s : System C V} {a : Answer V}
variable [DecidableEq V] {xs : List (Answer V)} {fid depth n m k : Nat} {seed : Seed}
    {read : Nat → Answer V}

theorem states (cur : Raw.Cursor C) (p : Schema.Program) (depth : Nat) (c : Codes V)
    (fid : Nat) (seed : Seed) (read : Nat → Answer V) (n : Nat) :
    observe cur (state cur p depth c fid seed read n) =
      state Raw.source p depth c fid seed read n := by
  unfold state
  rw [Network.execution,Network.start]

theorem results (cur : Raw.Cursor C) (p : Schema.Program) (depth : Nat) (c : Codes V)
    (fid : Nat) (seed : Seed) (read : Nat → Answer V) (k : Nat) :
    observe cur (result cur p depth c fid seed read k) =
      result Raw.source p depth c fid seed read k := by
  unfold result
  rw [Network.execution,Network.start]

theorem sameForever (cur : Raw.Cursor C) (p : Schema.Program) (depth : Nat) (c : Codes V)
    (fid : Nat) (seed : Seed) (read : Nat → Answer V) :
    Forever cur p depth c fid seed read ↔ Forever Raw.source p depth c fid seed read := by
  unfold Forever
  apply forall_congr'
  intro n
  rw [← states cur]
  rfl

theorem sameFinal {t : System Raw.Block V} :
    Settled Raw.source p depth c fid seed read t ↔
      ∃ z, Settled cur p depth c fid seed read z ∧ observe cur z = t := by
  constructor
  · intro stable
    let n := 8*t.pool.spent+3
    have hit := (states cur p depth c fid seed read n).trans (stable.2.2.1 n (Nat.le_refl _))
    have done : (state cur p depth c fid seed read n).pool.stop ≠ .live :=
      fun active => stable.1 (by rw [← hit];exact active)
    exact ⟨_,settles done,hit⟩
  rintro ⟨z,stable,rfl⟩
  let n := 8*z.pool.spent+3
  have hit := (states cur p depth c fid seed read n).symm.trans
    (congrArg (observe cur) (stable.2.2.1 n (Nat.le_refl _)))
  have done : (state Raw.source p depth c fid seed read n).pool.stop ≠ .live :=
    fun active => stable.1 (by rw [hit] at active;exact active)
  exact hit ▸ settles done

#print axioms states
#print axioms results
#print axioms sameForever
#print axioms sameFinal
end Makoto.S1.Cooperative.Network.Typed.Charge.Stream
