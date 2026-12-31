import HostTypedStreamState

/-! A finite step clock observes a finite prefix of the same infinite
    stream. Its result is independent of all later answers, including
    a replacement suffix that disagrees with the original oracle. -/
namespace Makoto.S1.Cooperative.Network.Typed.Charge.Stream
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Schema.Program}
    {c : Codes V} {s : System C V} {a : Answer V}
variable [DecidableEq V] {xs : List (Answer V)} {fid depth n m k : Nat} {seed : Seed}
    {read : Nat → Answer V}

def result (cur : Raw.Cursor C) (p : Schema.Program) (depth : Nat) (c : Codes V)
    (fid : Nat) (seed : Seed) (read : Nat → Answer V) (k : Nat) :=
  run cur p ⟨k,depth⟩ c (initial cur p fid seed) (history read (8*k+3))

theorem stops (cur : Raw.Cursor C) (p : Schema.Program) (depth : Nat) (c : Codes V)
    (fid : Nat) (seed : Seed) (read : Nat → Answer V) (k : Nat) :
    (result cur p depth c fid seed read k).pool.stop ≠ .live :=
  Registry.Fuel.termination (by simp [length])

theorem sufficient (long : 8*k+3 ≤ m)
    (cur : Raw.Cursor C) (p : Schema.Program) (depth : Nat) (c : Codes V)
    (fid : Nat) (seed : Seed) (read : Nat → Answer V) (rest : List (Answer V)) :
    run cur p ⟨k,depth⟩ c (initial cur p fid seed) (history read m ++ rest) =
      result cur p depth c fid seed read k := by
  obtain ⟨ys,eq⟩ := extension read long
  rw [eq,List.append_assoc]
  exact Registry.Fuel.stable (by simp [length])

theorem atHalt (halt : (state cur p depth c fid seed read n).pool.stop ≠ .live)
    (k : Nat) :
    let z := state cur p depth c fid seed read n
    let out := result cur p depth c fid seed read k
    (out.pool.stop = .fault .steps ↔ k < z.pool.spent) ∧
    (z.pool.spent ≤ k → out = z) := by
  let h := max n (8*k+3)
  have later := sufficient (m := h) (k := k) (Nat.le_max_right _ _) cur p depth c fid seed read []
  rw [List.append_nil] at later
  have observed := (clock cur p depth c fid seed read h k).2
  rw [later,finalAt halt (Nat.le_max_left _ _ : n ≤ h)] at observed
  exact observed

theorem recovered (other : (result cur p depth c fid seed read k).pool.stop ≠ .fault .steps) :
    state cur p depth c fid seed read (8*k+3) = result cur p depth c fid seed read k := by
  obtain ⟨_,fault,paid⟩ := clock cur p depth c fid seed read (8*k+3) k
  exact (paid (Nat.le_of_not_gt (fun low => other (fault.mpr low)))).symm

theorem increasing (other : (result cur p depth c fid seed read k).pool.stop ≠ .fault .steps)
    (more : k ≤ m) :
    result cur p depth c fid seed read m = result cur p depth c fid seed read k := by
  have done : (state cur p depth c fid seed read (8*k+3)).pool.stop ≠ .live := by
    rw [recovered other]
    exact stops _ _ _ _ _ _ _ _
  have old := atHalt done k
  have new := atHalt done m
  dsimp only at old new
  rw [recovered other] at old new
  exact new.2 (Nat.le_trans (Nat.le_of_not_gt (fun low => other (old.1.mpr low))) more)

#print axioms stops
#print axioms sufficient
#print axioms atHalt
#print axioms recovered
#print axioms increasing
end Makoto.S1.Cooperative.Network.Typed.Charge.Stream
