import WindowsOracleChecked

/-! A concrete run shares its draw cursor across all threads. Every
    concrete seed and every oracle reach a leaf without changing
    the order of requests or dropping the remaining scripts. -/
namespace Makoto.S1.Cooperative.Network.Draws
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
variable {C V : Type}

variable [DecidableEq V] {cur : Raw.Cursor C} {p : Schema.Program}
    {b : Raw.Budget} {c : Codes V} {s : System C V} {data : Inputs V}
    {fuel : Nat} {leaves : List (Leaf C V)}
variable {alloc : Nat → Bool} {n : Nat} {z : Leaf C V}

def erase (z : Leaf C V) : Leaf C V := {z with state := Explore.hide z.state}

theorem coverage (ok : tree cur p b c fuel data (Explore.hide s) = some leaves)
    (alloc : Nat → Bool) (n : Nat) :
    ∃ z, play cur p b c fuel data s alloc n = some z ∧ erase z ∈ leaves := by
  induction fuel generalizing data s n leaves with
  | zero =>
    rw [tree,show (Explore.hide s).pool.stop = s.pool.stop from rfl] at ok
    cases h : s.pool.stop <;> rw [h] at ok <;> try contradiction
    cases Option.some.inj ok
    exact ⟨⟨s,data,[],[]⟩,by rw [play,h],.head _⟩
  | succ k ih =>
    cases h : s.pool.stop with
    | live =>
      obtain ⟨d,hit,more,next,keep⟩ := descend h ok (alloc n)
      obtain ⟨last,played,mem⟩ := ih next (n+d.bit.toList.length)
      refine ⟨prepend s.pool.current.id d.bit last,?_,keep _ mem⟩
      simp [play,h,hit,played]
    | returned v =>
      rw [tree,show (Explore.hide s).pool.stop = .returned v from h] at ok
      cases Option.some.inj ok
      exact ⟨⟨s,data,[],[]⟩,by rw [play,h],.head _⟩
    | _ =>
      rw [tree,show (Explore.hide s).pool.stop = s.pool.stop from rfl,h] at ok
      contradiction

#print axioms coverage
end Makoto.S1.Cooperative.Network.Draws
