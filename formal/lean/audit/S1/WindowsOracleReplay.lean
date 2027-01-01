import WindowsOracleCoverage
import WindowsOracleCapacity

/-! The source interpreter independently reads the same scripts
    at the same draw indices. Extract the actual answer sequence and
    count the spawns fetched on it, including refused launches. -/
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

def sourceLeaf (cur : Raw.Cursor C) (t : Leaf C V) : Leaf Raw.Block V :=
  ⟨observe cur t.state,t.rest,t.order,t.bits⟩

theorem sourcePlay (ok : play cur p b c fuel data s alloc n = some z) :
    play Raw.source p b c fuel data (observe cur s) alloc n = some (sourceLeaf cur z) := by
  have stop : (observe cur s).pool.stop = s.pool.stop := rfl
  induction fuel generalizing data s n z with
  | zero =>
    rw [play] at ok
    rw [play,stop]
    cases h : s.pool.stop <;> rw [h] at ok <;> try contradiction
    cases Option.some.inj ok; rfl
  | succ fuel ih =>
    rw [play] at ok
    rw [play,stop]
    cases h : s.pool.stop <;> rw [h] at ok <;> try contradiction
    case returned => cases Option.some.inj ok; rfl
    case live =>
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.map_eq_some_iff] at ok
      obtain ⟨d,selected,child,ran,rfl⟩ := ok
      have after := ih ran rfl
      rw [simulation] at after
      have same : pick Raw.source p (observe cur s) data (alloc n) = some d := by
        rw [pick,sourceChoices]; exact selected
      simp only [same,Option.bind_eq_bind,Option.bind_some,after,Option.map_some]
      rfl

def draws (cur : Raw.Cursor C) (p : Schema.Program) (b : Raw.Budget) (c : Codes V) :
    System C V → List (Answer V) → Nat
  | _,[] => 0
  | s,a::xs =>
    (if forks cur p s then 1 else 0) + draws cur p b c (tick cur p b c s a) xs

theorem replay (ok : play cur p b c fuel data s alloc n = some z) :
    ∃ xs, Explore.Route cur p b c s z.order xs z.state ∧
      draws cur p b c s xs = z.bits.length := by
  induction fuel generalizing data s n z with
  | zero =>
    rw [play] at ok
    cases h : s.pool.stop <;> rw [h] at ok <;> try contradiction
    cases Option.some.inj ok
    exact ⟨[],.done h,rfl⟩
  | succ fuel ih =>
    rw [play] at ok
    cases h : s.pool.stop <;> rw [h] at ok <;> try contradiction
    case returned => cases Option.some.inj ok; exact ⟨[],.done h,rfl⟩
    case live =>
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.map_eq_some_iff] at ok
      obtain ⟨d,selected,child,ran,rfl⟩ := ok
      obtain ⟨ys,route,count⟩ := ih ran
      refine ⟨d.answer::ys,.step h route,?_⟩
      rw [draws,count,← drawCount (picked selected).1]
      simp only [prepend,List.length_append]
      cases d.bit <;> rfl

#print axioms sourcePlay
#print axioms replay
end Makoto.S1.Cooperative.Network.Draws
