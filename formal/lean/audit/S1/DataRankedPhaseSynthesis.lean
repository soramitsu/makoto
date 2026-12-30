import DataRankedPhaseGrid

/-! Infer declaration levels, parameter positions and phases.
    Every declaration can select any parameter in its own list.
    Nullary declarations use slot zero. The scanner still validates
    every proposed combination against the actual program. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.Phase
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace Synthesis

def keys (f : SpecFn) := if f.params.isEmpty then [0] else f.params

def options (n : Nat) (f : SpecFn) : List Choice :=
  (List.range n).flatMap fun level => (keys f).map fun k => (level,k)

def grid (p : Program) := p.specFns.map (options p.specFns.length)

def plan (g : Grid) (trial : Nat) : Plan :=
  ⟨fun i => (pick g trial i).1,fun i => (pick g trial i).2⟩

def Eligible (p : Program) (v : Plan) :=
  ∀ i, match p.specFns[i]? with
    | some f => v.level i < p.specFns.length ∧ v.key i ∈ keys f
    | none => v.level i = 0 ∧ v.key i = 0

def discover (p : Program) (depth budget : Nat) : Option Nat :=
  let g := grid p
  (List.range (min budget (count g))).find? fun trial =>
    check p (Search.infer p (plan g trial) depth) depth

variable {p : Program} {v : Plan} {a : Nat → Nat} {n budget trial : Nat}

theorem eligible : Eligible p v ↔ Allowed (grid p) (fun i => (v.level i,v.key i)) := by
  unfold Eligible Allowed
  apply forall_congr'
  intro i
  rw [grid,List.getElem?_map]
  cases slot : p.specFns[i]? with
  | none => simp
  | some f => simp [options]

theorem within (bound : trial < count (grid p)) : Eligible p (plan (grid p) trial) :=
  eligible.mpr (legal bound)

theorem represent (ok : Eligible p v) :
    ∃ trial < count (grid p), plan (grid p) trial = v := by
  obtain ⟨j,bound,h⟩ := numbered (eligible.mp ok)
  refine ⟨j,bound,?_⟩
  simp only [plan,h]

theorem chosen (hit : discover p n budget = some trial) :
    trial < min budget (count (grid p)) ∧ Eligible p (plan (grid p) trial) ∧
    check p (Search.infer p (plan (grid p) trial) n) n = true := by
  have bound := List.mem_range.mp (List.mem_of_find?_eq_some hit)
  have pass := List.find?_some hit
  exact ⟨bound,within (Nat.lt_of_lt_of_le bound (Nat.min_le_right _ _)),pass⟩

theorem exactBudget : (discover p n budget).isSome = true ↔
    ∃ trial < min budget (count (grid p)), ∃ a, check p ⟨plan (grid p) trial,a⟩ n = true := by
  simp only [discover,List.isSome_find?,List.any_eq_true,List.mem_range,Search.exactSearch]

theorem more {larger : Nat} (ok : (discover p n budget).isSome = true) (le : budget ≤ larger) :
    (discover p n larger).isSome = true := by
  obtain ⟨j,bound,found⟩ := exactBudget.mp ok
  exact exactBudget.mpr ⟨j,by omega,found⟩

theorem sound (ok : (discover p n budget).isSome = true) :
    ∃ v a, Eligible p v ∧ check p ⟨v,a⟩ n = true := by
  obtain ⟨j,bound,a,found⟩ := exactBudget.mp ok
  exact ⟨_,a,within (Nat.lt_of_lt_of_le bound (Nat.min_le_right _ _)),found⟩

theorem complete (enough : count (grid p) ≤ budget) :
    (discover p n budget).isSome = true ↔ ∃ v a, Eligible p v ∧ check p ⟨v,a⟩ n = true := by
  refine ⟨sound,?_⟩
  rintro ⟨v,a,ok,pass⟩
  obtain ⟨j,bound,rfl⟩ := represent ok
  exact exactBudget.mpr ⟨j,by omega,a,pass⟩

theorem meaning (ok : (discover p n budget).isSome = true) :
    (∃ m, Follows p m) ∧
    ∀ M N, Follows p M → Follows p N → ∀ i xs, i < p.specFns.length →
      @Meaning.value M i xs = @Meaning.value N i xs ∧
      @Meaning.truth M i xs = @Meaning.truth N i xs := by
  obtain ⟨_,_,_,pass⟩ := sound ok
  exact ⟨⟨_,(interpreted pass).1⟩,(interpreted pass).2⟩

#print axioms eligible
#print axioms within
#print axioms represent
#print axioms chosen
#print axioms exactBudget
#print axioms more
#print axioms sound
#print axioms complete
#print axioms meaning
end Synthesis
end Makoto.S1.Raw.Full.Goal.Ranked.Phase
