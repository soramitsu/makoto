import HostReapTrace

/-! Absence, live continuations and completed values agree in both directions. -/
namespace Makoto.S1.Cooperative.Network.Registry.Simulation.Results.Reaping
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Schema.Program} {b : Raw.Budget}
    {s : Pool V} {R : Nat → V → Prop} {P : Nat → Prop}
    {x : System C V} {a : Answer V} {c : Codes V} {y : Raw.Config C}
    {t u : Table C V} {op : Op} {e : Raw.Event C}

theorem freshStart {fid : Nat} (seed : Seed) (begins : Raw.beginAt cur p fid = some y) :
    Exact (initial cur p fid seed) (first y : Table C V) := by
  refine ⟨⟨initialTable seed begins,by intro q mem; contradiction⟩,startSized y,?_⟩
  intro i _ v recorded
  simp only [Recorded,first,Tasks.Table.push,Tasks.Table.empty,Tasks.Table.put] at recorded
  split at recorded <;> cases recorded

def CompleteTable (x : System C V) (t : Table C V) :=
  t.tasks.next = x.pool.next ∧
  (∀ i q, t.tasks.read i = some (.live 0 ⟨q,none⟩) ↔ x.stack i = some q) ∧
  (∀ i v, Recorded t i v ↔ valueAt x.pool i = some v) ∧
  (∀ i, t.tasks.read i = none ↔ x.stack i = none ∧ valueAt x.pool i = none)

theorem table (same : Exact x t) : CompleteTable x t := by
  have records (i : Nat) (v : V) : Recorded t i v ↔ valueAt x.pool i = some v :=
    ⟨same.2.2 _ (Nat.zero_le _ ) _,fun got => (delivers same.1.2 i v got).1⟩
  have slots := liveSlot same.1.1
  refine ⟨same.1.1.1,slots,records,?_⟩
  intro i
  constructor
  · intro missing
    constructor
    · cases hit : x.stack i with
      | none => rfl
      | some q =>
        have conflict := (slots i q).mpr hit
        rw [missing] at conflict
        cases conflict
    cases got : valueAt x.pool i with
    | none => rfl
    | some v =>
      have conflict := (records i v).mpr got
      unfold Recorded at conflict
      rw [missing] at conflict
      cases conflict
  rintro ⟨absent,empty⟩
  cases slot : t.tasks.read i with
  | none => rfl
  | some th =>
    cases th with
    | live tag job =>
      have conflict := (allLive same.1.1 _ _ _ slot).2.2
      rw [absent] at conflict
      cases conflict
    | done tag msg =>
      obtain ⟨rfl,v,rfl⟩ := (same.2.1.2 _ _ slot).2
      have conflict := (records i v).mp slot
      rw [empty] at conflict
      cases conflict

#print axioms freshStart
#print axioms table
end Makoto.S1.Cooperative.Network.Registry.Simulation.Results.Reaping
