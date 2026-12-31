import TaskTermination

/-! Count only running steps after a return is enabled. The entry
    thread cannot participate in these steps. No fairness or
    assumption that the remaining workers must return is needed. -/
namespace Makoto.S1.Tasks.Shutdown
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {Q V F : Type} [DecidableEq V] {m : Machine Q V F}
    {r u v : Pool Q V} {n k : Nat} {x : V} {f : F} {out : State Q V F}

def Enabled (m : Machine Q V F) (r : Pool Q V) (x : V) :=
  Step m (.running r) (.exit x)

def Other (m : Machine Q V F) (r u : Pool Q V) :=
  ∃ i tag q, i ≠ mainId ∧ r.tasks.read i = some (.live tag q) ∧
    Fire m r i tag (m.dispatch q) (.running u)

inductive Delay (m : Machine Q V F) : Nat → Pool Q V → Pool Q V → Prop where
  | nil {r : Pool Q V} : Delay m 0 r r
  | cons {n : Nat} {r u v : Pool Q V} (first : Other m r u) (later : Delay m n u v) : Delay m (n+1) r v

theorem main (ok : Enabled m r x) :
    ∃ tag q, r.tasks.read mainId = some (.live tag q) ∧ m.dispatch q = .ret x := by
  cases ok with
  | schedule live fire =>
    generalize h : m.dispatch _ = a at fire
    cases fire with
    | exit who => subst who; exact ⟨_,_,live,h⟩

theorem same (one : Enabled m r x) {y : V} (two : Enabled m r y) : x = y := by
  obtain ⟨t,q,here,ret⟩ := main one
  obtain ⟨u,w,there,gives⟩ := main two
  cases here.symm.trans there
  cases ret.symm.trans gives
  rfl

theorem worker (ok : Enabled m r x) (step : Step m (.running r) (.running u)) : Other m r u := by
  obtain ⟨_,_,root,ret⟩ := main ok
  cases step with
  | @schedule _ i tag q _ live fire =>
    refine ⟨i,tag,q,?_,live,fire⟩
    intro eq
    subst i
    cases root.symm.trans live
    rw [ret] at fire
    cases fire with
    | finish ne => exact ne rfl

theorem stepOf (one : Other m r u) : Step m (.running r) (.running u) := by
  obtain ⟨_,_,_,_,live,fire⟩ := one
  exact .schedule live fire

theorem reach (path : Delay m n r u) : Reachable m (.running r) (.running u) := by
  suffices ∀ start, Reachable m start (.running r) → Reachable m start (.running u) from this _ .refl
  induction path with
  | nil => exact fun _ ok => ok
  | cons one _ ih => exact fun _ ok => ih _ (.step ok (stepOf one))

theorem shorter (path : Delay m n r u) (le : k ≤ n) : ∃ t, Delay m k r t := by
  induction path generalizing k with
  | nil => obtain rfl := Nat.eq_zero_of_le_zero le; exact ⟨_,.nil⟩
  | cons one _ ih =>
    cases k with
    | zero => exact ⟨_,.nil⟩
    | succ k =>
      obtain ⟨t,h⟩ := ih (Nat.le_of_succ_le_succ le)
      exact ⟨t,.cons one h⟩

#print axioms main
#print axioms same
#print axioms worker
#print axioms stepOf
#print axioms reach
#print axioms shorter
end Makoto.S1.Tasks.Shutdown
