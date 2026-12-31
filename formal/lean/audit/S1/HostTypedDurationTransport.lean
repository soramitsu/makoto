import HostTypedDurationLimit
import HostMixedReach

/-! A task renaming can identify states. Preserve and reflect
    bounds and local choice by replaying each step in both
    directions. Injectivity and finite fibers are unnecessary. -/
namespace Makoto.S1.Tasks.Duration
open Selection.Terminal.Search
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {Q V F : Type} [DecidableEq V] {m : Machine Q V F}
    {s t u : State Q V F} {r : Pool Q V} {n k : Nat} {test : V → Prop}

open Transport
variable {P : Type} {d : Machine P V F} {f : Q → P}

theorem rename (h : Agrees f m d) :
    Bound.finishes d test n (state f s) ↔ Bound.finishes m test n s := by
  induction n generalizing s with
  | zero => cases s <;> rfl
  | succ n ih =>
    cases s with
    | exit | fault => rfl
    | running r =>
      constructor
      · rintro ⟨⟨x,move⟩,all⟩
        obtain ⟨y,go,_⟩ := (steps (src := .running r) h).mp move
        exact ⟨⟨y,go⟩,fun t act => ih.mp (all _ ((steps h).mpr ⟨t,act,rfl⟩))⟩
      rintro ⟨⟨x,move⟩,all⟩
      refine ⟨⟨_,(steps h).mpr ⟨_,move,rfl⟩⟩,?_⟩
      intro t act
      obtain ⟨y,go,rfl⟩ := (steps (src := .running r) h).mp act
      exact ih.mpr (all y go)

theorem limited (h : Agrees f m d) :
    Limited d test (state f s) ↔ Limited m test s :=
  exists_congr fun _ => rename h

theorem move (h : Agrees f m d) : Choice d test (state f s) ↔ Choice m test s := by
  constructor
  · intro choose a run enabled bad
    have path := (reached h).mpr ⟨_,run,rfl⟩
    obtain ⟨t,go⟩ := enabled
    have act := (steps h).mpr ⟨_,go,rfl⟩
    obtain ⟨u,step,no⟩ := choose (pool f a) path ⟨_,act⟩ (fun ok => bad ((limited h).mp ok))
    obtain ⟨v,fired,rfl⟩ := (steps (src := .running a) h).mp step
    exact ⟨v,fired,fun ok => no ((limited h).mpr ok)⟩
  intro choose a run enabled bad
  obtain ⟨t,prior,eq⟩ := (reached h).mp run
  cases t <;> cases eq
  next r =>
    obtain ⟨_,fired⟩ := enabled
    obtain ⟨v,act,_⟩ := (steps (src := .running r) h).mp fired
    obtain ⟨u,go,no⟩ := choose r prior ⟨v,act⟩ (fun ok => bad ((limited h).mpr ok))
    exact ⟨_,(steps h).mpr ⟨_,go,rfl⟩,fun ok => no ((limited h).mp ok)⟩

theorem start {i : Nat} {q : Q} (h : Agrees f m d) :
    Choice d test (initial i (f q)) ↔ Choice m test (initial i q) := by
  have eq : state f (initial i q : State Q V F) = initial i (f q) := by
    simp only [initial,state,pool,extendJobs]
    rfl
  rw [← eq,move h]

#print axioms rename
#print axioms limited
#print axioms move
#print axioms start
end Makoto.S1.Tasks.Duration
