import TaskSelectionVerdict

/-! A segment may end at a checked scheduler invariant. Entering
    a new segment requires a strictly positive allowance. Faults
    and unsupported replies are never treated as an invariant. -/
namespace Makoto.S1.Tasks.Selection.Terminal.Search.Renew
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {Q V F : Type} {m : Machine Q V F} {b : Answers Q V F}
    {x y : State Q V F} {r : Pool Q V} {n : Nat} {test : V → Bool} {cut : Pool Q V → Bool}


def segment (m : Machine Q V F) (b : Answers Q V F) (test : V → Bool) (cut : Pool Q V → Bool) :
    Nat → State Q V F → Option Bool
  | _,.exit v => some (test v)
  | _,.fault _ => some false
  | 0,.running r => some (cut r)
  | n+1,.running r => do
    let xs ← turns m b r (List.range r.tasks.next)
    if xs.isEmpty then return false
    every (segment m b test cut n) xs

def Closed (m : Machine Q V F) (b : Answers Q V F) (test : V → Bool) (cut : Pool Q V → Bool) :=
  ∀ r, Bounded (.running r : State Q V F) → cut r = true →
    ∃ n, segment m b test cut (n+1) (.running r) = some true

def Ready (m : Machine Q V F) (b : Answers Q V F) (test : V → Bool) (cut : Pool Q V → Bool)
    (x : State Q V F) := Bounded x ∧ ∃ n, segment m b test cut (n+1) x = some true

theorem renew (closed : Closed m b test cut) (finite : Bounded x)
    (pass : segment m b test cut n x = some true) : Ready m b test cut x := by
  refine ⟨finite,?_⟩
  cases n with
  | succ k => exact ⟨k,pass⟩
  | zero =>
    cases x with
    | running r => exact closed r finite (Option.some.inj pass)
    | fault => simp [segment] at pass
    | exit v => exact ⟨0,pass⟩

variable [DecidableEq V]

theorem branches (exact : Exact m b) (finite : Bounded (.running r : State Q V F))
    (ok : segment m b test cut (n+1) (.running r) = some true) :
    (∃ y, Step m (.running r) y) ∧
    ∀ y, Step m (.running r) y → segment m b test cut n y = some true := by
  simp only [segment,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨xs,made,yes⟩ := ok
  cases xs with
  | nil => simp at yes
  | cons z zs =>
    have steps := fun y => successors (out := y) exact finite made
    exact ⟨⟨z,(steps z).mp (.head _)⟩,fun y go => allTrue.mp yes y ((steps y).mpr go)⟩

theorem nextReady (exact : Exact m b) (closed : Closed m b test cut)
    (ready : Ready m b test cut x) (step : Step m x y) : Ready m b test cut y := by
  obtain ⟨finite,k,checked⟩ := ready
  cases x with
  | running r =>
    exact renew closed (preserve finite step) ((branches exact finite checked).2 _ step)
  | fault | exit => cases step

theorem sustained (exact : Exact m b) (closed : Closed m b test cut)
    (first : Ready m b test cut x) (path : Reachable m x y) :
    Ready m b test cut y := by
  induction path with
  | refl => exact first
  | step _ go ih => exact nextReady exact closed ih go

#print axioms renew
#print axioms branches
#print axioms nextReady
#print axioms sustained
end Makoto.S1.Tasks.Selection.Terminal.Search.Renew
