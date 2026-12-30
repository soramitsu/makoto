import HostTypedDurationPath
import HostTypedExitBound

/-! At every state visited by the scheduler there is a sharp
    deadline witnessed by a path to an exit, or a single trace
    that runs forever. This includes visits before the listener
    can return and does not need an assigned worker allowance. -/
namespace Makoto.S1.Tasks.Duration
open Selection.Terminal.Search
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {Q V F : Type} [DecidableEq V] {m : Machine Q V F}
    {s t u : State Q V F} {r : Pool Q V} {n k : Nat} {test : V → Prop}

def Sharp (m : Machine Q V F) (test : V → Prop) (s : State Q V F) :=
  ∃ n, (∀ k, Bound.finishes m test k s ↔ n ≤ k) ∧
    (∃ v, Path m n s (.exit v) ∧ test v) ∧
    ∀ k t, Path m k s t → k ≤ n

def Complete (m : Machine Q V F) (test : V → Prop) (s : State Q V F) :=
  Safe m test s ∧ ∀ t, Reachable m s t → (Sharp m test t ↔ ¬ Runs m t)

theorem exactDeadline (legal : Safe m test s) (choices : Choice m test s) :
    Sharp m test s ↔ ¬ Runs m s := by
  constructor
  · rintro ⟨n,eq,_⟩
    exact stops (test := test) ⟨n,(eq n).mpr (Nat.le_refl _)⟩
  intro no
  obtain ⟨n,done,least,reached⟩ := minimum ((criterion choices).mpr ⟨legal,no⟩)
  exact ⟨n,least,reached,fun _ _ path => length done path⟩

theorem complete (legal : Safe m test s) (choices : Choice m test s) :
    Complete m test s := by
  refine ⟨legal,fun _ run => exactDeadline ?_ ?_⟩
  · exact fun _ path => legal _ (Shutdown.extend run path)
  exact fun _ path => choices _ (Shutdown.extend run path)

theorem only (h : Complete m test s) (go : Reachable m s t) :
    (Sharp m test t ∧ ¬ Runs m t) ∨
      (Runs m t ∧ ∀ k, ¬ Bound.finishes m test k t) := by
  by_cases runs : Runs m t
  · exact .inr ⟨runs,fun k ok => stops (test := test) ⟨k,ok⟩ runs⟩
  exact .inl ⟨(h.2 _ go).mpr runs,runs⟩

#print axioms exactDeadline
#print axioms complete
#print axioms only
end Makoto.S1.Tasks.Duration
