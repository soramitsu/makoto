import TaskFairTicket

/-! Respect any enabled preferred task. A fallback may be used
    when the preferred task is absent, finished or blocked. -/
namespace Makoto.S1.Tasks.Fair
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {Q V F : Type} [DecidableEq V] {m : Machine Q V F}
    {initial : State Q V F} {r t : Pool Q V} {i j n : Nat}

def Enabled (m : Machine Q V F) (r : Pool Q V) (i : Nat) :=
  ∃ tag q out, r.tasks.read i = some (.live tag q) ∧ Fire m r i tag (m.dispatch q) out

def Moves (m : Machine Q V F) (r : Pool Q V) (i : Nat) (t : Pool Q V) :=
  ∃ tag q, r.tasks.read i = some (.live tag q) ∧ Fire m r i tag (m.dispatch q) (.running t)

theorem Moves.step (go : Moves m r i t) : Step m (.running r) (.running t) := by
  obtain ⟨_,_,live,fire⟩ := go
  exact .schedule live fire

structure Continues (m : Machine Q V F) (initial : State Q V F) : Prop where
  progress : ∀ r, Reachable m initial (.running r) → ∃ z, Step m (.running r) z
  running : ∀ z, Reachable m initial z → ∃ r, z = .running r

theorem Continues.enabled (h : Continues m initial) (seen : Reachable m initial (.running r)) :
    ∃ i, Enabled m r i := by
  obtain ⟨z,step⟩ := h.progress r seen
  cases step with
  | schedule live fire => exact ⟨_,_,_,_,live,fire⟩

theorem Continues.choose (h : Continues m initial) (seen : Reachable m initial (.running r))
    (want : Nat) : ∃ pick t, Moves m r pick t ∧ (Enabled m r want → pick = want) := by
  have select : ∃ i, Enabled m r i ∧ (Enabled m r want → i = want) := by
    by_cases good : Enabled m r want
    · exact ⟨want,good,fun _ => rfl⟩
    obtain ⟨j,can⟩ := h.enabled seen
    exact ⟨j,can,fun e => (good e).elim⟩
  obtain ⟨i,⟨tag,q,z,live,fire⟩,prior⟩ := select
  obtain ⟨t,rfl⟩ := h.running z (.step seen (.schedule live fire))
  exact ⟨i,t,⟨tag,q,live,fire⟩,prior⟩

#print axioms Moves.step
#print axioms Continues.enabled
#print axioms Continues.choose
end Makoto.S1.Tasks.Fair
