import HostGrantedPaths

/-! Prefix safety includes all interleavings. Every projected edge
    preserves the original inventory. Every exit reached inside
    the window may drop its roots in any order. No progress beyond
    the checked horizon or termination of the listener is required. -/
namespace Makoto.S1.Raw.Full.SharedHeap.Schedule.Lifetime.Sweep.Window
open Tasks.Selection.Terminal.Search
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {Q V F : Type} {a r : Tasks.Pool Q V} {policy : Policy Q V} {o : Heap.Oracle}
    {m : Tasks.Machine Q V F} {b : Answers Q V F} {test : V → Bool}
    {s t u : State} {x y : Tasks.State Q V F} {q : Q} {root n k : Nat} {v : V}
open HostLive.StaticFlow.CellStep.Mutex.Accept.Joined (Path)
variable [DecidableEq V]

structure Safe (m : Tasks.Machine Q V F) (policy : Policy Q V) (o : Heap.Oracle)
    (test : V → Bool) (n root : Nat) (q : Q) (s : State) : Prop where
  coverage : ∀ k ≤ n, ∀ x, Path (Tasks.Step m) (Tasks.initial root q) k x ↔
    ∃ t, History m policy o root q s k x t
  noFault : ∀ k ≤ n, ∀ why, ¬ Path (Tasks.Step m) (Tasks.initial root q) k (.fault why)
  conserved : ∀ k x t, History m policy o root q s k x t → Kept s t
  live : ∀ k ≤ n, ∀ r t, History m policy o root q s k (.running r) t →
    Payload.Holds policy.view policy.read t r
  progress : ∀ k < n, ∀ r t, History m policy o root q s k (.running r) t →
    (∃ y, Tasks.Step m (.running r) y) ∧ ∀ y, Tasks.Step m (.running r) y →
      ∃ u, after policy o t r y = some u ∧ History m policy o root q s (k+1) y u
  done : ∀ k < n, ∀ r t v, History m policy o root q s k (.running r) t →
    Tasks.Step m (.running r) (.exit v) →
    Allowed policy r ∧ policy.view.result v = [] ∧ test v = true ∧
      ∀ order, order.Perm t.roots → ∃ u, run t order = some u ∧ Closed t u ∧
        Balance t u (Payload.Inventory.inspect policy.view policy.read r) []

theorem sound (ok : Exact m b) (good : Good s)
    (yes : check m b policy o test n (Tasks.initial root q) s = true) :
    Safe m policy o test n root q s := by
  have held : ∀ k ≤ n, ∀ r t, History m policy o root q s k (.running r) t →
      Payload.Holds policy.view policy.read t r :=
    fun _ le _ _ h => accounting (conserved good (tracked h).1).1 (residual ok yes h le)
  refine ⟨fun _ le _ => cover ok yes le,?_,fun _ _ _ path => conserved good (tracked path).1,
    held,fun _ lt _ _ h => extendsAt ok yes h lt,?_⟩
  · intro k le why path
    obtain ⟨_,lift⟩ := (cover ok yes le).mp path
    have impossible := residual ok yes lift le
    simp only [check] at impossible
    contradiction
  intro k lt r t v prior go
  obtain ⟨_,op,next⟩ := (extendsAt ok yes prior lt).2 _ go
  have accepted := residual ok yes next lt
  simp only [check,Bool.and_eq_true,List.isEmpty_iff] at accepted
  simp only [after] at op
  split at op
  · exact ⟨(allowed (project (tracked prior).1)).mp (by assumption),accepted.1.2,accepted.1.1,
      fun _ order => drain (held k (Nat.le_of_lt lt) r t prior) order⟩
  contradiction

#print axioms sound
end Makoto.S1.Raw.Full.SharedHeap.Schedule.Lifetime.Sweep.Window
