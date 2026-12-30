import HostGrantedWindow

/-! Reconstruct the shared-heap history of any scheduler path
    within the checked window, including histories that reach the
    same task table in different orders. -/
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

inductive History (m : Tasks.Machine Q V F) (policy : Policy Q V) (o : Heap.Oracle)
    (root : Nat) (q : Q) (s : State) : Nat → Tasks.State Q V F → State → Prop where
  | start : History m policy o root q s 0 (Tasks.initial root q) s
  | next {a : Tasks.Pool Q V} {y : Tasks.State Q V F} {t u : State} {k : Nat}
      (prior : History m policy o root q s k (.running a) t)
      (go : Tasks.Step m (.running a) y) (effect : after policy o t a y = some u) :
      History m policy o root q s (k+1) y u

theorem tracked (path : History m policy o root q s k x t) :
    Track m policy o root q s x t ∧ Path (Tasks.Step m) (Tasks.initial root q) k x := by
  induction path with
  | start => exact ⟨.start,.here⟩
  | next _ go effect ih => exact ⟨.next ih.1 go effect,.more ih.2 go⟩

variable (ok : Exact m b)
    (yes : check m b policy o test n (Tasks.initial root q) s = true)

include ok yes

theorem residual (path : History m policy o root q s k x t) (room : k ≤ n) :
    check m b policy o test (n-k) x t = true := by
  induction path with
  | start => exact yes
  | @next r y z u l prior go effect ih =>
    have paid := ih (by omega)
    rw [show n-l = (n-(l+1))+1 by omega] at paid
    obtain ⟨_,op,rest⟩ := (permitted ok (bounded (project (tracked prior).1)) paid).2 _ go
    cases Option.some.inj (op.symm.trans effect)
    exact rest

theorem cover (room : k ≤ n) :
    Path (Tasks.Step m) (Tasks.initial root q) k x ↔
      ∃ t, History m policy o root q s k x t := by
  refine ⟨?_,fun ⟨_,path⟩ => (tracked path).2⟩
  intro path
  induction path with
  | here => exact ⟨s,.start⟩
  | @more k y z _ go ih =>
    obtain ⟨_,prior⟩ := ih (by omega)
    have paid := residual ok yes prior (by omega)
    rw [show n-k = (n-(k+1))+1 by omega] at paid
    cases go with
    | schedule active fired =>
      obtain ⟨_,op,_⟩ := (permitted ok (bounded (project (tracked prior).1)) paid).2 _
        (.schedule active fired)
      exact ⟨_,.next prior (.schedule active fired) op⟩

theorem extendsAt (path : History m policy o root q s k (.running r) t) (room : k < n) :
    (∃ y, Tasks.Step m (.running r) y) ∧
      ∀ y, Tasks.Step m (.running r) y →
        ∃ u, after policy o t r y = some u ∧ History m policy o root q s (k+1) y u := by
  have paid := residual ok yes path (by omega)
  rw [show n-k = (n-(k+1))+1 by omega] at paid
  obtain ⟨go,next⟩ := permitted ok (bounded (project (tracked path).1)) paid
  refine ⟨go,fun y step => ?_⟩
  obtain ⟨u,op,_⟩ := next _ step
  exact ⟨u,op,.next path step op⟩

#print axioms tracked
#print axioms residual
#print axioms cover
#print axioms extendsAt
end Makoto.S1.Raw.Full.SharedHeap.Schedule.Lifetime.Sweep.Window
