import HostPayloadFollow

/-! Lift every reachable scheduler prefix to the evolving ownership
    table. The same pool may be reached through different histories.
    Conservation holds on every lift and every enabled step extends it. -/
namespace Makoto.S1.Raw.Full.SharedHeap.Schedule.Lifetime.Sweep
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

variable {s t u : State} {order : List Nat} {i : Nat}

open Tasks.Selection.Terminal.Search
variable {Q V F : Type} {a z : Tasks.Pool Q V} {policy : Policy Q V} {o : Heap.Oracle}
    {m : Tasks.Machine Q V F} {b : Answers Q V F} {test : V → Bool}
    {x y : Tasks.State Q V F} {q : Q} {root n : Nat} {v : V}

variable [DecidableEq V]

inductive Track (m : Tasks.Machine Q V F) (policy : Policy Q V) (o : Heap.Oracle)
    (root : Nat) (q : Q) (s : State) : Tasks.State Q V F → State → Prop where
  | start : Track m policy o root q s (Tasks.initial root q) s
  | next {a : Tasks.Pool Q V} {y : Tasks.State Q V F} {t u : State} (prior : Track m policy o root q s (.running a) t)
      (go : Tasks.Step m (.running a) y) (effect : after policy o t a y = some u) :
      Track m policy o root q s y u

theorem project (path : Track m policy o root q s x t) :
    Tasks.Reachable m (Tasks.initial root q) x := by
  induction path with
  | start => exact .refl
  | next _ go _ ih => exact .step ih go

theorem conserved (good : Good s) (path : Track m policy o root q s x t) : Kept s t := by
  induction path with
  | start => exact ⟨good,.refl _⟩
  | @next r y w u _ _ effect ih =>
    apply ih.trans
    cases y with
    | fault => contradiction
    | running => exact kept ih.1 effect
    | exit =>
      simp only [after] at effect
      split at effect
      · exact (ledger ih.1 effect).1
      · contradiction

theorem residual (ok : Exact m b)
    (yes : check m b policy o test n (Tasks.initial root q) s = true)
    (path : Track m policy o root q s x t) :
    ∃ k, k ≤ n ∧ check m b policy o test k x t = true := by
  induction path with
  | start => exact ⟨n,Nat.le_refl n,yes⟩
  | next prior go effect ih =>
    obtain ⟨k,le,h⟩ := ih
    cases k with
    | zero => contradiction
    | succ k =>
      obtain ⟨_,op,checked⟩ := (fired ok (bounded (project prior)) h).2 _ go
      cases Option.some.inj (op.symm.trans effect)
      exact ⟨k,by omega,checked⟩

theorem extend (ok : Exact m b)
    (yes : check m b policy o test n (Tasks.initial root q) s = true)
    (path : Track m policy o root q s (.running a) t)
    (go : Tasks.Step m (.running a) y) :
    ∃ u, after policy o t a y = some u ∧ Track m policy o root q s y u := by
  obtain ⟨k,_,h⟩ := residual ok yes path
  cases k with
  | zero => contradiction
  | succ k =>
    obtain ⟨_,op,_⟩ := (fired ok (bounded (project path)) h).2 _ go
    exact ⟨_,op,.next path go op⟩

theorem covered (ok : Exact m b)
    (yes : check m b policy o test n (Tasks.initial root q) s = true) :
    Tasks.Reachable m (Tasks.initial root q) x ↔ ∃ t, Track m policy o root q s x t := by
  refine ⟨?_,fun ⟨_,path⟩ => project path⟩
  intro prior
  induction prior with
  | refl => exact ⟨s,.start⟩
  | step prior go ih =>
    obtain ⟨_,path⟩ := ih
    cases go with
    | schedule active act =>
      obtain ⟨u,_,p⟩ := extend ok yes path (.schedule active act)
      exact ⟨u,p⟩

#print axioms project
#print axioms conserved
#print axioms residual
#print axioms extend
#print axioms covered
end Makoto.S1.Raw.Full.SharedHeap.Schedule.Lifetime.Sweep
