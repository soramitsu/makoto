import HostPayloadHistory

/-! At return only the main task may be present. Every occupied
    registry slot must be authorized for release. All projected roots,
    including those in cell payloads, are then dropped. -/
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

structure Safe (m : Tasks.Machine Q V F) (policy : Policy Q V) (o : Heap.Oracle)
    (test : V → Bool) (n root : Nat) (q : Q) (s : State) : Prop where
  ends : Tasks.Bound.finishes m (fun z => test z = true) n (Tasks.initial root q)
  coverage : ∀ x, Tasks.Reachable m (Tasks.initial root q) x ↔
    ∃ t, Track m policy o root q s x t
  conserved : ∀ x t, Track m policy o root q s x t → Kept s t
  live : ∀ r t, Track m policy o root q s (.running r) t →
    Payload.Holds policy.view policy.read t r
  progress : ∀ r t y, Track m policy o root q s (.running r) t →
    Tasks.Step m (.running r) y → ∃ u, after policy o t r y = some u
  done : ∀ r t v, Track m policy o root q s (.running r) t →
    Tasks.Step m (.running r) (.exit v) →
    Allowed policy r ∧ policy.view.result v = [] ∧ test v = true ∧
      ∀ order, order.Perm t.roots → ∃ u, run t order = some u ∧ Closed t u ∧
        Balance t u (Payload.Inventory.inspect policy.view policy.read r) []

theorem held (ok : Exact m b) (good : Good s)
    (yes : check m b policy o test n (Tasks.initial root q) s = true)
    (path : Track m policy o root q s (.running a) t) :
    Payload.Holds policy.view policy.read t a := by
  obtain ⟨k,_,h⟩ := residual ok yes path
  cases k with
  | zero => contradiction
  | succ k => exact (Payload.Inventory.aligned (conserved good path).1).mp (split h).1

theorem sound (ok : Exact m b) (good : Good s)
    (yes : check m b policy o test n (Tasks.initial root q) s = true) :
    Safe m policy o test n root q s := by
  refine ⟨finishes ok (Tasks.Selection.Terminal.Search.start root q) yes,
    fun _ => covered ok yes,fun _ _ => conserved good,fun _ _ => held ok good yes,?_,?_⟩
  · intro r t y path go
    obtain ⟨_,op,_⟩ := extend ok yes path go
    exact ⟨_,op⟩
  intro r t v path go
  obtain ⟨u,op,track⟩ := extend ok yes path go
  obtain ⟨k,_,h⟩ := residual ok yes track
  simp only [check,Bool.and_eq_true,List.isEmpty_iff] at h
  simp only [after] at op
  split at op
  · exact ⟨(allowed (project path)).mp (by assumption),h.1.2,h.1.1,
      fun _ => drain (held ok good yes path)⟩
  · contradiction

#print axioms held
#print axioms sound
end Makoto.S1.Raw.Full.SharedHeap.Schedule.Lifetime.Sweep
