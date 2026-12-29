import HostCellEntryDistance

/-! From every reachable phase a postcondition-satisfying return
    can be reached within the remaining allowance. The result may
    depend on the order in which the scheduler runs the tasks. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

namespace Dispatch
namespace Rules

open HostReserve.VC (Input actual boot)

variable {input : HostReserve.VC.Input} {inv : Contract obs} {rest : Driver obs}
  {tags : WorkerTags}

variable {rates : Nat → Nat}

open Tasks.Bound (spends ranked finishes)

open Mutex.Accept.Joined (Path prepend)
open Tasks.Bound (remaining initialCost decreases)

variable [Meaning] {x y : Phase obs}

theorem residual (h : Opening p a q f c t) (safe : Scheduled p a inv rest tags f q)
    (cheap : Downs p a inv rest rates) (path : Path (Step p f a rest) (origin a f c t) k y) :
    Reach p f a rest (origin a f c t) y ∧
    k + distance a.budget rates q y ≤ a.fuel + price a.budget rates q := by
  induction path with
  | here => exact ⟨.refl,by simp [origin,distance]⟩
  | more _ go ih =>
    have lt := descent h safe cheap ih.1 go
    exact ⟨.more ih.1 go,by omega⟩

theorem completion (h : Opening p a q f c t) (safe : Scheduled p a inv rest tags f q)
    (cheap : Downs p a inv rest rates) (reach : Reach p f a rest (origin a f c t) x)
    (room : distance a.budget rates q x ≤ n) :
    ∃ j v, j ≤ n ∧ Path (Step p f a rest) x j (.jobs (.exit v)) ∧
      ∀ store, Promises p f a.args store v := by
  induction n generalizing x with
  | zero =>
    have stuck : ∀ y, ¬ Step p f a rest x y := by
      intro y go
      have := descent h safe cheap reach go
      omega
    have ok := h.progress safe reach
    obtain ⟨v,rfl⟩ := ok.2.2.1.mp stuck
    exact ⟨0,v,by omega,.here,ok.2.2.2 v rfl⟩
  | succ n ih =>
    by_cases go : ∃ y, Step p f a rest x y
    · obtain ⟨y,moved⟩ := go
      have := descent h safe cheap reach moved
      obtain ⟨j,v,le,tail,post⟩ := ih (.more reach moved) (by omega)
      exact ⟨j+1,v,by omega,prepend moved tail,post⟩
    · have ok := h.progress safe reach
      obtain ⟨v,rfl⟩ := ok.2.2.1.mp (fun y step => go ⟨y,step⟩)
      exact ⟨0,v,by omega,.here,ok.2.2.2 v rfl⟩

#print axioms residual
#print axioms completion

end Rules

end Dispatch

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
