import HostCellEntryTrail

/-! Safety for the combined execution. A live state has a successor.
    The only terminal states are task results meeting the source
    postcondition. This assertion does not imply termination. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

variable {u : HostBox.Memory obs} {z : Raw.Config Raw.Window} {rest : Driver obs}
variable {x y : Phase obs} {out : PoolState obs}
variable {inv : Contract obs} {tags : WorkerTags}

def Post [Meaning] (p : Schema.Program) (f : Func) (a : HostBox.Request obs)
    (rest : Driver obs) (x : Phase obs) :=
  x ≠ .refused ∧ (∀ why, x ≠ .jobs (.fault why)) ∧
    ((∀ y, ¬ Step p f a rest x y) ↔ ∃ v, x = .jobs (.exit v)) ∧
    ∀ v, x = .jobs (.exit v) → ∀ t, Promises p f a.args t v

variable [Meaning]

theorem Opening.progress (h : Opening p a q f c t)
    (safety : Scheduled p a inv rest tags f q)
    (path : Reach p f a rest (origin a f c t) x) : Post p f a rest x := by
  have good := h.trail path
  cases x with
  | refused => exact False.elim good
  | core n z u =>
    refine ⟨by simp,by simp,⟨?_,?_⟩,by simp⟩
    · intro stuck
      cases n with
      | zero => exact False.elim (stuck _ .spent)
      | succ => exact False.elim (stuck _ .core)
    · rintro ⟨_,bad⟩
      contradiction
  | jobs out =>
    obtain ⟨_,progress,safe,result⟩ := safety out good
    refine ⟨by simp,fun why eq => safe why (Phase.jobs.inj eq),⟨?_,?_⟩,
      fun v eq => result v (Phase.jobs.inj eq)⟩
    · intro stuck
      cases out with
      | fault why => exact False.elim (safe why rfl)
      | exit v => exact ⟨v,rfl⟩
      | running r =>
        obtain ⟨y,go⟩ := progress.2.2
        exact False.elim (stuck _ (.jobs go))
    · rintro ⟨v,eq⟩ y step
      cases Phase.jobs.inj eq
      cases step with
      | jobs go => cases go

theorem system (decoded : Raw.decodeAll bs = some p) (ok : AllGoals p a inv rest tags) :
    (∀ z, Raw.Represents bs z ↔ z = p) ∧
    ∃ f c t q, Opening p a q f c t ∧ Static.Admissible p f a.args ∧ Requires p f a.args ∧
      Inventory a f t q.data ∧
      (∀ out, Reach p f a rest (origin a f c t) (.jobs out) ↔
        Tasks.Reachable (machine p a.budget a.oracle rest) (Tasks.initial a.fid q) out) ∧
      (∀ z u n, Reach p f a rest (origin a f c t) (.core n z u) →
        Inventory a f t u ∧ 0 < u.stock.length ∧
        Reach p f a rest (.core n z u) (.jobs (Tasks.initial a.fid q))) ∧
      ∀ y, Reach p f a rest (origin a f c t) y → Post p f a rest y := by
  obtain ⟨unique,⟨f,c,t,q,h⟩,all⟩ := correct decoded ok
  obtain ⟨args,pre,_,_,safety⟩ := all f c t q h
  refine ⟨unique,f,c,t,q,h,args,pre,h.owners,fun _ => h.exactTasks,?_,fun _ => h.progress safety⟩
  intro z u n path
  obtain ⟨inv,stock,_,runs⟩ := h.preserves path
  exact ⟨inv,stock,runs⟩

#print axioms Opening.progress
#print axioms system

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
