import HostTaskGrowthAfter

/-! The ordinary prefix, both actual launch replies and the final
    paid or already exhausted turn form one mixed path. The worker
    at the second free index exists exactly on a grant. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Growth
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Coverage (replayed)
variable {yes allow : Bool} {q v u : Mutex.Start} {r t : Mutex.Table} {act : Mutex.Act}

variable {x y z : PoolState emptyObs} {m : Mutex.Machine}

theorem append (ran : Tasks.Reachable m x y) (suffix : Tasks.Reachable m y z) :
    Tasks.Reachable m x z := by
  induction suffix with
  | refl => exact ran
  | step _ go ih => exact .step ih go

structure Arrived (p : Schema.Program) (q : Mutex.Start) (yes allow : Bool) : Prop where
  steps : ∃ t v last u, Tasks.Reachable (fresh p) (Tasks.initial 10 q) (.running t) ∧
    Tasks.Reachable (fresh p) (.running t) (.running last) ∧
    t.tasks.read 1 = some (.live 10 v) ∧ v.ctrl.ticks = endAt yes ∧
    last.tasks.read 1 = some (.live 10 u) ∧ u.ctrl.ticks = 88 ∧
    spent Raw.machine allowance u.ctrl = true ∧
    (last.tasks.read (firstFree yes)).isSome = allow ∧
    last.cells = t.cells ∧ (∀ i, i ≠ 1 → last.tasks.read i = t.tasks.read i) ∧
    (yes = true → Passage p allowance v.ctrl u.ctrl) ∧
    (yes = false → u = v)

theorem Paid.arrive (record : Paid p q yes allow) : Arrived p q yes allow := by
  obtain ⟨r,t,v,u,first,rest,live,tick,spentAt,worker,_,win⟩ := record.saved
  obtain ⟨last,go,caller,cells,kept⟩ := win.final
  have prev := (compatible p).path (append first.long rest) (by simp)
  have ne : firstFree yes ≠ 1 := by cases yes <;> decide
  rw [← kept _ ne] at worker
  refine ⟨t,v,last,u,prev,go,live,tick,caller,win.bounded.2,win.bounded.1,worker,cells,kept,?_⟩
  rcases win.paid with ⟨done,rfl⟩|⟨ready,_,path⟩
  · simp [done] at spentAt
    simp [spentAt]
  · simp [ready] at spentAt
    simp [spentAt,path]

theorem fromEntry (ok : full bs = some p) :
    (∀ z, Raw.Represents bs z ↔ z = p) ∧
    ∃ q f c s, Dispatch.read bs input = .handoff q ∧ Opening p input q f c s ∧
      ∀ yes allow, Arrived p q yes allow ∧
        ∃ last u, Reach p f input (recovered p) (origin input f c s) (.jobs (.running last)) ∧
          last.tasks.read 1 = some (.live 10 u) ∧ u.ctrl.ticks = 88 ∧
          spent Raw.machine allowance u.ctrl = true ∧
          (last.tasks.read (firstFree yes)).isSome = allow := by
  obtain ⟨unique,q,g,c,s,read,h,proof⟩ := allPaid ok
  refine ⟨unique,q,g,c,s,read,h,?_⟩
  intro yes allow
  have arrived := (proof yes allow).arrive
  obtain ⟨_,_,last,u,pre,suffix,_,_,live,tick,done,kept,_⟩ := arrived.steps
  exact ⟨arrived,last,u,h.runs (append pre suffix),live,tick,done,kept⟩


#print axioms append
#print axioms Paid.arrive
#print axioms fromEntry
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Growth
