import HostTypedFollowReach

/-! The property transported back to arbitrary observations mentions
    the actual worker activation, ordinary ownership ledger, captured
    rights and control. It is independent of tape presentation. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Mutex.Accept Mutex.Accept.Continuous
open Mutex.Accept.WorkerTurn (Config Mem)
namespace Workers.Frames

variable {p : Schema.Program} {worker caller : Raw.Budget} {q v w : Mutex.Start} {f : Func}
    {n i j tag level minimum slice : Nat} {r t : Mutex.Table} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs} {o : Heap.Oracle}

variable {obs target : Machine.Obs} {x : Node obs} {base : Driver obs}

def Ledger (p : Schema.Program) (b : Raw.Budget) (x : Node obs) :=
  let calls := x.data.host.calls
  Calls.shape p calls = true ∧ Calls.engine.books calls = [] ∧
  x.aux 1 = some (.shared (.mutex 1)) ∧ x.aux 2 = some (.shared (.atomic 2)) ∧
  ((Raw.beginAt Raw.machine p 14 = some x.ctrl ∧ x.ctrl.ticks = 0) ∨
    (x.ctrl.live.fid = 7 ∧ x.ctrl.ticks ≠ 0 ∧ x.ctrl.live.fid = calls.live.fid ∧
     x.ctrl.saved.map (·.fid) = calls.saved.map (·.fid) ∧ Calls.Synced b x.ctrl calls ∧
     ∀ k, k ≠ 1 → k ≠ 2 → x.aux k = none))

theorem ledger (checked : Worker p worker m q) : Ledger p worker q := by
  obtain ⟨⟨shape,free⟩,⟨left,right⟩,state⟩ := checked
  refine ⟨shape,free,left,right,?_⟩
  rcases state with ⟨fresh,_⟩|⟨active,pair,_,ready,_⟩
  · exact .inl ⟨fresh.start,fresh.tick⟩
  exact .inr ⟨active.actor,active.entered,ready.1.current,ready.1.saved,ready.1.sync,pair.2⟩

theorem Ledger.live (h : Ledger p worker x) {k : Nat} {z : Config} {u : Machine.Memory obs}
    (path : Raw.Full.Live Raw.machine (Machine.engine obs) p f worker k x.ctrl x.data.host z u) :
    Calls.shape p u.calls = true ∧ Calls.engine.books u.calls = [] ∧
    k + Raw.rank worker z ≤ Raw.rank worker x.ctrl ∧
    ∀ d, effectAt Raw.machine (Machine.engine obs) p f u z.live.stack = .ok d →
      emitted (Machine.engine obs) d.result ++ Calls.engine.books d.data.calls = [] := by
  have free : (Machine.engine obs).books x.data.host = [] := h.2.1
  have nodup : ((Machine.engine obs).books x.data.host).Nodup := by rw [free]; simp
  obtain ⟨good,rank,next⟩ := preserved (Machine.lawful obs) path h.1 nodup
  have perm := good.2.1
  rw [free] at perm
  refine ⟨good.1,List.Perm.eq_nil perm,rank,?_⟩
  intro d ok
  have step := (next d ok).1
  rw [free] at step
  exact List.Perm.eq_nil step

def Safe (m : Driver obs) (x : Node obs) :=
  ¬ Tasks.Reachable m (Tasks.initial 10 x) (.fault .invalid)

def All (p : Schema.Program) (worker : Raw.Budget) (m : Driver obs) (v : Node obs) :=
  ∀ r, Tasks.Reachable m (Tasks.initial 10 v) (.running r) → ∀ i, i ≠ 1 →
    (∀ tag q, r.tasks.read i = some (.live tag q) → tag = 14 ∧ Ledger p worker q) ∧
    (∀ tag y, r.tasks.read i = some (.done tag y) → tag = 14 ∧ y = Raw.Full.unit)

theorem protect (rules : Rules p worker m) (safe : Safe m q) :
    All p worker m q := by
  intro t path j away
  have row := all rules safe path j away
  constructor
  · intro tag v live
    rw [live] at row
    exact ⟨row.1,ledger row.2⟩
  intro tag y done
  rw [done] at row
  exact row

#print axioms ledger
#print axioms Ledger.live
#print axioms protect
end Workers.Frames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
