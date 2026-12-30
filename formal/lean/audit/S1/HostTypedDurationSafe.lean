import HostTypedDurationOrigin

/-! The task postcondition holds in every model of the decoded
    specification equations. Extract progress from the checked Core
    entry and its transfer to the scheduler. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Mutex.Accept Mutex.Accept.Continuous
namespace Deadlines
open Makoto.S1.Cooperative.Network
open Passage.Frontier
open HostReserve.VC (actual)
variable {p : Schema.Program} {worker caller : Raw.Budget}
    {level minimum slice : Nat} {m : Mutex.Machine} {o : Heap.Oracle}
    {obs : Machine.Obs} {x : Node obs} {pick : Profiles.Policy}
    {a : HostReserve.VC.Input} {bs : List UInt8} {ids : List Nat} {fid : Nat}
    {drivers : Coverage.Drivers} {test : Raw.Full.Value → Prop}

variable {d : Driver obs} {f : Func} {req : HostBox.Request obs}
open Constructor.Entry

def Returns (p : Schema.Program) (f : Func) (v : Raw.Full.Value) :=
  ∀ model, Goal.Follows p model → ∀ store, @Promises model p f [] store v

theorem guarded (empty : req.args = []) (hit : Dispatch.read bs req = .handoff x)
    (safe : ∀ model, Goal.Follows p model → @Typed.Clock.Package.Safe obs model bs p ids req f d)
    (existsModel : ∃ model, Goal.Follows p model) :
    Tasks.Duration.Safe (Constructor.machine p req.budget req.oracle d) (Returns p f)
      (Tasks.initial req.fid x) := by
  have post (model) (eqs : Goal.Follows p model) (t : PoolState obs)
      (path : Tasks.Reachable (Constructor.machine p req.budget req.oracle d)
        (Tasks.initial req.fid x) t) : @Entry.Post obs model p f req d (.jobs t) := by
    have law := safe model eqs
    unfold Typed.Clock.Package.Safe at law
    rw [hit] at law
    obtain ⟨_,_,_,_,_,opening,_,_,all⟩ := law
    exact all _ (opening.exactTasks.mpr path)
  obtain ⟨model,eqs⟩ := existsModel
  intro t path
  have h := post model eqs t path
  cases t with
  | fault why => exact (h.2.1 why rfl).elim
  | exit v =>
    intro other obeys store
    have answer := (post other obeys _ path).2.2.2 v rfl store
    rw [empty] at answer
    exact answer
  | running r =>
    apply Classical.byContradiction
    intro no
    have stuck : ∀ y, ¬ Entry.Step p f req d (.jobs (.running r)) y := by
      intro y go
      cases go with
      | jobs step => exact no ⟨_,step⟩
    obtain ⟨v,bad⟩ := h.2.2.1.mp stuck
    cases bad

#print axioms guarded
end Deadlines
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
