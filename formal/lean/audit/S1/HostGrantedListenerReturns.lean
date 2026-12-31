import HostGrantedListenerMap
import HostGrantedListenerReach

/-! Lift the listener theorem to the exact startup pool and entry
    scheduler. This discharges the slot-one return condition without
    a supplied schedule or assumed claims on worker continuations. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
open Schema Raw.Full Raw.Full.Goal Raw.Full.SharedHeap.Schedule.Lifetime
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Raw.Full.SharedHeap.Schedule
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 8192

variable {i j h k extra : Nat} {side : Bool} {jobs : List Nat} {r t u : Mutex.Table}
    {q w : Mutex.Start} {m : Mutex.Machine} {o : Heap.Oracle}

open Coverage.Transcript.Startup
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open Shutdown.Joint

variable {p : Schema.Program} {service : HostBox.Request emptyObs} {worker caller : Raw.Budget}
    {minimum slice level : Nat} {pick : Profiles.Policy}


open Passage.Frontier.ListenerSteps.Balance

variable {bs : List UInt8} {s : Mutex.Chain} {v : Mutex.Start}

def ListenerSeed (p : Schema.Program) (minimum slice : Nat) (r : Mutex.Table) :=
  ∀ v, r.tasks.read 1 = some (.live 10 v) →
    Handles.Start p 3 minimum slice Raw.EchoBudget.worker (Observation.node emptyObs v)

theorem listenerAt (hit : startup bs pick minimum slice = some (p,s,r)) (both : Both o)
    (tape : Observation.accepts p = true) (words : ListenerFrames.check p = true)
    (ready : ListenerSeed p minimum slice r)
    (path : Tasks.Reachable (system p pick minimum slice o) (.running r) (.running t))
    (active : t.tasks.read 1 = some (.live 10 v)) : Own 1 v := by
  obtain ⟨_,frames,_,all⟩ := allGrants hit
  obtain ⟨a,one⟩ := frames.rows.parent
  have initial := mappedHandoff tape (all o both).2.1
  have agree := agreesRaw (pick := pick) (minimum := minimum) (slice := slice) (o := o) tape
  let shift := @Observation.node emptyObs emptyObs
  have replay : Tasks.Reachable (raw p pick minimum slice o)
      (.running (Tasks.Transport.pool shift r)) (.running (Tasks.Transport.pool shift t)) :=
    (Tasks.Transport.reached (src := .running r) agree).mpr ⟨_,path,rfl⟩
  have start : (Tasks.Transport.pool shift r).tasks.read 1 = some (.live 10 (shift a)) :=
    Tasks.Transport.live.mpr ⟨_,one,rfl⟩
  have last : (Tasks.Transport.pool shift t).tasks.read 1 = some (.live 10 (shift v)) :=
    Tasks.Transport.live.mpr ⟨_,active,rfl⟩
  have kept := Handles.Start.kept words initial start (ready a one) replay last
  exact kept

theorem listenerReturns (hit : startup bs pick minimum slice = some (p,s,r)) (both : Both o)
    (tape : Observation.accepts p = true) (words : ListenerFrames.check p = true)
    (ready : ∀ v, r.tasks.read 1 = some (.live 10 v) →
      Handles.Start p 3 minimum slice Raw.EchoBudget.worker (Observation.node emptyObs v)) :
    Returns (system p pick minimum slice o) r 1 := by
  intro t u q v tag path frames selected fire after
  have eq := (frames.rows.active selected).2.2.1 rfl
  subst tag
  exact listenerAt hit both tape words ready (.step path (.schedule selected fire)) after

#print axioms listenerAt
#print axioms listenerReturns
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
