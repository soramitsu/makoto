import HostGrantedBirthHandoff
import HostGrantedBirthCoincide
import HostGrantedListenerMap

/-! Link the listener in slot one of the checked table to the actual
    uncapped source path, independent of later allocation answers. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Mutex.Accept.Continuous
open Mutex.Accept
open Passage.Frontier.ListenerSteps
open Publication (reader readSetup)
variable {p : Schema.Program} {level minimum slice : Nat} {worker : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service req : HostBox.Request emptyObs}
    {r : Sample emptyObs} {x : Second emptyObs} {q : Decision.Plan} {addr : Int}
    {y : Trial emptyObs} {job : Constructor.Request} {bs : List UInt8}

namespace Passage.Frontier.ListenerSteps.Balance.Handles

open Projected
open Projected.Grant
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
variable {s : Mutex.Chain} {pick : Profiles.Policy} {t : Mutex.Table}

theorem listener (source : Transcript.echo bs = some p)
    (hit : Family.startup bs pick minimum slice = some (p,s,t))
    (ok : Publication.checked p Raw.EchoBudget.worker slice = true)
    (enough : 19 ≤ slice) (tape : Observation.accepts p = true)
    (early : uncapped p (Observation.node emptyObs s.first.before) = true)
    (atOne : t.tasks.read 1 = some (.live 10 v)) :
    Start p 3 minimum slice Raw.EchoBudget.worker (Observation.node emptyObs v) := by
  obtain ⟨seen,first⟩ := Family.extracted hit
  obtain ⟨_,series,_⟩ := Family.openedSeed first (show Grant.Both grant from ⟨rfl,rfl⟩)
  let service := Counter.Both.fromPolicy pick root
  obtain ⟨job,body,chain,start⟩ := fromHandoff (minimum := minimum)
    (service := service) source seen ok enough rfl tape early
  have init : Tasks.Transport.pool (Observation.node emptyObs) (Mutex.initial s.first.before) =
      freshTable (Observation.node emptyObs s.first.before) := by
    simp only [Mutex.initial,Tasks.Transport.pool,Tasks.Transport.extendJobs,freshTable]
    rfl
  rw [← init] at chain
  have same := coincide (level := 3) (minimum := minimum) (slice := slice)
    (d := Publication.model p (Observation.retape emptyObs (Entry.original grant))
      service 3 minimum slice Raw.EchoBudget.worker)
    (Family.agreesRaw tape) Joint.installed series chain
  have live : (Tasks.Transport.pool (Observation.node emptyObs) t).tasks.read 1 =
      some (.live 10 (Observation.node emptyObs v)) := Tasks.Transport.live.mpr ⟨_,atOne,rfl⟩
  rw [same] at live
  have stored : (Counter.launch (Observation.node emptyObs s.first.before) job body).tasks.read 1 =
      some (.live 10 (parentAt (Observation.node emptyObs s.first.before) job body)) := rfl
  have eq := Tasks.Thread.live.inj (Option.some.inj (stored.symm.trans live))
  rw [← eq.2]
  exact start

#print axioms listener
end Passage.Frontier.ListenerSteps.Balance.Handles
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
