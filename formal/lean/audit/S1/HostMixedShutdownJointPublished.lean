import HostMixedShutdownJointMaximal
import HostMixedShutdownJointInterval
import HostWorkerJointPublished

/-! Tie finite cooperative execution back to the verified
    receipt and the decoded parent handoff. The task machine
    uses the rolling listener budget, including at a wake. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Listener.Configured (time)
variable {p : Schema.Program} {f : Func} {body : Raw.Block} {fd x : Int}
    {cap total level minimum slice : Nat} {worker caller b : Raw.Budget}
    {o : Heap.Oracle} {v w a : Mutex.Start} {m base : Mutex.Machine}
    {t s r : Mutex.Table} {out : PoolState emptyObs}

namespace Shutdown.Joint
open Mutex.Accept.Continuous
open Listener.Positive (codes)
variable {j u : Signal.Joint} {k : Signal.Choice} {now : Nat} {z : Spans}
    {yes : Bool} {value : Raw.Full.Value}


open Offset ServiceRows ServiceRows.Discharged.Binding QuestionText
variable {n : Nat} {service : HostBox.Request emptyObs} {bs observer bytes : List UInt8}
    {doc : Document} {packet : Packet} {ls : List Ukehi.Line} {profile : String}
    {rows : List (List UInt8)}

def Closed (p : Schema.Program) (level minimum slice : Nat) (worker : Raw.Budget)
    (m : Mutex.Machine) (j : Signal.Joint) (n : Nat) :=
  Through p level minimum slice worker m j n ∧
    (∀ ks u added, replay p level minimum slice worker m j ks = some (u,added) →
      Run p level minimum slice worker m j ks u added ∧
      (Maximal p level minimum slice worker m u →
        Signal.Tree.Ends p (clock level minimum slice u) m u)) ∧
    ∃ ks u added, replay p level minimum slice worker m j ks = some (u,added) ∧
      Maximal p level minimum slice worker m u ∧
      Signal.Tree.Ends p (clock level minimum slice u) m u

theorem checked (code : Duration.layout p = true) (entry : Duration.clearEntry p = true)
    (ok : complete p level minimum slice worker
      (PoolCounter.installed p service level minimum slice worker caller o) n (Signal.fresh v) = true) :
    Closed p level minimum slice worker
      (PoolCounter.installed p service level minimum slice worker caller o) (Signal.fresh v) n := by
  let m := PoolCounter.installed p service level minimum slice worker caller o
  have law : Duration.ListenerRules p worker m := rules code entry
  have start : Signal.Paid p worker (Signal.fresh v).pool [] := Signal.initial p worker v
  exact ⟨(exactBound installed law start).mp ok,
    fun _ _ _ hit => ⟨recorded installed hit,fun last =>
      (maximalReturn installed law start ok hit last).2⟩,
    hasEnd installed law start ok⟩

theorem published {other : Schema.Program}
    (receipt : Receipts.Listener.verify bs observer profile bytes rows = some (doc,p,packet,ls))
    (hit : Signal.check bs service minimum slice worker caller [] = some (other,v,j))
    (ok : complete other level minimum slice worker
      (PoolCounter.installed other service level minimum slice worker caller o) n (Signal.fresh v) = true) :
    other = p ∧ (∀ r, Raw.Represents bs r ↔ r = p) ∧
    (∃ m, Raw.Full.Goal.Follows p m) ∧ Discharged.Valid p packet ∧
    (∀ i f code, p.fns[i]? = some f → f.body = some code →
      Receipts.PublicBodies.Bound profile bytes rows doc p packet ls i f) ∧
    Constructor.Entry.Dispatch.start p service = .handoff v ∧
    Closed p level minimum slice worker
      (PoolCounter.installed p service level minimum slice worker caller o) (Signal.fresh v) n := by
  obtain ⟨rfl,decode,follows,valid,bodies,_⟩ := Signal.Tree.Finite.published receipt hit
  have law := Signal.rules hit
  exact ⟨rfl,decode,follows,valid,bodies,(Signal.fromCore hit).2.2.1,
    checked law.code law.entry ok⟩

#print axioms checked
#print axioms published
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
