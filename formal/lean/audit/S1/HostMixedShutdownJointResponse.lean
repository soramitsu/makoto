import HostMixedShutdownJointWindow

/-! Conditional on successful receipt, handoff, prefix and finite
    inspection, discharge the wake duty for the decoded listener.
    The inspection can start directly at the reached state. -/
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
    {rows : List (List UInt8)} {ks : List Turn}

theorem publishedResponse {other : Schema.Program} {initial : Signal.Joint}
    (receipt : Receipts.Listener.verify bs observer profile bytes rows = some (doc,p,packet,ls))
    (hit : Signal.check bs service minimum slice worker caller [] = some (other,v,initial))
    (start : replay other level minimum slice worker
      (PoolCounter.installed other service level minimum slice worker caller o)
      (Signal.fresh v) ks = some (j,n))
    (check : before other level minimum slice worker
      (PoolCounter.installed other service level minimum slice worker caller o)
      (remaining worker j (ks.map slot) + 1) j = true)
    (wait : j.main.wait = .park none) (openAt : j.main.result = none) :
    other = p ∧ (∀ r, Raw.Represents bs r ↔ r = p) ∧
    (∃ m, Raw.Full.Goal.Follows p m) ∧ Discharged.Valid p packet ∧
    (∀ i f code, p.fns[i]? = some f → f.body = some code →
      Receipts.PublicBodies.Bound profile bytes rows doc p packet ls i f) ∧
    Constructor.Entry.Dispatch.start p service = .handoff v ∧
    let m := PoolCounter.installed p service level minimum slice worker caller o
    Run p level minimum slice worker m (Signal.fresh v) ks j n ∧
    Response p level minimum slice worker m j (ks.map slot) := by
  obtain ⟨rfl,decode,follows,valid,bodies,_⟩ := Signal.Tree.Finite.published receipt hit
  have checks := Signal.rules hit
  have run := recorded installed start
  have prior := (run.paid (rules checks.code checks.entry) (Signal.initial _ _ _)).1
  exact ⟨rfl,decode,follows,valid,bodies,(Signal.fromCore hit).2.2.1,run,
    window installed (rules checks.code checks.entry) prior check wait openAt⟩

#print axioms publishedResponse
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
