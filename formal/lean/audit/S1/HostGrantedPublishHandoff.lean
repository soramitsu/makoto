import HostGrantedPublishSmall
import HostGrantedPublishOrdinary

/-! The decoded listener handoff and the two charged grants suffice.
    The result does not depend on the listener cap or on supplied trace data. -/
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

namespace Metered

open Projected.Grant
open Raw.Full.SharedHeap.Schedule Raw.Full.SharedHeap.Schedule.Lifetime
namespace Automatic
variable {s t u : Mutex.Table} {a b c d e f : Mutex.Start}
    {n i : Nat} {h k : SharedHeap.State} {cs : List Sweep.Change}

variable {z : HostBox.Request emptyObs} {cap : Nat} {g w : Schema.Func}
open Shallow.Wrap (lowerNode)
local notation "v0" => node z r x q addr y
local notation "v1" => registered p z.budget v0 job 1
local notation "v2" => FirstWrap.publishedAt p z v0 job
local notation "v3" => Counter.start p z r x q addr y job
local notation "v4" => registered p z.budget v3 (Counter.request v3) 2
local notation "v5" => Counter.output p z v3
local notation "v6" => Counter.parentAt v0 job (Decision.code r x q)

local notation "system" => Workers.Frames.system p service req.budget.depth minimum slice worker
    req.budget req.oracle

theorem published (source : Transcript.echo bs = some p)
    (ok : Publication.checked p worker slice = true) (room : 19 ≤ slice)
    (id : req.fid = 10) (args : req.args = []) (zero : req.next = 0)
    (depth : 1 < req.budget.depth) (same : req.budget.depth = service.budget.depth)
    (hit : Dispatch.start p req = .handoff v)
    (grants : Publication.granted req service v = true) :
    ∃ s, Family.PublicationCheck.check system v = some s := by
  suffices ready : TracePrefix.Covers
      (fun u => Publication.granted req service u = true →
        ∃ s, Family.PublicationCheck.check system u = some s)
      (Dispatch.start p req) by
    rw [hit] at ready
    exact ready grants
  simp only [Publication.checked,Bool.and_eq_true] at ok
  apply TracePrefix.start source ok.1.1 id args depth
  intro r x q addr cap ctx good y filled _ time _ test
  obtain ⟨job,mk,_⟩ := Publication.opening (level := req.budget.depth) (minimum := minimum)
    (req := req) ctx ok.2 ok.1.2 id same good filled time
  obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp test
  have wide : 3 ≤ slice := by omega
  have counter := Publication.counterOK ok.2
  apply checked
  by_cases low : req.budget.depth = 2
  · simp only [reader,Publication.listener,if_pos low] at ctx mk one two ⊢
    have valid := Shallow.Choice.context ctx service (position r x q y).ticks
    obtain ⟨_,_,shape⟩ := Counter.layoutOK valid counter
    exact small (level := req.budget.depth) (minimum := minimum) (worker := worker)
      (z := Shallow.Choice.funded req service (position r x q y).ticks)
      (Shallow.Choice.funding time low same) valid shape filled
      (Shallow.Choice.reference low mk service) wide zero one two
  simp only [reader,Publication.listener,if_neg low] at ctx mk one two ⊢
  obtain ⟨_,_,shape⟩ := Counter.layoutOK ctx counter
  exact ordinaryDepth (level := req.budget.depth) (minimum := minimum) (worker := worker)
    ctx shape filled mk wide same zero one two

#print axioms published
end Automatic

end Metered
end Passage.Frontier.ListenerSteps.Balance.Handles
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
