import HostGrantedPublishHandoff

/-! At a real handoff slot three suffices to determine the running
    limit. Grant admission need not reconstruct a constructor request. -/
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

def noLimit (v : Mutex.Start) :=
  decide ((store v).locals[3]? = some (number 0 .U64))

theorem capRead (ctx : Context p (reader req) r x q addr cap) :
    noLimit (Publication.listener req r x q addr y) = (cap == 0) := by
  have exactStore : store (Publication.listener req r x q addr y) = payload r x addr y := by
    unfold Publication.listener
    split <;> rfl
  have lim : (payload r x addr y).locals[3]? = some (number cap .U64) := by
    simp [payload,Decision.tested,Decision.stored,got,EchoReceive.put,ctx.frame.limit]
  apply Bool.eq_iff_iff.mpr
  simp [noLimit,exactStore,lim,number]

theorem capOnly (source : Transcript.echo bs = some p)
    (ok : Publication.checked p worker slice = true)
    (id : req.fid = 10) (args : req.args = [])
    (depth : 1 < req.budget.depth) (same : req.budget.depth = service.budget.depth)
    (hit : Dispatch.start p req = .handoff v) :
    admitted p req service v = (Publication.granted req service v && noLimit v) := by
  suffices read : TracePrefix.Covers
      (fun u => admitted p req service u = (Publication.granted req service u && noLimit u))
      (Dispatch.start p req) by
    rw [hit] at read
    exact read
  simp only [Publication.checked,Bool.and_eq_true] at ok
  apply TracePrefix.start source ok.1.1 id args depth
  intro r x q addr cap ctx good y filled _ time _
  obtain ⟨job,mk,_⟩ := Publication.opening (level := req.budget.depth) (minimum := 0)
    (req := req) ctx ok.2 ok.1.2 id same good filled time
  have slots := Publication.readSlots (req := req) ctx ok.2 mk
  rw [admitted,slots,capRead ctx]
  rfl

#print axioms capRead
#print axioms capOnly
end Automatic

end Metered
end Passage.Frontier.ListenerSteps.Balance.Handles
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
