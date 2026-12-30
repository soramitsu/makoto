import HostGrantedPublishDeepCounter

/-! Both grants establish the complete slot and instruction route at
    any ordinary starting depth with zero relative cursor. -/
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

theorem ordinaryDepth (h : Context p req r x q addr cap) (shape : Counter.Layout p r x q g w)
    (filled : Filled p r x y) (mk : make p req.budget (node req r x q addr y) = some job)
    (wide : 3 ≤ slice) (depth : req.budget.depth = service.budget.depth)
    (zero : req.next = 0)
    (one : Both.allows req service (position r x q y).ticks 1 0 = true)
    (two : Both.allows req service (position r x q y).ticks 6 1 = true) :
    let m := Publication.model p req service level minimum slice worker
    Route (Interrupt.driver p level minimum slice worker m) 1 (node req r x q addr y) initial plan := by
  intro m
  let v := node req r x q addr y
  let z := Publication.reference req service v.ctrl.ticks
  have time : v.ctrl.ticks < req.budget.steps := by
    obtain ⟨_,_,call,_⟩ := (Constructor.prepared mk).source
    exact call.room
  obtain ⟨which,cell⟩ := FirstWrap.Renew.slot h shape.options filled time mk
  obtain ⟨first,second⟩ := Publication.bits req service v.ctrl.ticks
  have yes : z.oracle z.next = true := first.trans one
  have again : z.oracle (z.next+1) = true := second.trans two
  exact combine (z := z) (m := Interrupt.driver p level minimum slice worker m) (p := p) (r := r) (x := x) (q := q) (addr := addr)
    (job := job) (y := y) (F := id)
    (layout (z := z) zero yes again which cell) (fun _ => rfl)
    (deepMutex (level := level) (worker := worker) (minimum := minimum) h shape.options filled mk wide depth one)
    (deepCounter (level := level) (worker := worker) (minimum := minimum) h shape filled mk wide depth two)

#print axioms ordinaryDepth
end Automatic

end Metered
end Passage.Frontier.ListenerSteps.Balance.Handles
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
