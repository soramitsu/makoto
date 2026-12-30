import HostGrantedPublishTriples

/-! The first triple for the ordinary-depth reader. The caller
    issues the mutex, but registration may exhaust its step budget
    before the choice of the first grant. -/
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

theorem deepMutex (h : Context p req r x q addr cap) (ok : FirstWrap.acceptsOption p = true)
    (filled : Filled p r x y) (mk : make p req.budget (node req r x q addr y) = some job)
    (wide : 3 ≤ slice) (depth : req.budget.depth = service.budget.depth)
    (yes : Both.allows req service (position r x q y).ticks 1 0 = true) :
    let v := node req r x q addr y
    let z := Publication.reference req service v.ctrl.ticks
    let m := Publication.model p req service level minimum slice worker
    Triple (Interrupt.driver p level minimum slice worker m) 1 v
      (registered p z.budget v job 1) (FirstWrap.publishedAt p z v job)
      (Counter.start p z r x q addr y job) := by
  intro v z m
  have valid : Context p z r x q addr cap := Publication.context h _ _
  have seen : make p z.budget (node z r x q addr y) = some job := Publication.funded mk service
  have time : v.ctrl.ticks < req.budget.steps := by
    obtain ⟨_,_,call,_⟩ := (Constructor.prepared mk).source
    exact call.room
  have paid : (position r x q y).ticks+1 < z.budget.steps := by
    change v.ctrl.ticks+1 < v.ctrl.ticks+7
    omega
  obtain ⟨which,cell⟩ := FirstWrap.Renew.slot h ok filled time mk
  have wrap := FirstWrap.packed valid (FirstWrap.sites valid ok).1 seen which cell paid
  let a := registered p z.budget v job 1
  let u := FirstWrap.publishedAt p z v job
  have issue : m.dispatch v = .newCell job.cell (registered p z.budget v job) :=
    Counter.Renew.create (u := req.budget) seen rfl time _ _
  obtain ⟨_,_,call,_⟩ := (Constructor.prepared seen).source
  have firstSite : Again.atPC v = 12 := call.site.trans (congrArg Constructor.Site.pos which)
  have secondSite : Again.atPC a = 13 := (Constructor.fetched (Constructor.verified wrap).fetched).site
  have tick : a.ctrl.ticks = v.ctrl.ticks+1 := call.tick
  have out : m.dispatch a = .next u := by
    by_cases room : a.ctrl.ticks < req.budget.steps
    · have bit : req.oracle a.data.next = z.oracle a.data.next := by
        change req.oracle req.next = z.oracle z.next
        rw [(Publication.bits req service v.ctrl.ticks).1]
        rw [tick] at room
        simp [Both.allows,room]
      exact Counter.Renew.publish (u := req.budget) wrap rfl room bit _
    have bit : service.oracle a.data.next = z.oracle a.data.next := by
      change service.oracle req.next = z.oracle z.next
      rw [(Publication.bits req service v.ctrl.ticks).1]
      rw [tick] at room
      simp [Both.allows,room]
    exact FirstWrap.Renew.dispatch (mode := .resuming) wrap (Nat.le_of_not_gt room) (by omega)
      depth bit
  obtain ⟨away,step⟩ := Publication.choose (service := service) (level := level) (minimum := minimum)
    (worker := worker) valid ok filled paid seen wide req.budget req.oracle
  rw [(Publication.bits req service v.ctrl.ticks).1] at step
  change Both.allows req service v.ctrl.ticks 1 0 = true at yes
  rw [if_pos yes] at step
  exact triple (i := 1) issue out step (by rw [firstSite];decide)
    (by change Again.atPC a ≠ 72;rw [secondSite];decide) away

#print axioms deepMutex
end Automatic

end Metered
end Passage.Frontier.ListenerSteps.Balance.Handles
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
