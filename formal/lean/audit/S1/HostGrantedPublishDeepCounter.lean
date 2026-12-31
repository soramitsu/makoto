import HostGrantedPublishDeepMutex

/-! Derive the remaining three dispatches from the counter instructions
    and the second grant, including a caller budget change. -/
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

theorem deepCounter (h : Context p req r x q addr cap) (shape : Counter.Layout p r x q g w)
    (filled : Filled p r x y) (mk : make p req.budget (node req r x q addr y) = some job)
    (wide : 3 ≤ slice) (depth : req.budget.depth = service.budget.depth)
    (yes : Both.allows req service (position r x q y).ticks 6 1 = true) :
    let v := node req r x q addr y
    let z := Publication.reference req service v.ctrl.ticks
    let m := Publication.model p req service level minimum slice worker
    let u := Counter.start p z r x q addr y job
    Triple (Interrupt.driver p level minimum slice worker m) 2 u
      (registered p z.budget u (Counter.request u) 2) (Counter.output p z u)
      (Counter.parentAt v job (Decision.code r x q)) := by
  intro v z m a
  have valid : Context p z r x q addr cap := Publication.context h _ _
  have seen : make p z.budget (node z r x q addr y) = some job := Publication.funded mk service
  have large : (position r x q y).ticks+2+3+1 < z.budget.steps := Nat.lt_succ_self _
  have room : (position r x q y).ticks+2+3 < z.budget.steps := by omega
  have which := (FirstWrap.Renew.slot valid shape.options filled (by omega) seen).1
  let b := registered p z.budget a (Counter.request a) 2
  let u := Counter.output p z a
  have ctor : make p z.budget a = some (Counter.request a) :=
    Counter.construct valid shape seen which room
  have wrap : wrapper p z.budget b = some Constructor.Echo.word :=
    Counter.packed valid shape seen which large
  have off : Counter.Renew.Off a := Counter.Renew.initial shape
  have away : Counter.Renew.Off b := Counter.Renew.following shape room job
  have small : 0 < slice := by omega
  have issue : m.dispatch a = .newCell (Counter.request a).cell
      (registered p z.budget a (Counter.request a)) :=
    Counter.Renew.issued (mode := .resuming) (req := req) ctor off small rfl depth
  have bit : Counter.Renew.policy req service b = z.oracle b.data.next := by
    have at19 : b.ctrl = counterAt (Decision.code r x q) 14
        ((position r x q y).ticks+2+3+1) := Counter.advances shape room job
    have next : b.data.next = req.next+1 := rfl
    rw [Counter.Renew.policy,at19,next]
    exact (Publication.bits req service v.ctrl.ticks).2.symm
  have out : m.dispatch b = .next u :=
    Counter.Renew.wrapped (mode := .resuming) (req := req) (ref := z.oracle)
      wrap away small rfl depth bit
  have scan := (FirstWrap.sites valid shape.options).2.2.2.2.2
  have notPark : Again.atPC u ≠ 72 := fun eq =>
    (by decide : OptionStep.chooseAt .atomic ≠ 72)
      ((OptionStep.away (v := u) (Counter.positionAfter shape large job) scan).1.symm.trans eq)
  have step := Counter.scheduled (service := service) (level := level) (minimum := minimum)
    (worker := worker) (mode := .resuming) valid shape filled seen which large wide
    req.budget req.oracle
  rw [(Publication.bits req service v.ctrl.ticks).2] at step
  dsimp only at step
  change Both.allows req service v.ctrl.ticks 6 1 = true at yes
  rw [if_pos yes] at step
  have frame : Counter.readyAt (Decision.code r x q) ((position r x q y).ticks+2+3+2) u =
      Counter.parentAt v job (Decision.code r x q) :=
    Counter.frame (p := p) (req := z) (r := r) (x := x) (q := q) (addr := addr) (y := y) which
  rw [frame] at step
  exact triple (i := 2) issue out step
    (by rcases off.1 with at18|at19 <;> unfold Again.atPC <;> omega)
    (by change Again.atPC b ≠ 72; rcases away.1 with at18|at19 <;> unfold Again.atPC <;> omega) notPark

#print axioms deepCounter
end Automatic

end Metered
end Passage.Frontier.ListenerSteps.Balance.Handles
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
