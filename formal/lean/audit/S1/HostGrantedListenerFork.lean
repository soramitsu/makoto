import HostGrantedListenerSlots

/-! Preserve the two wrappers on the actual grant and refusal
    paths through the task option, charge and counter write. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Mutex.Accept.Continuous
variable {p : Schema.Program} {level minimum slice : Nat} {worker caller : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs}

namespace Passage.Frontier
open Mutex.Accept
open Listener.Configured (send sent time)
open Listener.Configured.Reply
variable {f : Func} {body : Raw.Block} {l : Raw.Loop} {fd : Int}
    {cap total n added : Nat} {j u : Signal.Joint} {k : Signal.Choice}
    {w a child : Mutex.Start} {xs : List Nat} {ks : List Turn}
    {setup : EchoParent.SetupSpans} {mark : EchoParent.Spans} {hi lo : Schema.Span}

namespace ListenerSteps
variable {b : Raw.Budget} {i tag now : Nat} {sp : Shutdown.Spans}
    {s t : Mutex.Table} {yes : Bool}

local notation "system" => PoolCounter.installed p service level minimum slice worker caller o

variable {act : Mutex.Act} {q : Mutex.Start} {x : Int}

namespace Balance.Handles
open Publication (reader model idle readSetup)
variable {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x₀ : Second emptyObs}
    {plan : Decision.Plan} {addr : Int} {y : Trial emptyObs} {job : Constructor.Request}
    {bs : List UInt8} {due : List Nat} {count : Nat} {flag : Bool}


theorem forkRoute {status : Int} (src : Source p f body l worker slice)
    (fork : WaitingFork p f body l fd cap total v status) (spare : Spare v)
    (fresh : LateSlots f v) (late : 38 ≤ v.ctrl.ticks)
    (current : v.data.next = 2)
    (later : ∀ w, Polling.Ready p f body l fd cap total w → w.data.next = 2 → Route system n w) :
    Route system n v := by
  let base := Clock.renew p service minimum slice worker
  let m := PoolCounter.installed p service level minimum slice worker caller o
  obtain ⟨z,layout⟩ := src.shape
  obtain ⟨hi,lo,ops⟩ := src.operations
  have wide := src.wide
  obtain ⟨child,hit,birth⟩ := fork.returnsAt layout src.loop ops src.supported src.close spare late
    src.space (by omega : 5 ≤ slice) level minimum base caller o
  have ret := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp src.supported).1).1
  have checked := (Bool.and_eq_true_iff.mp ret).1
  have read := fork.source layout src.loop ret
  have room : 4 ≤ slice := by omega
  have paid := (sent hit).elapsed
  have start : m.dispatch v = .spawn 14 child (Mutex.Accept.back (offeredAt v body l)) :=
    birth.launch
  refine Route.shrink (.launch (retained fork.held current)
    (by rw [forkPC fork ops];decide) start ?_) (Nat.le_succ n)
  intro id
  have kept := back (body := body) (l := l) fork.held current id
  cases id with
  | some id =>
    obtain ⟨w,step,res⟩ := Listener.Configured.Reply.scheduled hit checked read fork.free room (some id)
      level minimum base caller o
    obtain ⟨next,free⟩ := fork.granted layout src.loop ret spare hit res
    have time := res.paid
    have after : Polling.Ready p f body l fd cap total w :=
      ⟨⟨next,free,by omega⟩,fresh.granted hit res⟩
    have size : w.data.next = 2 := by rw [res.state,(sent hit).memory,current]
    exact .keep kept (Nat.lt_of_le_of_lt (Nat.le_of_eq res.site) (by decide : 55 < 68))
      step (later w after size)
  | none =>
    have dest : Refusal.slots f = true := by
      have close := src.close
      simp only [closing,layout.fn,Option.any_some,Bool.and_eq_true] at close
      exact close.2.2
    obtain ⟨a,d,step,res,charge,call,rejoin⟩ := Refusal.completed hit checked read fork.free
      (fork.inspect src.close spare) dest room level minimum base caller o
    have size : a.data.next = 2 := by rw [res.state,(sent hit).memory,current]
    have owned := failed fork.held hit res
    refine .keep kept (Nat.lt_of_le_of_lt (Nat.le_of_eq res.site) (by decide : 55 < 68)) step
      (Route.shrink (.add (d := d) (retained owned size)
        (Nat.lt_of_le_of_lt (Nat.le_of_eq res.refused.1) (by decide : 61 < 68)) charge ?_) (Nat.le_succ n))
    intro y bound
    obtain ⟨w,next,last,time,_,_,_⟩ := rejoin y bound
    obtain ⟨header,free⟩ := fork.declined layout src.loop ret src.close spare hit res call last bound
    have after : Polling.Ready p f body l fd cap total w :=
      ⟨⟨header,free,by omega⟩,fresh.declined hit res call last⟩
    have count : w.data.next = 2 := by rw [last.data,call.data]; exact size
    exact .keep (afterCharge call owned size y)
      (Nat.lt_of_le_of_lt (Nat.le_of_eq call.next) (by decide : 64 < 68)) next (later w after count)

#print axioms forkRoute

end Balance.Handles
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
