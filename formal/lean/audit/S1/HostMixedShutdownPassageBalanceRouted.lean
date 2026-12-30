import HostMixedShutdownPassageBalanceArrivals

/-! Discharge activation for an arbitrary granted child. Only the
    continuation *after* activation needs a route certificate. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 2400000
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

namespace Balance
open Publication (reader model idle readSetup)
variable {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x₀ : Second emptyObs}
    {plan : Decision.Plan} {addr : Int} {y : Trial emptyObs} {job : Constructor.Request}
    {bs : List UInt8} {due : List Nat} {count : Nat} {flag : Bool}

variable {status : Int}

def Routed (p : Schema.Program) (worker : Raw.Budget) (m : Mutex.Machine)
    (cap : Nat) (child : Mutex.Start) :=
  ∀ w, Duration.activate p worker child = some w →
    ∃ n rows, Workers.arrivals p worker n w = some rows ∧ Workers.Stops p worker m rows (waiter cap)

theorem activate [Meaning] (program : Duration.SharedEntry.inspect bs = some p)
    (code : Duration.layout p = true) (clear : Duration.clearEntry p = true)
    (room : 28 ≤ worker.steps)
    (offer : Offer p worker slice cap total v body l f fd status)
    (start : (system).dispatch v = .spawn 14 child (Mutex.Accept.back (offeredAt v body l)))
    (route : Routed p worker system cap child) :
    Reports p worker system cap child := by
  have src := offer.src
  have pending := offer.fork
  obtain ⟨_,layout⟩ := src.shape
  obtain ⟨_,_,ops⟩ := src.operations
  have wide := src.wide
  obtain ⟨granted,hit,back⟩ := pending.returnsAt layout src.loop ops src.supported src.close
    offer.spare offer.late src.space (by omega : 5 ≤ slice) level minimum
    (Clock.renew p service minimum slice worker) caller o
  have num : waiter cap = 0 ∨ waiter cap = 1 := by
    unfold waiter
    split <;> simp
  cases start.symm.trans back.launch
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,entry,point,sites,accepted⟩ := Duration.SharedEntry.inspected program
  obtain ⟨q,w,ran⟩ := Duration.SharedEntry.first (b := worker) entry point sites accepted
    pending.positive pending.signed num _ (by omega) src.space.2
  obtain ⟨fresh,rfl⟩ := Workers.sentSpawn (Listener.Configured.sent hit) pending.socket
    pending.live.parent ran.transferred.raw
  obtain ⟨_,_,arrived,stop⟩ := route w ran.active
  have inside := (Duration.child (Duration.activated ran.active).replay).1
  exact Reports.next (Workers.start fresh clear ran.active)
    (Reports.arrived (rules code clear) inside arrived stop)

#print axioms activate
end Balance
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
