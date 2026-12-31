import HostGrantedSeedRelease

/-! An unbounded family of listener paths for the original uncapped
    input. Preserve the live frame even at intermediate dispatches
    between an offer and its reply. -/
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


def Start (p : Schema.Program) (level minimum slice : Nat) (worker : Raw.Budget)
    (a : Mutex.Start) :=
  ∃ f body l setup fd,
    Source p f body l worker slice ∧ Capacity.Layout p f body setup ∧
    Capacity.Frame p f a ∧ Capacity.Local p f (store a) fd 0 ∧
    Blank (store a) ∧ LateSlots f a ∧ 38 ≤ a.ctrl.ticks ∧
    a.ctrl = OptionStep.frame body 17 a.ctrl.ticks ∧
    Capacity.Entry p level a (headerAt a body l a.ctrl.ticks 0) 0 ∧
    a.ctrl.ticks + 19 ≤ Listener.allowance minimum slice a ∧ a.data.next = 2

def Retains (v : Mutex.Start) :=
  Projected.Grant.Family.Own 1 v

inductive Route (m : Mutex.Machine) : Nat → Mutex.Start → Prop where
  | stop {v : Mutex.Start} : Route m 0 v
  | localStep {v w : Mutex.Start} {n : Nat}
      (owns : Retains v) (early : Again.atPC v < 68)
      (next : m.dispatch v = .next w) (later : Route m n w) : Route m (n+1) v
  | launch {v child : Mutex.Start} {k : Option Nat → Mutex.Start} {n : Nat}
      (owns : Retains v) (early : Again.atPC v < 68) (start : m.dispatch v = .spawn 14 child k)
      (resume : ∀ id, Route m n (k id)) : Route m (n+1) v
  | add {v : Mutex.Start} {d : Again.Increment} {n : Nat}
      (owns : Retains v) (early : Again.atPC v < 68)
      (charge : m.dispatch v = .atomic 2 3 (EchoCounter.op .failed d.resume))
      (resume : ∀ x, Raw.Data.inRange .U64 x = true →
        Route m n (d.resume 42 (EchoCounter.word x))) : Route m (n+1) v

theorem Route.current (h : Route m (n+1) v) : Retains v ∧ Again.atPC v < 68 := by
  cases h <;> exact ⟨by assumption,by assumption⟩

theorem Route.shrink {r : Nat} (h : Route m n v) (le : r ≤ n) : Route m r v := by
  induction h generalizing r with
  | stop => rw [Nat.eq_zero_of_le_zero le]; exact .stop
  | localStep owns off next _ ih =>
    cases r with
    | zero => exact .stop
    | succ => exact .localStep owns off next (ih (by omega))
  | launch owns off next _ ih =>
    cases r with
    | zero => exact .stop
    | succ => exact .launch owns off next (fun id => ih id (by omega))
  | add owns off charge _ ih =>
    cases r with
    | zero => exact .stop
    | succ => exact .add owns off charge (fun x ok => ih x ok (by omega))

theorem Route.keep (owns : Retains v) (off : Again.atPC v < 68)
    (next : m.dispatch v = .next w) (later : Route m n w) : Route m n v :=
  (.localStep owns off next later : Route m (n+1) v).shrink (Nat.le_succ n)

#print axioms Route.current
#print axioms Route.shrink
#print axioms Route.keep

end Balance.Handles
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
