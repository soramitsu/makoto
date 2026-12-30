import HostMixedShutdownPassageBalanceFork

/-! Before site 68 the drain checks cannot apply. At and
    after the first poll we have the full accounting equation
    and a pending marker for every uncharged worker. -/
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

variable {act : Mutex.Act} {q : Mutex.Start} {x : Int}

namespace Balance
open Publication (reader model idle readSetup)
variable {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x₀ : Second emptyObs}
    {plan : Decision.Plan} {addr : Int} {y : Trial emptyObs} {job : Constructor.Request}
    {bs : List UInt8} {due : List Nat} {count : Nat} {flag : Bool}

inductive Point (p : Schema.Program) (worker : Raw.Budget) (slice : Nat)
    (m : Mutex.Machine) (j : Signal.Joint) (n : Nat) : Prop where
  | running {cap total : Nat} {v : Mutex.Start} (live : j.pool.tasks.read 1 = some (.live 10 v))
      (front : Path p worker slice m cap total v n)
      (account : 0 < cap → Account m j.pool total)
  | draining {f : Func} {body : Raw.Block} {sp : Shutdown.Spans} {fd : Int} {cap total i : Nat}
      (src : Shutdown.Layout p f body sp)
      (watch : Drain.Watch p f body sp fd cap total j i)
      (account : Account m j.pool total)

theorem beforeLoad (m : Mutex.Machine) (p : Schema.Program)
    (live : j.pool.tasks.read 1 = some (.live 10 v)) (early : Again.atPC v < 68) :
    Counted p j ∧ Sends m j := by
  constructor
  · intro _ _ _ _ _ _ _ slot ready
    cases Option.some.inj (live.symm.trans slot)
    have pc : Again.atPC v = 68 := by rw [Again.atPC,ready.ctrl]; rfl
    omega
  intro _ slot pc
  cases Option.some.inj (live.symm.trans slot)
  omega

theorem Point.records (h : Point p worker slice m j n)
    (paid : Signal.Paid p worker j.pool xs) (alive : j.main.cancelled = false) :
    Counted p j ∧ Sends m j := by
  cases h with
  | draining _ watch account => exact ⟨account.counted watch,account.sends paid⟩
  | @running cap total v live front accounts =>
    cases front with
    | cutoff early | localStep early | launch early | add early => exact beforeLoad m p live early
    | @drain f body sp fd total n v src ready late =>
      have account := accounts ready.bounds.1
      have watch : Drain.Watch p f body sp fd cap total j 3 :=
        ⟨alive,v,live,late,.poll ready⟩
      exact ⟨account.counted watch,account.sends paid⟩

theorem noBirth (m : Mutex.Machine) (paid : Signal.Paid p worker u.pool xs)
    (same : u.pool.tasks.next ≤ j.pool.tasks.next) : Workers.Birth p worker m j u := by
  intro _ _ _ _ _ slot
  have bad := (paid.rows.active slot).2.1
  omega

#print axioms beforeLoad
#print axioms Point.records
#print axioms noBirth
end Balance
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
