import HostMixedShutdownPassageBalancePoint

/-! A background turn can change the debt of the selected
    worker but cannot allocate a child or change the listener.
    At shutdown the listener itself allocates no further jobs. -/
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

local notation "budget" => clock level minimum slice j

variable {act : Mutex.Act} {q : Mutex.Start} {x : Int}

namespace Balance
open Publication (reader model idle readSetup)
variable {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x₀ : Second emptyObs}
    {plan : Decision.Plan} {addr : Int} {y : Trial emptyObs} {job : Constructor.Request}
    {bs : List UInt8} {due : List Nat} {count : Nat} {flag : Bool}

theorem Point.other (h : Point p worker slice m j (n+1))
    (origin : Signal.Origins p worker m) (law : PoolCounter.Law m)
    (rules : Duration.ListenerRules p worker m)
    (paid : Signal.Paid p worker j.pool xs) (hit : Signal.step p worker b m j k = some u)
    (off : Signal.slot k ≠ 1) :
    Point p worker slice m u n ∧ Workers.Birth p worker m j u := by
  have ev := Signal.taken origin hit
  obtain ⟨charged,growth⟩ := ev.paid rules paid
  have same : u.pool.tasks.next ≤ j.pool.tasks.next := by simpa [off] using growth
  refine ⟨?_,noBirth m charged same⟩
  cases h with
  | running live front accounts =>
    exact .running (background live paid.rows.cursor ev off) (front.shrink (Nat.le_succ n))
      (fun pos => (accounts pos).other origin law paid hit off)
  | draining src watch account =>
    exact .draining src (Drain.other watch paid.rows.cursor ev off).1
      (account.other origin law paid hit off)

theorem drainTurn (n : Nat)
    (src : Shutdown.Layout p f body sp) (watch : Drain.Watch p f body sp fd cap total j i)
    (account : Account system j.pool total) (wide : 4 ≤ slice)
    (law : Duration.ListenerRules p worker system) (paid : Signal.Paid p worker j.pool xs)
    (hit : Signal.step p worker budget system j k = some u) (main : Signal.slot k = 1) :
    Point p worker slice system u n ∧ Workers.Birth p worker system j u := by
  have valid : PoolCounter.Valid j.pool := by
    obtain ⟨_,_,_,counter,_⟩ := account
    exact ⟨_,counter⟩
  have ev := Signal.taken installed hit
  obtain ⟨_,next,same,_⟩ := Drain.primary watch src wide valid hit main
  exact ⟨.draining src next (account.primary watch src wide ev main),
    noBirth _ (ev.paid law paid).1 (Nat.le_of_eq same)⟩

#print axioms Point.other
#print axioms drainTurn
end Balance
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
