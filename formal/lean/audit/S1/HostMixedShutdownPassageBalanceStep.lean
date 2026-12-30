import HostMixedShutdownPassageBalanceSpawn

/-! Preserve the source-aligned count for one rolling-clock
    turn and derive the worker birth obligation at that turn. -/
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

theorem Point.advance (h : Point p worker slice system j (n+1)) (wide : 4 ≤ slice)
    (law : Duration.ListenerRules p worker system) (paid : Signal.Paid p worker j.pool xs)
    (valid : PoolCounter.Valid j.pool) (alive : j.main.cancelled = false)
    (hit : Signal.step p worker budget system j k = some u)
    (forks : Forks p worker slice system j u) :
    Point p worker slice system u n ∧ Workers.Birth p worker system j u := by
  by_cases main : Signal.slot k = 1
  case neg => exact h.other installed PoolCounter.resuming law paid hit main
  have ev := Signal.taken installed hit
  have charged := (ev.paid law paid).1
  cases h with
  | draining src watch account =>
    exact drainTurn n src watch account wide law paid hit main
  | @running cap total v live front accounts =>
    cases front with
    | drain src ready late =>
      exact drainTurn n src ⟨alive,v,live,late,.poll ready⟩ (accounts ready.bounds.1)
        wide law paid hit main
    | localStep early next later =>
      have fire := parentTurn live ev main (by omega)
      rw [next] at fire
      obtain ⟨pool,state⟩ := u
      cases fire
      exact ⟨.running rfl later (fun pos => (accounts pos).resume _),
        noBirth _ charged (Nat.le_refl _)⟩
    | launch early offer start growth resume =>
      exact spawn live accounts early offer start growth resume law paid ev main forks
    | @add total last n v d early charge growth resume =>
      have fire := parentTurn live ev main (by omega)
      rw [charge] at fire
      obtain ⟨x,cell,range⟩ := valid.cell
      have state := Tasks.State.running.inj ((EchoCounter.transition
        (m := system) rfl cell).mp fire)
      refine ⟨.running ?_ (resume x range) ?_,noBirth _ charged ?_⟩
      · rw [state]; rfl
      · intro pos
        rw [state,growth pos]
        exact (accounts pos).increment (d := d) PoolCounter.resuming cell
      rw [state]
      exact Nat.le_refl _

#print axioms Point.advance
end Balance
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
