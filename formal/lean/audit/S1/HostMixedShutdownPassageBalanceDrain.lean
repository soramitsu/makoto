import HostMixedShutdownPassageBalanceShort

/-! No listener action in the drain increments the counter.
    Its poll, comparison and retry change only the listener
    row. Workers keep contributing under the same equation. -/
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

theorem Account.primary (h : Account system j.pool total)
    (watch : Drain.Watch p f body sp fd cap total j i) (src : Shutdown.Layout p f body sp)
    (wide : 4 ≤ slice) (ev : Signal.Event p worker b system j k u)
    (main : Signal.slot k = 1) : Account system u.pool total := by
  let base := Clock.renew p service minimum slice worker
  let m := PoolCounter.installed p service level minimum slice worker caller o
  cases ev with
  | signal notice => exact False.elim (notice.worker main)
  | park _ slept =>
    cases slept with
    | blocked => exact h
    | early | cancelled => exact h.resume _
  | wake => exact h.resume _
  | @select u a tag q grant same slot free fire =>
    change a = 1 at main
    subst a
    obtain ⟨_,v,live,late,phase⟩ := watch
    cases Option.some.inj (slot.symm.trans live)
    let d := time level minimum slice q
    have paid : q.ctrl.ticks+4 ≤ d.steps := by simp only [d,time,Listener.allowance];omega
    cases phase with
    | poll ready =>
      have request := ready.load src (by omega : q.ctrl.ticks < d.steps)
      have dispatch := ready.dispatch late request worker base caller o
      rw [show m.dispatch q = _ from dispatch] at fire
      obtain ⟨pool,state⟩ := u
      refine h.parent ?_ ?_
      · intro a lo
        cases fire with
        | atomic cell =>
          simp [Tasks.Pool.resume,Tasks.Table.put,show a ≠ 1 by omega]
      intro n cell
      have law : PoolCounter.Law m := PoolCounter.resuming
      have permitted := law.allowed q
      rw [show m.dispatch q = _ from dispatch] at permitted
      exact PoolCounter.advance permitted rfl fire cell
    | test loaded =>
      obtain ⟨w,hit,_⟩ := loaded.compare src (by omega : q.ctrl.ticks+2 ≤ d.steps)
      have next : m.dispatch q = .next w := loaded.dispatch late hit worker base caller o
      rw [next] at fire
      obtain ⟨pool,state⟩ := u
      cases fire
      exact h.resume w
    | park choice =>
      exact False.elim ((free rfl).2 (by rw [choice.ctrl];rfl))
    | exit choice =>
      have finish := choice.finish src paid
      have ret : m.dispatch q = .ret (number 0 .U8) :=
        choice.dispatch late finish worker base caller o
      rw [ret] at fire
      have eq := (Listener.Positive.terminal finish m j.pool _).mp fire
      contradiction

#print axioms Account.primary
end Balance
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
