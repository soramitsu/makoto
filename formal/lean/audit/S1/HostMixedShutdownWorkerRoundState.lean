import HostMixedShutdownWorkerCloseLock
import HostMixedShutdownWorkerDecisionWords
import HostMixedShutdownWorkerDecisionBudget

/-! State at the outer receive loop. Preserve both the next host
    receive destination and its writable buffer from the previous read. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

namespace Walk
variable {p : Schema.Program} {f g : Func} {decl : Out}
    {x y : Int} {b : Raw.Budget} {loc : Nat → Span}
    {z q w : Start} {body : EchoStart.Body} {sp : Span}
    {counter : EchoCounter.Site → Stmt} {t : Store}
    {frame sender : Func} {sites : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}
    {c d e : Config} {m u v : Mem} {n r : Nat}


namespace Rounds
open EchoStart (cursor)
variable {tick index : Nat} {bs : Host.Bytes}
open EchoReceive (put putOther)
open Finish (Reserved)


structure Reusable (t : Store) : Prop where
  slot : HostLive.available t 11 = true
  tickets : HostLive.clear t 11 (some 4) = true

structure State (p : Schema.Program) (g : Func) (x y : Int) (t : Store)
    (bs : Host.Bytes) (u n : Nat) : Prop where
  round : EchoStart.Round t x bs u n
  reserved : Reserved x y t
  fit : typed p g t = true

theorem Reusable.write {i : Nat} (h : Reusable t) (other : i ≠ 11) (v : Raw.Full.Value) :
    Reusable (put t i v) := by
  constructor
  · unfold HostLive.available
    rw [putOther other]
    exact h.slot
  exact List.all_eq_true.mpr fun j mem =>
    List.all_eq_true.mp h.tickets j (List.mem_filter.mp mem).1

theorem Reusable.range (h : Reusable t) (u : Nat) :
    Reusable (EchoFrameCall.measured t u) := by
  have ok := (h.write (i := 20) (by decide) (number 0 .Usize)).write
    (i := 21) (by decide) (number u .Usize)
  exact ⟨ok.slot,ok.tickets⟩

theorem Reusable.receive (h : Reusable t) (out : Host.State) :
    Reusable (HostLive.write t 11 (some 4) out) := by
  have len := h.slot
  unfold HostLive.available at len
  have cap : 11 < t.locals.length := by
    apply Nat.lt_of_not_ge
    intro he
    rw [List.getElem?_eq_none he] at len
    contradiction
  refine ⟨?_,h.tickets⟩
  simp [HostLive.available,HostLive.write,cap,number]

theorem opening (w : Start) (x y : Int) : Reusable (EchoHandoff.initial (got w x y)) := by
  have init : Reusable (sized x y) := by
    unfold sized EchoReceive.space testedInput EchoStart.tested EchoStart.counted
      EchoStart.bumped EchoStart.guarded EchoStart.initialized EchoStart.used EchoStart.allocated
    repeat' apply Reusable.write _ (by decide)
    exact ⟨rfl,rfl⟩
  unfold EchoHandoff.initial got filled sum amount flag copy
  repeat' apply Reusable.write _ (by decide)
  exact init.receive _

#print axioms Reusable.write
#print axioms Reusable.range
#print axioms Reusable.receive
#print axioms opening
end Rounds
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
