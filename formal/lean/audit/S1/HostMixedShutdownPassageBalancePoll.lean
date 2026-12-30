import HostMixedShutdownPassageBalanceLaunch

/-! Preserve alignment with the source count through all
    failed accepts and both fork outcomes. With a positive
    cap every accepted socket increases the count by one. -/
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
    {cap total : Nat}

namespace ListenerSteps
namespace Balance
local notation "system" => PoolCounter.installed p service level minimum slice worker caller o
local notation "path" => Path p worker slice system cap

theorem recurrent (bound : cap ≤ EchoCounter.ceiling)
    (src : Source p f body l worker slice)
    (parent : Polling.Ready p f body l fd cap total v) (n : Nat) :
    path total v n := by
  induction n generalizing total v with
  | zero => exact .cutoff (by rw [src.header parent];decide)
  | succ n ih =>
    by_cases met : 0 < cap ∧ cap ≤ total
    · obtain ⟨z,layout⟩ := src.shape
      obtain ⟨mark,read⟩ := src.read
      obtain ⟨hi,lo,ops⟩ := src.operations
      obtain ⟨wait,exit,source,copy⟩ := Shutdown.Source.verified src.finish layout.fn layout.program
      have wide := src.wide
      obtain ⟨w,step,ready,_,elapsed⟩ := parent.dispatchStop layout src.loop read ops exit source
        copy met (by omega : 11 ≤ slice) level minimum worker
        (Clock.renew p service minimum slice worker) caller o
      have late := parent.late
      exact .localStep (by rw [src.header parent];decide) step (.drain exit ready (by omega))
    have openCap : cap = 0 ∨ total < cap := by omega
    let base := Clock.renew p service minimum slice worker
    obtain ⟨mark,read⟩ := src.read
    obtain ⟨hi,lo,ops⟩ := src.operations
    obtain ⟨flag,w,hit,held,result⟩ :=
      parent.next.poll (level := level) (minimum := minimum) src.loop read ops openCap src.wide
    have spare := parent.next.retains src.loop read ops openCap parent.free src.wide hit
    have fresh := parent.next.lateSlots src.loop read ops openCap parent.slots src.wide hit
    have ready := parent.next.waiting (level := level) src.loop parent.late
    have step := ready.dispatch (m := OptionStep.returning p level minimum slice worker base)
      (worker := worker) (minimum := minimum) (slice := slice) (b := caller) (o := o)
    rw [hit] at step
    have trace := Listener.Configured.received hit
    have late : 38 ≤ w.ctrl.ticks := Nat.le_trans parent.late (Nat.le_of_lt trace.time.1)
    refine .localStep (by rw [src.header parent];decide) step ?_
    cases flag with
    | true =>
      simp only [if_true] at result
      exact ih ⟨⟨result.2,spare,late⟩,fresh⟩
    | false =>
      simp only [Bool.false_eq_true,if_false] at result
      have growth : 0 < cap → EchoCounter.increment total = total+1 := by
        intro pos
        exact if_pos (by omega)
      exact launch src result.2 spare fresh late growth (fun _ h => ih h)

theorem first (bound : cap ≤ EchoCounter.ceiling) (src : Source p f body l worker slice)
    (here : InLoop p f body l fd cap v) (fresh : Blank (store v))
    (slots : LateSlots f v) (late : 38 ≤ v.ctrl.ticks) (n : Nat) :
    path 0 v n := by
  induction n generalizing v with
  | zero => exact .cutoff (by rw [(src.firstHeader (level := level) here late).1];decide)
  | succ n ih =>
    let base := Clock.renew p service minimum slice worker
    obtain ⟨mark,read⟩ := src.read
    obtain ⟨hi,lo,ops⟩ := src.operations
    obtain ⟨flag,w,hit,result⟩ := here.read (level := level) (minimum := minimum)
      src.loop read ops src.wide
    have blank := (here.stable fresh src.loop read ops src.wide _ _ _ hit).1
    have kept := (LateSlots.prepared here slots src.loop read ops src.wide _ _ _ hit).1
    obtain ⟨pc,ready⟩ := src.firstHeader (level := level) here late
    have step := ready.dispatch (m := OptionStep.returning p level minimum slice worker base)
      (worker := worker) (minimum := minimum) (slice := slice) (b := caller) (o := o)
    rw [hit] at step
    have trace := Listener.Configured.received hit
    have nextTime : 38 ≤ w.ctrl.ticks := Nat.le_trans late (Nat.le_of_lt trace.time.1)
    refine .localStep (by rw [pc];decide) step ?_
    cases flag with
    | true =>
      simp only [if_true] at result
      exact ih result blank kept nextTime
    | false =>
      simp only [Bool.false_eq_true,if_false] at result
      exact launch src (openFork result read ops) (result.spare read ops blank)
        kept nextTime (fun _ => rfl) (fun _ h => recurrent bound src h n)

#print axioms recurrent
#print axioms first
end Balance
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
