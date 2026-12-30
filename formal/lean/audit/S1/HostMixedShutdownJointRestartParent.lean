import HostMixedShutdownJointRestartWorkerAnswers

/-! Reconstruct every (active) listener response directly from the
    shutdown phase. Load uses the actual counter. Comparison uses the
    saved word even after another worker changes the cell. Both are
    local replacements of task one and preserve the registry. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open HostReserve.VC.Package.Echo.Parent (emptyObs)
variable {p : Schema.Program} {level minimum slice : Nat}
    {worker caller : Raw.Budget} {o : Heap.Oracle} {m : Mutex.Machine}

namespace Shutdown.Joint
open Mutex.Accept.Continuous
variable {j u : Signal.Joint} {n added : Nat} {xs : List Nat} {ks : List Turn}

namespace Interrupt.Restart
open Offset.Alone (Safe)
variable {i tag : Nat} {yes : Bool} {v : Mutex.Start}
    {b : Raw.Budget} {s t : Mutex.Table} {z : PoolState emptyObs}

open HostReserve.VC (actual)
open Offset ServiceRows ServiceRows.Discharged.Binding QuestionText
variable {req service : HostBox.Request emptyObs} {bs observer bytes : List UInt8}
    {doc : Document} {packet : Packet} {ls : List Ukehi.Line} {profile : String}
    {rows : List (List UInt8)} {pick : Profiles.Policy} {extra : Nat} {prior : Drivers}

open Listener.Positive (codes)
open Listener.Configured (time)
variable {x : Raw.Full.Value} {w r : Mutex.Start} {k : Signal.Choice} {now : Nat}

variable {f : Func} {body : Raw.Block} {sp : Shutdown.Spans} {fd : Int}
    {cap total phase : Nat} {a d g : Signal.Joint}
open Drain (Watch Settled)
open PoolCounter (Valid)

local notation "system" => PoolCounter.installed p service level minimum slice worker caller o

inductive Parent (p : Schema.Program) (level minimum slice : Nat) (worker : Raw.Budget)
    (m : Mutex.Machine) (j : Signal.Joint) : Prop where
  | moves (runs : ∀ yes, ∃ w, Signal.turn p worker m j 1 yes = some (withParent j w))
  | waits {v : Mutex.Start} (live : j.pool.tasks.read 1 = some (.live 10 v))
      (pc : Again.atPC v = 72)
      (ok : ∃ u, Signal.sleep p (clock level minimum slice j) j 0 = some u)
  | exits (done : Signal.zero p (clock level minimum slice j) m j = true)

theorem parent (settled : Settled p j) (id : j.main.id = 1)
    (active : Cooperative.Active j.main) (wide : 4 ≤ slice) :
    Parent p level minimum slice worker system j := by
  obtain ⟨valid,f,body,sp,fd,cap,total,_,src,running,v,live,late,phase⟩ := settled
  let base := Clock.renew p service minimum slice worker
  let b := time level minimum slice v
  have room : v.ctrl.ticks+4 ≤ b.steps := by simp only [b,time,Listener.allowance]; omega
  have on := active.1
  have clear := active.2.1
  have empty := active.2.2
  cases phase with
  | poll ready =>
    obtain ⟨x,cell,fits⟩ := valid.cell
    have away : Again.atPC v ≠ 72 := by rw [Again.atPC,ready.ctrl]; exact (by decide : 68 ≠ 72)
    apply Parent.moves
    intro yes
    obtain ⟨_,go,_⟩ := poll ready src late live active cell (of_decide_eq_true fits)
      wide level minimum worker base caller o 0 yes
    simp only [step,route,live,away,if_false] at go
    exact ⟨_,go⟩
  | test loaded =>
    obtain ⟨w,answer,_⟩ := loaded.compare src (by omega : v.ctrl.ticks+2 ≤ b.steps)
    have issue : (system).dispatch v = .next w := loaded.dispatch late answer worker base caller o
    have away : Raw.Full.place Raw.machine v.ctrl.live.stack ≠ 72 := by
      rw [loaded.ctrl]; exact (by decide : 69 ≠ 72)
    apply Parent.moves
    exact fun _ => ⟨w,by simp [Signal.turn,live,Signal.available,on,clear,empty,away,guard,
      Signal.select,issue,Tasks.Selection.next,withParent]⟩
  | park choice =>
    have pending := choice.pending src (by omega : v.ctrl.ticks+3 ≤ b.steps)
    apply Parent.waits live pending.site
    obtain ⟨w,ret⟩ := pending.retry
    dsimp only [b] at pending ret
    rw [Signal.sleep,clock,live]
    cases permit : j.main.permit <;>
      simp [Listener.Positive.sleep,id,on,clear,empty,guard,pending.switch,
        Cooperative.park,running,permit,ret.awake]
  | exit choice =>
    have done := choice.finish src room
    have returned : (system).dispatch v = .ret (number 0 .U8) :=
      choice.dispatch late done worker base caller o
    exact .exits (Joint.zero live active done returned)

#print axioms parent
end Interrupt.Restart
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
