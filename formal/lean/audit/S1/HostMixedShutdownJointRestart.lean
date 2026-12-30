import HostMixedShutdownJointInterruptSource
import HostMixedShutdownDrainLimit

/-! On entry to the final listener loop, both external results are
    supported at every park. Each costs three source ticks, reuses
    the same task registry and counter, and returns to the poll.
    The scheduler metadata parameter is a proof witness, not an
    assignment to a live task. -/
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

theorem park (watch : Watch p f body sp fd cap total j phase)
    (live : j.pool.tasks.read 1 = some (.live 10 v)) (pc : Again.atPC v = 72) :
    phase = 1 ∧ 38 ≤ v.ctrl.ticks ∧ Choice p f body sp v fd cap total false := by
  obtain ⟨_,_,slot,late,stage⟩ := watch
  cases Option.some.inj (slot.symm.trans live)
  unfold Again.atPC at pc
  cases stage with
  | park h => exact ⟨rfl,late,h⟩
  | poll h => rw [h.ctrl] at pc; exact False.elim ((by decide : 68 ≠ 72) pc)
  | test h => rw [h.ctrl] at pc; exact False.elim ((by decide : 69 ≠ 72) pc)
  | exit h => rw [h.ctrl] at pc; exact False.elim ((by decide : 71 ≠ 72) pc)

theorem again (watch : Watch p f body sp fd cap total j phase)
    (src : Layout p f body sp) (wide : 4 ≤ slice)
    (live : j.pool.tasks.read 1 = some (.live 10 v))
    (pc : Again.atPC v = 72) (reply : Reply x) (level minimum : Nat) :
    let b := time level minimum slice v
    ∃ w, Retake p b f body sp v w fd cap total x ∧
      ∀ state : Listener.Positive.Meta, state.cancelled = false →
        Watch p f body sp fd cap total ⟨j.pool.resume 1 10 w,state⟩ 3 := by
  intro b
  obtain ⟨_,late,choice⟩ := park watch live pc
  have room : v.ctrl.ticks + 3 ≤ b.steps := by simp only [b,time,Listener.allowance]; omega
  have pending := choice.pending src room
  obtain ⟨w,h⟩ : ∃ w, Retake p b f body sp v w fd cap total x := by
    rcases reply with rfl|rfl
    · exact pending.retry
    exact pending.cancel
  refine ⟨w,h,fun state ok => ⟨ok,w,rfl,?_,.poll h.ready⟩⟩
  rw [h.elapsed]
  omega

theorem restart (settled : Settled p j) (wide : 4 ≤ slice)
    (live : j.pool.tasks.read 1 = some (.live 10 v))
    (pc : Again.atPC v = 72) (reply : Reply x) (level minimum : Nat) :
    ∃ w, Listener.Positive.awake p (time level minimum slice v) v x = some w ∧
      w.ctrl.ticks = v.ctrl.ticks+3 ∧
      ∀ state : Listener.Positive.Meta, state.cancelled = false →
        Settled p ⟨j.pool.resume 1 10 w,state⟩ := by
  obtain ⟨valid,_,_,_,_,_,_,_,src,watch⟩ := settled
  obtain ⟨w,ret,keep⟩ := again watch src wide live pc reply level minimum
  exact ⟨w,ret.awake,ret.elapsed,fun state ok =>
    ⟨valid.same rfl,_,_,_,_,_,_,3,src,keep state ok⟩⟩

#print axioms park
#print axioms again
#print axioms restart
end Interrupt.Restart
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
