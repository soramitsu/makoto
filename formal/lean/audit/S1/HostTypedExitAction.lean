import HostTypedExitRenew

/-! Recover both checked drops and the actual Core execution from
    a zero return on the complete interrupting driver. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open HostReserve.VC.Package.Echo.Parent (emptyObs grant root)
open Mutex.Accept Mutex.Accept.Continuous
open Mutex (Start)
open Mutex.Accept.WorkerTurn (Config Mem)
namespace ExitFrames

variable {p : Schema.Program} {worker caller : Raw.Budget} {b : Raw.Budget} {q v w u z : Mutex.Start} {f : Func}
    {n i j tag level minimum slice : Nat} {r t : Mutex.Table} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs} {o : Heap.Oracle}
variable {act : Mutex.Act} {xs : List Nat} {c : Config} {a : HostBox.Request emptyObs}

open Listener

def Final (p : Schema.Program) (q : Start) (act : Mutex.Act) : Prop :=
  act = .ret (number 0 .U8) → ∃ b c s, Positive.Ended p b q c s

theorem Nonzero.final (h : Nonzero act) : Final p q act := by
  intro eq
  cases eq
  exact (h rfl).elim

theorem configured (base : Final p q (m.dispatch q)) :
    Final p q ((Configured.install p level minimum slice worker m).dispatch q) := by
  simp only [Configured.install]
  split
  · split <;> exact Nonzero.final trivial
  simp only [Configured.service]
  split
  · exact base
  split
  · exact Nonzero.final trivial
  split
  · exact Nonzero.final trivial
  exact base

theorem shutdown (hit : Configured.shutdown p b q = some act) : Final p q act := by
  cases Configured.stopping hit with
  | poll load =>
    rw [load.result]
    exact Nonzero.final trivial
  | ret h => exact fun _ => ⟨_,_,_,h⟩
  | _ => exact Nonzero.final trivial

theorem resuming (base : Nonzero (m.dispatch q)) :
    Final p q ((OptionStep.route p level minimum slice worker m .resuming).dispatch q) := by
  have enabled : Nonzero ((Duration.enable p worker m).dispatch q) := by
    rcases Duration.possible q p worker m with old | ⟨_,w,step,activated⟩
    · rw [old]
      exact base
    rw [step]
    trivial
  have restored : Nonzero ((Configured.repeatAt p level minimum slice
      (Duration.enable p worker m)).dispatch q) := by
    simp only [Configured.repeatAt]
    cases hit : Configured.restore p (Configured.time level minimum slice q) q with
    | none => exact enabled
    | some step => cases Configured.restored hit <;> trivial
  apply configured
  simp only [OptionStep.returning,Configured.finishAt]
  split
  · cases hit : Configured.shutdown p (Configured.time level minimum slice q) q with
    | none => exact restored.final
    | some step => exact shutdown hit
  exact restored.final

theorem interrupt (hit : (Interrupt.driver p level minimum slice worker m).dispatch q =
    .ret (number 0 .U8)) : m.dispatch q = .ret (number 0 .U8) := by
  simp only [Interrupt.driver,Interrupt.action] at hit
  split at hit
  · unfold Interrupt.receive Interrupt.checked at hit
    split at hit <;> contradiction
  rcases Signal.checked p worker m q with same | ⟨_,result,_⟩
  · rw [show Signal.action p worker q (m.dispatch q) = m.dispatch q from same] at hit
    exact hit
  rw [show Signal.action p worker q (m.dispatch q) = .ret Raw.Full.unit from result] at hit
  exact (show Raw.Full.unit ≠ number 0 .U8 by decide) (Tasks.Action.ret.inj hit) |>.elim

theorem source :
    Final p q ((Workers.Frames.system p service level minimum slice worker caller o).dispatch q) := by
  intro hit
  have eq := interrupt hit
  change (Constructor.machine _ _ _ _).dispatch q = _ at eq
  simp only [Constructor.machine,Constructor.driver,Constructor.fallback] at eq
  split at eq
  · contradiction
  split at eq
  · contradiction
  exact resuming renew eq

#print axioms Nonzero.final
#print axioms configured
#print axioms shutdown
#print axioms resuming
#print axioms interrupt
#print axioms source
end ExitFrames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
