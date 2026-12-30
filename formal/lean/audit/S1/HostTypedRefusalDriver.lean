import HostTypedRefusalSource

/-! Budget checks, constructor handling, shutdown and interruption
    preserve the capture origin of every issued worker. -/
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
namespace RefusalFrames

variable {p : Schema.Program} {worker caller : Raw.Budget} {b : Raw.Budget} {q v w u z : Mutex.Start} {f : Func}
    {n i j tag level minimum slice : Nat} {r t : Mutex.Table} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs} {o : Heap.Oracle}
variable {act : Mutex.Act} {xs : List Nat} {c : Config} {a : HostBox.Request emptyObs}


theorem tail : Issued p q ((Rounds.workerTail p a worker).dispatch q) := by
  have chosen (kind : Tasks.Kind) : Issued p q (Mutex.choose p q kind) := by
    unfold Mutex.choose
    split <;> trivial
  simp only [Rounds.workerTail,Echo.choices,Growth.connected]
  split
  · exact chosen _
  split
  · exact chosen _
  split
  · trivial
  simp only [Rounds.service]
  split
  · split <;> trivial
  exact cycle

theorem machine (old : Issued p q (m.dispatch q)) :
    Issued p q ((Constructor.machine p b o m).dispatch q) := by
  simp only [Constructor.machine,Constructor.driver,Constructor.fallback]
  split
  · trivial
  split
  · trivial
  exact old

theorem classify : Issued p q ((Clock.checkedTail p a worker).dispatch q) := by
  simp only [Clock.checkedTail]
  generalize hit : (Clock.classify p a.budget q
    ((Rounds.workerTail p a worker).dispatch q)).action = act
  cases act <;> try trivial
  have eq := (Clock.guardedSpawn Clock.tailOffer hit).2.2
  rw [← eq]
  exact tail

theorem renew : Issued p q ((Clock.renew p a minimum slice worker).dispatch q) :=
  machine (b := (recap a (Clock.allowedUntil minimum slice q)).budget) (o := a.oracle)
    (m := Clock.checkedTail p (recap a (Clock.allowedUntil minimum slice q)) worker) classify

open Listener
theorem configured (base : Issued p q (m.dispatch q)) :
    Issued p q ((Configured.install p level minimum slice worker m).dispatch q) := by
  simp only [Configured.install]
  split
  · split <;> trivial
  simp only [Configured.service]
  split
  · exact base
  split
  · trivial
  split
  next hit =>
    have h := Configured.sent hit
    exact ordinary h.code h.clear h.memory h.frame h.child
  exact base

theorem resuming (base : Issued p q (m.dispatch q)) :
    Issued p q ((OptionStep.route p level minimum slice worker m .resuming).dispatch q) := by
  have enabled : Issued p q ((Duration.enable p worker m).dispatch q) := by
    rcases Duration.possible q p worker m with old | ⟨_,w,step,activated⟩
    · rw [old]
      exact base
    rw [step]
    trivial
  have restored : Issued p q ((Configured.repeatAt p level minimum slice
      (Duration.enable p worker m)).dispatch q) := by
    simp only [Configured.repeatAt]
    cases hit : Configured.restore p (Configured.time level minimum slice q) q with
    | none => exact enabled
    | some step => cases Configured.restored hit <;> trivial
  apply configured
  simp only [OptionStep.returning,Configured.finishAt]
  split
  · cases hit : Configured.shutdown p (Configured.time level minimum slice q) q with
    | none => exact restored
    | some step =>
      cases Configured.stopping hit with
      | poll load => rw [load.result];trivial
      | _ => trivial
  exact restored

theorem interrupt (base : Issued p q (m.dispatch q)) :
    Issued p q ((Interrupt.driver p level minimum slice worker m).dispatch q) := by
  simp only [Interrupt.driver,Interrupt.action]
  split
  · unfold Interrupt.receive Interrupt.checked
    split <;> trivial
  rcases Signal.checked p worker m q with same | ⟨_,result,_⟩
  · rw [show Signal.action p worker q (m.dispatch q) = m.dispatch q from same]
    exact base
  rw [show Signal.action p worker q (m.dispatch q) = .ret Raw.Full.unit from result]
  trivial

theorem source :
    Issued p q ((Workers.Frames.system p service level minimum slice worker caller o).dispatch q) :=
  interrupt (machine (resuming renew))

#print axioms tail
#print axioms machine
#print axioms classify
#print axioms renew
#print axioms configured
#print axioms resuming
#print axioms interrupt
#print axioms source
end RefusalFrames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
