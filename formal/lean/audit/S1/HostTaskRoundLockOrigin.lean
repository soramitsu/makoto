import HostTaskRoundBill

/-! A lock on the actual Echo driver comes from an inspected
    worker cursor. The tape is consumed inside the driver, so no
    external host choice remains. The callback uses the complete worker budget and
    the operands captured by the decoded WithLock statement. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Tasks.Selection (fork readCell readCell_iff)
open Cycle (Stamp)
variable {m : Mutex.Machine} {r t u : Mutex.Table} {yes charge : Bool}
    {q w : Mutex.Start} {s : Stamp} {misses : Nat}

open EchoLock (stats statsValue)
open EchoLock.Record (Word word recValue top)
open Mutex.Accept
variable {a : HostBox.Request emptyObs} {o : Heap.Oracle} {act : Mutex.Act}
    {worker : Raw.Budget} {id tag : Nat} {rx tx x y : Int} {d : Continuous.Lock}
    {call : Tasks.Lock Mutex.Start Raw.Full.Value Raw.Full.Fault}

def Origin (p : Schema.Program) (worker : Raw.Budget) (q : Mutex.Start) : Mutex.Act → Prop
  | .host .. => False
  | .withLock id tag call => ∃ n d, Continuous.inspect p worker n q = some d ∧
      id = d.request.id ∧ tag = 2 ∧ call = Continuous.call p worker d ∧
      Continuous.locate p worker q = some (.lock n)
  | _ => True

theorem serviceOrigin : Origin p worker q (Continuous.Rounds.action p worker q) := by
  unfold Continuous.Rounds.action
  split
  · unfold Continuous.dispatch
    split
    · rename_i found
      exact ⟨_,_,found,rfl,rfl,rfl,by assumption⟩
    trivial
  · split <;> trivial
  · split <;> trivial
  · trivial

theorem ordinaryOrigin : Origin p worker q (Relay.Entry.Socket.action p o worker q) := by
  unfold Relay.Entry.Socket.action
  split
  · split
    · split <;> trivial
    exact serviceOrigin
  split
  · trivial
  split
  · split <;> trivial
  unfold Mutex.Accept.dispatch
  split <;> trivial

theorem cycleOrigin : Origin p worker q ((Cycle.driver p o b worker).dispatch q) := by
  cases extra : Cycle.extra p b q with
  | some op =>
    rw [Cycle.taken extra]
    cases Cycle.turn extra <;> trivial
  | none =>
    rw [Cycle.still extra]
    by_cases stop : Relay.Entry.Socket.action p o worker q = .fault .limit
    · cases run : Again.attempt p b q with
      | some op =>
        rw [Again.exactStep run stop]
        obtain ⟨_,_,run⟩ := Option.bind_eq_some_iff.mp run
        split at run
        · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at run
          obtain ⟨j,u,_,run⟩ := run
          cases j <;> obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp run <;> cases eq <;> trivial
        simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at run
        obtain ⟨_,_,_,_,rfl⟩ := run
        trivial
      | none => rw [Again.retained run,stop];trivial
    rw [Again.same stop]
    exact ordinaryOrigin

theorem dispatchOrigin : Origin p root.budget q ((fullDriver p a).dispatch q) := by
  have chosen (kind : Tasks.Kind) : Origin p root.budget q (Mutex.choose p q kind) := by
    unfold Mutex.choose
    split <;> trivial
  simp only [fullDriver,machine,driver,fallback,tailDriver,Echo.choices,Growth.connected]
  split
  · trivial
  split
  · trivial
  split
  · exact chosen _
  split
  · exact chosen _
  split
  · trivial
  exact cycleOrigin


#print axioms serviceOrigin
#print axioms ordinaryOrigin
#print axioms cycleOrigin
#print axioms dispatchOrigin
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
