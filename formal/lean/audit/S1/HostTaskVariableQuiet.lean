import HostTaskVariableWitness
import HostCellAtLaunch
import HostTaskPositiveSteps

/-! A quiet prefix makes no host request. Sites other than
    32 and 50 cannot end the reader's scan. The actual control
    state still decides whether a numbered site is terminal. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured
open Schema Raw.Full
open Mutex (Start generic)
open Mutex.Accept
open Constructor.Entry.Dispatch.Rules.Levels.Coverage (Clock.replayAt)
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Relay.Entry.Suffix (seen asked)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Discovery

variable {p : Schema.Program} {f : Func} {b u : Raw.Budget}
    {q v w : Start} {xs : List Nat} {i n : Nat} {x : Int} {flag : Bool}

open Constructor.Entry.Transcript (ask record)
open Listener.Positive (steps)

theorem noEvent (silent : HostReserve.VC.atTop Raw.machine (Machine.marked p)
    q.ctrl.live.stack = false) : asked p q = [] := by
  unfold asked
  cases stack : q.ctrl.live.stack with
  | nil => rfl
  | cons frame rest =>
    cases frame with
    | loop => rfl
    | block win =>
      simp only [ask]
      cases read : Raw.machine.fetch win with
      | none => rfl
      | some pair =>
        obtain ⟨stmt,next⟩ := pair
        simp only [HostReserve.VC.atTop,stack,read] at silent
        simp only [Option.bind_eq_bind,Option.bind_some,silent,Bool.false_eq_true,ite_false]
        rfl

theorem inactive (site : Raw.Full.place Raw.machine q.ctrl.live.stack = i)
    (away : i ≠ 32 ∧ i ≠ 50) : stop q = false := by
  have noHead : header q = false := by
    cases hit : header q with
    | false => rfl
    | true =>
      unfold header at hit
      split at hit <;> try contradiction
      rename_i l w stack
      have label := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hit).1
      exact False.elim (away.1 (by rw [← site,stack,Raw.Full.place,label]))
  have noCopy : sharedCopy q = false := by
    cases copy : sharedCopy q with
    | false => rfl
    | true =>
      obtain ⟨w,tail,stmt,next,stack,fetch,op⟩ := readCopy copy
      have label : stmt.site = 50 := by
        unfold EchoShared.instruction at op
        split at op <;> try contradiction
        all_goals simp_all [Option.bind_eq_some_iff]
      exact False.elim (away.2 (by simp [← site,Raw.Full.place,stack,fetch,label]))
  simp [stop,noHead,noCopy]

theorem silentStep (hit : steps b p f (i::xs) q = some w) :
    Raw.Full.place Raw.machine q.ctrl.live.stack = i ∧ asked p q = [] ∧
      ∃ v, runPathAt b p f [i] q = some v ∧ steps b p f xs v = some w := by
  rw [Listener.Positive.steps] at hit
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Bool.not_eq_true'] at hit
  obtain ⟨_,quiet,v,step,rest⟩ := hit
  exact ⟨(head step).1,noEvent quiet,v,step,rest⟩

#print axioms noEvent
#print axioms inactive
#print axioms silentStep
end Discovery
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured
